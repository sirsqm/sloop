//! Recursive descent from tokens to the syntax tree.

use crate::ast::*;
use crate::lexer::Tok;
use crate::Error;

const KEYWORDS: &[&str] = &[
    "fn", "if", "elif", "else", "while", "for", "in", "return", "assert", "requires", "ensures",
    "invariant", "uses", "mut", "and", "or", "not", "True", "False", "len", "range", "print",
    "zeros", "all", "result", "struct", "spec", "old", "swap", "permutation", "float", "i64", "f64", "bool", "list",
];

pub struct Parser {
    toks: Vec<(Tok, usize)>,
    pos: usize,
    next_id: usize,
    depth: usize,
    structs: Vec<StructDef>,
}

type R<T> = Result<T, Error>;

impl Parser {
    pub fn new(toks: Vec<(Tok, usize)>) -> Self {
        Parser { toks, pos: 0, next_id: 0, depth: 0, structs: Vec::new() }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }
    fn line(&self) -> usize {
        self.toks[self.pos].1
    }
    fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].0.clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    fn err<T>(&self, msg: impl Into<String>) -> R<T> {
        Err(Error::new(self.line(), msg))
    }
    fn id(&mut self) -> usize {
        self.next_id += 1;
        self.next_id
    }
    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Sym(x) if *x == s)
    }
    fn is_kw(&self, k: &str) -> bool {
        matches!(self.peek(), Tok::Ident(x) if x == k)
    }
    fn eat_sym(&mut self, s: &str) -> bool {
        let hit = self.is_sym(s);
        if hit {
            self.bump();
        }
        hit
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        let hit = self.is_kw(k);
        if hit {
            self.bump();
        }
        hit
    }
    fn sym(&mut self, s: &str) -> R<()> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            self.err(format!("expected '{s}'"))
        }
    }
    fn kw(&mut self, k: &str) -> R<()> {
        if self.eat_kw(k) {
            Ok(())
        } else {
            self.err(format!("expected '{k}'"))
        }
    }
    fn newline(&mut self) -> R<()> {
        if self.bump() == Tok::Newline {
            Ok(())
        } else {
            self.err("expected end of line")
        }
    }
    fn name(&mut self) -> R<String> {
        match self.peek().clone() {
            Tok::Ident(s) if !KEYWORDS.contains(&s.as_str()) => {
                self.bump();
                Ok(s)
            }
            _ => self.err("expected a name"),
        }
    }

    pub fn program(&mut self) -> R<Program> {
        let mut fns = Vec::new();
        let mut specs = Vec::new();
        while *self.peek() != Tok::Eof {
            if self.eat_kw("spec") {
                specs.push(self.function()?);
            } else if self.is_kw("struct") {
                self.struct_def()?;
            } else {
                fns.push(self.function()?);
            }
        }
        Ok(Program { structs: std::mem::take(&mut self.structs), specs, predicates: Vec::new(), fns })
    }

    fn struct_def(&mut self) -> R<()> {
        let line = self.line();
        self.kw("struct")?;
        let name = self.name()?;
        if self.structs.iter().any(|s| s.name == name) {
            return self.err(format!("struct '{name}' is defined twice"));
        }
        self.open_block()?;
        let mut fields: Vec<(String, Type)> = Vec::new();
        while !matches!(self.peek(), Tok::Dedent | Tok::Eof) {
            let f = self.name()?;
            self.sym(":")?;
            let t = self.ty()?;
            if !matches!(t, Type::I64 | Type::F64 | Type::Bool) {
                return self.err("struct fields must be i64, f64 or bool");
            }
            if fields.iter().any(|(n, _)| *n == f) {
                return self.err(format!("duplicate field '{f}'"));
            }
            fields.push((f, t));
            self.newline()?;
        }
        self.bump();
        self.structs.push(StructDef { line, name, fields });
        Ok(())
    }

    fn ty(&mut self) -> R<Type> {
        match self.bump() {
            Tok::Ident(s) if s == "i64" => Ok(Type::I64),
            Tok::Ident(s) if s == "f64" => Ok(Type::F64),
            Tok::Ident(s) if s == "bool" => Ok(Type::Bool),
            Tok::Ident(s) if s == "list" => {
                self.sym("[")?;
                let elem = match self.ty()? {
                    Type::I64 => Elem::I64,
                    Type::F64 => Elem::F64,
                    Type::Struct(i) => Elem::Struct(i),
                    _ => return self.err("lists can only hold i64, f64 or structs"),
                };
                self.sym("]")?;
                Ok(Type::List(elem))
            }
            Tok::Ident(s) => match self.structs.iter().position(|d| d.name == s) {
                Some(i) => Ok(Type::Struct(i)),
                None => self.err(format!("unknown type '{s}' (structs must be declared before use)")),
            },
            _ => self.err("expected a type"),
        }
    }

    fn function(&mut self) -> R<Function> {
        let line = self.line();
        self.kw("fn")?;
        let name = self.name()?;
        self.sym("(")?;
        let mut params = Vec::new();
        while !self.eat_sym(")") {
            let pname = self.name()?;
            self.sym(":")?;
            let mutable = self.eat_kw("mut");
            let ty = self.ty()?;
            if mutable && !matches!(ty, Type::List(_)) {
                return self.err("'mut' is only allowed for lists");
            }
            params.push(Param { name: pname, ty, mutable });
            if !self.eat_sym(",") {
                self.sym(")")?;
                break;
            }
        }
        let ret = if self.eat_sym("->") { self.ty()? } else { Type::Unit };
        let uses_io = if self.eat_kw("uses") {
            self.kw("io")?;
            true
        } else {
            false
        };
        self.sym(":")?;
        self.newline()?;
        if self.bump() != Tok::Indent {
            return self.err("expected an indented block");
        }
        let (mut requires, mut ensures) = (Vec::new(), Vec::new());
        loop {
            if self.eat_kw("requires") {
                requires.push(self.expr()?);
            } else if self.eat_kw("ensures") {
                ensures.push(self.expr()?);
            } else {
                break;
            }
            self.newline()?;
        }
        let body = self.rest_of_block()?;
        let id = self.id();
        Ok(Function { id, line, name, params, ret, uses_io, requires, ensures, body })
    }

    fn rest_of_block(&mut self) -> R<Vec<Stmt>> {
        let mut stmts = Vec::new();
        while !matches!(self.peek(), Tok::Dedent | Tok::Eof) {
            stmts.push(self.stmt()?);
        }
        self.bump();
        Ok(stmts)
    }

    fn open_block(&mut self) -> R<()> {
        self.sym(":")?;
        self.newline()?;
        if self.bump() != Tok::Indent {
            return self.err("expected an indented block");
        }
        Ok(())
    }

    fn block(&mut self) -> R<Vec<Stmt>> {
        self.open_block()?;
        self.rest_of_block()
    }

    fn loop_block(&mut self) -> R<(Vec<Expr>, Vec<Stmt>)> {
        self.open_block()?;
        let mut inv = Vec::new();
        while self.eat_kw("invariant") {
            inv.push(self.expr()?);
            self.newline()?;
        }
        Ok((inv, self.rest_of_block()?))
    }

    fn stmt(&mut self) -> R<Stmt> {
        self.depth += 1;
        if self.depth > 64 {
            return self.err("nested too deeply");
        }
        let r = self.stmt_inner();
        self.depth -= 1;
        r
    }

    fn if_tail(&mut self) -> R<StmtKind> {
        let cond = self.expr()?;
        let then = self.block()?;
        let line = self.line();
        let els = if self.eat_kw("elif") {
            let kind = self.if_tail()?;
            vec![Stmt { id: self.id(), line, kind }]
        } else if self.eat_kw("else") {
            self.block()?
        } else {
            Vec::new()
        };
        Ok(StmtKind::If { cond, then, els })
    }

    fn stmt_inner(&mut self) -> R<Stmt> {
        let line = self.line();
        let id = self.id();
        let kind = if self.eat_kw("if") {
            self.if_tail()?
        } else if self.eat_kw("while") {
            let cond = self.expr()?;
            let (invariants, body) = self.loop_block()?;
            StmtKind::While { cond, invariants, body }
        } else if self.eat_kw("for") {
            let var = self.name()?;
            self.kw("in")?;
            if self.eat_kw("range") {
                let (lo, hi) = self.range_args()?;
                let (invariants, body) = self.loop_block()?;
                StmtKind::For { var, lo, hi, invariants, body }
            } else {
                // `for x in xs` is an index loop with a hidden counter.
                let list = self.name()?;
                let (invariants, mut body) = self.loop_block()?;
                let hidden = format!("${id}");
                let index = self.mk(line, ExprKind::Var(hidden.clone()));
                let value = self.mk(line, ExprKind::Index(list.clone(), Box::new(index)));
                let bind = StmtKind::Assign { name: var, ann: None, value, fresh: true };
                body.insert(0, Stmt { id: self.id(), line, kind: bind });
                let lo = self.mk(line, ExprKind::Int(0));
                let hi = self.mk(line, ExprKind::Len(list));
                StmtKind::For { var: hidden, lo, hi, invariants, body }
            }
        } else {
            let kind = self.simple()?;
            self.newline()?;
            kind
        };
        Ok(Stmt { id, line, kind })
    }

    fn range_args(&mut self) -> R<(Expr, Expr)> {
        self.sym("(")?;
        let first = self.expr()?;
        let pair = if self.eat_sym(",") {
            (first, self.expr()?)
        } else {
            let zero = self.mk(first.line, ExprKind::Int(0));
            (zero, first)
        };
        self.sym(")")?;
        Ok(pair)
    }

    fn simple(&mut self) -> R<StmtKind> {
        if self.eat_kw("return") {
            return Ok(StmtKind::Return(if *self.peek() == Tok::Newline {
                None
            } else {
                Some(self.expr()?)
            }));
        }
        if self.eat_kw("assert") {
            return Ok(StmtKind::Assert(self.expr()?));
        }
        if self.eat_kw("swap") {
            self.sym("(")?;
            let name = self.name()?;
            self.sym(",")?;
            let i = self.expr()?;
            self.sym(",")?;
            let j = self.expr()?;
            self.sym(")")?;
            return Ok(StmtKind::Swap { name, i, j });
        }
        if self.eat_kw("print") {
            self.sym("(")?;
            let e = self.expr()?;
            self.sym(")")?;
            return Ok(StmtKind::Print(e));
        }
        let line = self.line();
        let name = self.name()?;
        if self.is_sym("(") {
            let call = self.call(line, name)?;
            return Ok(StmtKind::Call(call));
        }
        if self.eat_sym(".") {
            let field = self.name()?;
            let op = self.assign_op()?;
            let mut value = self.expr()?;
            if let Some(op) = op {
                let base = self.mk(line, ExprKind::Var(name.clone()));
                let cur = self.mk(line, ExprKind::Field(Box::new(base), field.clone()));
                value = self.mk(line, ExprKind::Binary(op, Box::new(cur), Box::new(value)));
            }
            return Ok(StmtKind::FieldAssign { name, field, value });
        }
        if self.eat_sym("[") {
            let index = self.expr()?;
            self.sym("]")?;
            let field = if self.eat_sym(".") { Some(self.name()?) } else { None };
            let op = self.assign_op()?;
            let mut value = self.expr()?;
            if let Some(op) = op {
                if has_call(&index) {
                    return self.err("a function call in the index is not allowed here");
                }
                let idx = self.renumber(&index);
                let mut cur = self.mk(line, ExprKind::Index(name.clone(), Box::new(idx)));
                if let Some(f) = &field {
                    cur = self.mk(line, ExprKind::Field(Box::new(cur), f.clone()));
                }
                value = self.mk(line, ExprKind::Binary(op, Box::new(cur), Box::new(value)));
            }
            return Ok(StmtKind::IndexAssign { name, field, index, value });
        }
        let ann = if self.eat_sym(":") { Some(self.ty()?) } else { None };
        let op = self.assign_op()?;
        let mut value = self.expr()?;
        if let Some(op) = op {
            let cur = self.mk(line, ExprKind::Var(name.clone()));
            value = self.mk(line, ExprKind::Binary(op, Box::new(cur), Box::new(value)));
        }
        Ok(StmtKind::Assign { name, ann, value, fresh: false })
    }

    fn assign_op(&mut self) -> R<Option<BinOp>> {
        match self.bump() {
            Tok::Sym("=") => Ok(None),
            Tok::Sym("+=") => Ok(Some(BinOp::Add)),
            Tok::Sym("-=") => Ok(Some(BinOp::Sub)),
            Tok::Sym("*=") => Ok(Some(BinOp::Mul)),
            _ => self.err("expected '='"),
        }
    }

    fn mk(&mut self, line: usize, kind: ExprKind) -> Expr {
        Expr { id: self.id(), line, kind }
    }

    /// Copy of an expression with fresh ids.
    fn renumber(&mut self, e: &Expr) -> Expr {
        let kind = match &e.kind {
            ExprKind::Neg(a) => ExprKind::Neg(Box::new(self.renumber(a))),
            ExprKind::Not(a) => ExprKind::Not(Box::new(self.renumber(a))),
            ExprKind::Binary(op, a, b) => {
                ExprKind::Binary(*op, Box::new(self.renumber(a)), Box::new(self.renumber(b)))
            }
            ExprKind::Index(n, i) => ExprKind::Index(n.clone(), Box::new(self.renumber(i))),
            ExprKind::ToFloat(a) => ExprKind::ToFloat(Box::new(self.renumber(a))),
            ExprKind::Field(a, f) => ExprKind::Field(Box::new(self.renumber(a)), f.clone()),
            k => k.clone(),
        };
        self.mk(e.line, kind)
    }

    pub fn expr(&mut self) -> R<Expr> {
        self.depth += 1;
        if self.depth > 64 {
            return self.err("expression nested too deeply");
        }
        let r = self.binary(0);
        self.depth -= 1;
        r
    }

    fn binary(&mut self, level: usize) -> R<Expr> {
        use BinOp::*;
        let line = self.line();
        match level {
            0 | 1 => {
                let (word, op) = if level == 0 { ("or", Or) } else { ("and", And) };
                let mut lhs = self.binary(level + 1)?;
                while self.eat_kw(word) {
                    let rhs = self.binary(level + 1)?;
                    lhs = self.mk(line, ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)));
                }
                Ok(lhs)
            }
            2 => {
                if self.eat_kw("not") {
                    let e = self.binary(2)?;
                    Ok(self.mk(line, ExprKind::Not(Box::new(e))))
                } else {
                    self.binary(3)
                }
            }
            3 => {
                // comparisons, also chained: 0 <= i < n
                let mut lhs = self.binary(4)?;
                let mut chain: Option<Expr> = None;
                loop {
                    let op = match self.peek() {
                        Tok::Sym("==") => Eq,
                        Tok::Sym("!=") => Ne,
                        Tok::Sym("<") => Lt,
                        Tok::Sym("<=") => Le,
                        Tok::Sym(">") => Gt,
                        Tok::Sym(">=") => Ge,
                        _ => break,
                    };
                    self.bump();
                    let rhs = self.binary(4)?;
                    let left = if chain.is_some() {
                        if has_call(&lhs) {
                            return self.err("function call in a chained comparison");
                        }
                        self.renumber(&lhs)
                    } else {
                        lhs
                    };
                    let cmp = self.mk(line, ExprKind::Binary(op, Box::new(left), Box::new(rhs.clone())));
                    chain = Some(match chain {
                        None => cmp,
                        Some(c) => self.mk(line, ExprKind::Binary(And, Box::new(c), Box::new(cmp))),
                    });
                    lhs = rhs;
                }
                Ok(chain.unwrap_or(lhs))
            }
            4 | 5 => {
                let mut lhs = self.binary(level + 1)?;
                loop {
                    let op = match (level, self.peek()) {
                        (4, Tok::Sym("+")) => Add,
                        (4, Tok::Sym("-")) => Sub,
                        (5, Tok::Sym("*")) => Mul,
                        (5, Tok::Sym("//")) => Div,
                        (5, Tok::Sym("%")) => Mod,
                        (5, Tok::Sym("/")) => FDiv,
                        _ => return Ok(lhs),
                    };
                    self.bump();
                    let rhs = self.binary(level + 1)?;
                    lhs = self.mk(line, ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)));
                }
            }
            _ => {
                if self.eat_sym("-") {
                    self.depth += 1;
                    if self.depth > 64 {
                        return self.err("expression nested too deeply");
                    }
                    let e = self.binary(6)?;
                    self.depth -= 1;
                    Ok(self.mk(line, ExprKind::Neg(Box::new(e))))
                } else {
                    self.atom()
                }
            }
        }
    }

    fn call(&mut self, line: usize, name: String) -> R<Expr> {
        self.sym("(")?;
        let mut args = Vec::new();
        while !self.eat_sym(")") {
            args.push(self.expr()?);
            if !self.eat_sym(",") {
                self.sym(")")?;
                break;
            }
        }
        Ok(self.mk(line, ExprKind::Call(name, args)))
    }

    fn atom(&mut self) -> R<Expr> {
        let line = self.line();
        if self.eat_sym("(") {
            let e = self.expr()?;
            self.sym(")")?;
            return Ok(e);
        }
        if self.eat_sym("[") {
            let mut items = Vec::new();
            while !self.eat_sym("]") {
                items.push(self.expr()?);
                if !self.eat_sym(",") {
                    self.sym("]")?;
                    break;
                }
            }
            return Ok(self.mk(line, ExprKind::ListLit(items)));
        }
        if let Tok::Int(v) = *self.peek() {
            self.bump();
            return Ok(self.mk(line, ExprKind::Int(v)));
        }
        if let Tok::Float(v) = *self.peek() {
            self.bump();
            return Ok(self.mk(line, ExprKind::Float(v)));
        }
        if self.eat_kw("float") {
            self.sym("(")?;
            let e = self.expr()?;
            self.sym(")")?;
            return Ok(self.mk(line, ExprKind::ToFloat(Box::new(e))));
        }
        if self.eat_kw("True") {
            return Ok(self.mk(line, ExprKind::Bool(true)));
        }
        if self.eat_kw("False") {
            return Ok(self.mk(line, ExprKind::Bool(false)));
        }
        if self.eat_kw("len") {
            self.sym("(")?;
            let n = self.name_or_result()?;
            self.sym(")")?;
            return Ok(self.mk(line, ExprKind::Len(n)));
        }
        if self.eat_kw("permutation") {
            self.sym("(")?;
            let a = self.name_or_result()?;
            self.sym(",")?;
            let b = self.name_or_result()?;
            self.sym(")")?;
            return Ok(self.mk(line, ExprKind::Permutation(a, b)));
        }
        if self.eat_kw("zeros") {
            self.sym("(")?;
            let n = self.expr()?;
            self.sym(")")?;
            return Ok(self.mk(line, ExprKind::Zeros(Box::new(n))));
        }
        if self.eat_kw("all") {
            self.sym("(")?;
            let body = self.expr()?;
            self.kw("for")?;
            let var = self.name()?;
            self.kw("in")?;
            self.kw("range")?;
            let (lo, hi) = self.range_args()?;
            self.sym(")")?;
            return Ok(self.mk(
                line,
                ExprKind::All { body: Box::new(body), var, lo: Box::new(lo), hi: Box::new(hi) },
            ));
        }
        let name = self.name_or_result()?;
        if self.is_sym("(") {
            return self.call(line, name);
        }
        let mut e = if self.eat_sym("[") {
            let i = self.expr()?;
            self.sym("]")?;
            self.mk(line, ExprKind::Index(name, Box::new(i)))
        } else {
            self.mk(line, ExprKind::Var(name))
        };
        if self.eat_sym(".") {
            let field = self.name()?;
            e = self.mk(line, ExprKind::Field(Box::new(e), field));
        }
        Ok(e)
    }

    fn name_or_result(&mut self) -> R<String> {
        if self.eat_kw("old") {
            self.sym("(")?;
            let n = self.name()?;
            self.sym(")")?;
            Ok(format!("$old.{n}"))
        } else if self.eat_kw("result") {
            Ok("result".into())
        } else {
            self.name()
        }
    }
}

pub fn has_call(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(..) => true,
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::ToFloat(a) | ExprKind::Field(a, _) | ExprKind::Zeros(a) | ExprKind::Index(_, a) => has_call(a),
        ExprKind::Binary(_, a, b) => has_call(a) || has_call(b),
        ExprKind::ListLit(v) => v.iter().any(has_call),
        ExprKind::All { body, lo, hi, .. } => has_call(body) || has_call(lo) || has_call(hi),
        _ => false,
    }
}
