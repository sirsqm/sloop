//! Type, effect and mutation checking.

use crate::ast::*;
use crate::Error;
use std::collections::HashMap;

type R<T> = Result<T, Error>;

/// Type of every expression, by id.
pub type Types = HashMap<usize, Type>;

#[derive(Clone)]
struct Var {
    ty: Type,
    /// May be reassigned (scalar) or modified (list).
    mutable: bool,
    /// A list created in this function, which may therefore be returned.
    owned: bool,
}

struct Ctx<'a> {
    fns: HashMap<&'a str, &'a Function>,
    f: &'a Function,
    vars: HashMap<String, Var>,
    structs: &'a [StructDef],
    specs: &'a [Function],
    types: &'a mut Types,
}

pub fn check(program: &Program) -> R<Types> {
    let fns = &program.fns;
    let mut types = Types::new();
    for s in &program.structs {
        if s.fields.is_empty() {
            return Err(Error::new(s.line, format!("struct '{}' has no fields", s.name)));
        }
        if fns.iter().any(|f| f.name == s.name) {
            return Err(Error::new(s.line, format!("'{}' is defined twice", s.name)));
        }
    }
    for s in &program.specs {
        if fns.iter().any(|f| f.name == s.name) || program.structs.iter().any(|d| d.name == s.name) {
            return Err(Error::new(s.line, format!("'{}' is defined twice", s.name)));
        }
    }
    let mut map = HashMap::new();
    for f in fns {
        if map.insert(f.name.as_str(), f).is_some() {
            return Err(Error::new(f.line, format!("'{}' is defined twice", f.name)));
        }
    }
    for f in fns {
        let mut cx = Ctx { fns: map.clone(), f, vars: HashMap::new(), structs: &program.structs, specs: &program.specs, types: &mut types };
        for p in &f.params {
            let v = Var { ty: p.ty, mutable: p.mutable, owned: false };
            if cx.vars.insert(p.name.clone(), v).is_some() {
                return Err(Error::new(f.line, format!("duplicate parameter '{}'", p.name)));
            }
        }
        if f.name == "main" && (!f.params.is_empty() || f.ret != Type::Unit || !f.requires.is_empty()) {
            return Err(Error::new(f.line, "main takes no parameters, return value or requires"));
        }
        for r in &f.requires {
            cx.spec(r)?;
        }
        // `old(xs)` is the list as it was when the function started.
        for p in &f.params {
            if let Type::List(_) = p.ty {
                cx.vars.insert(format!("$old.{}", p.name), Var { ty: p.ty, mutable: false, owned: false });
            }
        }
        if f.ret != Type::Unit {
            cx.vars.insert("result".into(), Var { ty: f.ret, mutable: false, owned: false });
        }
        for e in &f.ensures {
            cx.spec(e)?;
        }
        cx.vars.remove("result");
        let returns = cx.block(&f.body, true)?;
        if !returns && f.ret != Type::Unit {
            return Err(Error::new(f.line, format!("'{}' does not return a value on every path", f.name)));
        }
    }
    Ok(types)
}

impl<'a> Ctx<'a> {
    /// Returns true if every path through the block ends in return.
    fn block(&mut self, stmts: &[Stmt], top: bool) -> R<bool> {
        let outer = self.vars.clone();
        let mut returned = false;
        for s in stmts {
            if returned {
                return Err(Error::new(s.line, "code after return is never executed"));
            }
            returned = self.stmt(s, top)?;
        }
        self.vars = outer;
        Ok(returned)
    }

    fn stmt(&mut self, s: &Stmt, top: bool) -> R<bool> {
        let err = |m: String| Error::new(s.line, m);
        match &s.kind {
            StmtKind::Assign { name, ann, value, fresh } => {
                let ty = match &value.kind {
                    ExprKind::ListLit(items) => {
                        let elem = match (ann, items.first()) {
                            (Some(Type::List(e)), _) => *e,
                            (_, Some(first)) => match self.expr(first, false)? {
                                Type::F64 => Elem::F64,
                                Type::Struct(i) => Elem::Struct(i),
                                _ => Elem::I64,
                            },
                            _ => return Err(err("an empty list needs a type annotation".into())),
                        };
                        for i in items {
                            self.expect(i, elem.ty())?;
                        }
                        Type::List(elem)
                    }
                    ExprKind::Zeros(n) => {
                        self.expect(n, Type::I64)?;
                        match ann {
                            Some(Type::List(e)) => Type::List(*e),
                            _ => Type::List(Elem::I64),
                        }
                    }
                    ExprKind::Call(..) => self.call(value, true)?,
                    _ => self.expr(value, false)?,
                };
                self.types.insert(value.id, ty);
                if ty == Type::Unit {
                    return Err(err("this function returns nothing".into()));
                }
                if ann.is_some_and(|a| a != ty) {
                    return Err(err(format!("type mismatch: expected {}, found {}", ann.unwrap().name(), ty.name())));
                }
                let is_list = matches!(ty, Type::List(_));
                if let Some(v) = self.vars.get(name) {
                    if *fresh {
                        return Err(err(format!("'{name}' is already in use")));
                    }
                    if is_list || matches!(v.ty, Type::List(_)) {
                        return Err(err(format!("the list '{name}' cannot be reassigned")));
                    }
                    if !v.mutable {
                        return Err(err(format!("'{name}' is immutable (parameter or loop counter)")));
                    }
                    if v.ty != ty {
                        return Err(err(format!("'{name}' has type {}", v.ty.name())));
                    }
                } else {
                    let creates = matches!(value.kind, ExprKind::ListLit(_) | ExprKind::Zeros(_) | ExprKind::Call(..));
                    if is_list && (!top || !creates) {
                        return Err(err("lists can only be created directly in the function body".into()));
                    }
                    self.vars.insert(name.clone(), Var { ty, mutable: true, owned: is_list });
                }
                Ok(false)
            }
            StmtKind::Swap { name, i, j } => {
                let v = self.lookup(name, s.line)?;
                if !matches!(v.ty, Type::List(_)) || !v.mutable {
                    return Err(err(format!("'{name}' is not a list that may be modified")));
                }
                self.expect(i, Type::I64)?;
                self.expect(j, Type::I64)?;
                Ok(false)
            }
            StmtKind::FieldAssign { name, field, value } => {
                let v = self.lookup(name, s.line)?;
                if !v.mutable {
                    return Err(err(format!("'{name}' is immutable")));
                }
                let t = self.field(v.ty, field, s.line)?;
                self.expect(value, t)?;
                Ok(false)
            }
            StmtKind::IndexAssign { name, field, index, value } => {
                let v = self.lookup(name, s.line)?;
                let Type::List(elem) = v.ty else {
                    return Err(err(format!("'{name}' is not a list")));
                };
                if !v.mutable {
                    return Err(err(format!("'{name}' is not 'mut' and must not be modified")));
                }
                self.expect(index, Type::I64)?;
                let target = match field {
                    Some(f) => self.field(elem.ty(), f, s.line)?,
                    None => elem.ty(),
                };
                self.expect(value, target)?;
                Ok(false)
            }
            StmtKind::If { cond, then, els } => {
                self.expect(cond, Type::Bool)?;
                let a = self.block(then, false)?;
                let b = self.block(els, false)?;
                Ok(a && b)
            }
            StmtKind::While { cond, invariants, body } => {
                self.expect(cond, Type::Bool)?;
                for i in invariants {
                    self.spec(i)?;
                }
                self.block(body, false)?;
                Ok(false)
            }
            StmtKind::For { var, lo, hi, invariants, body } => {
                self.expect(lo, Type::I64)?;
                self.expect(hi, Type::I64)?;
                if self.vars.contains_key(var) {
                    return Err(err(format!("'{var}' is already in use")));
                }
                self.vars.insert(var.clone(), Var { ty: Type::I64, mutable: false, owned: false });
                for i in invariants {
                    self.spec(i)?;
                }
                self.block(body, false)?;
                self.vars.remove(var);
                Ok(false)
            }
            StmtKind::Return(value) => {
                match value {
                    Some(v) if matches!(self.f.ret, Type::List(_)) => {
                        let owned = match &v.kind {
                            ExprKind::Var(n) => Some(self.lookup(n, v.line)?),
                            _ => None,
                        };
                        match owned {
                            Some(o) if o.owned && o.ty == self.f.ret => {
                                self.types.insert(v.id, o.ty);
                            }
                            _ => return Err(err(format!("return the name of a {} created in this function", self.f.ret.name()))),
                        }
                    }
                    Some(v) if self.f.ret != Type::Unit => self.expect(v, self.f.ret)?,
                    None if self.f.ret == Type::Unit => {}
                    _ => return Err(err("return does not match the return type".into())),
                }
                Ok(true)
            }
            StmtKind::Assert(e) => {
                // A contract (unbounded integers), unless it calls a function of the program.
                if self.calls_code(e) {
                    self.expect(e, Type::Bool)?;
                } else {
                    self.spec(e)?;
                }
                Ok(false)
            }
            StmtKind::Print(e) => {
                if !self.f.uses_io {
                    return Err(err(format!("'{}' uses print but does not declare 'uses io'", self.f.name)));
                }
                let t = self.expr(e, false)?;
                if !matches!(t, Type::I64 | Type::F64 | Type::Bool) {
                    return Err(err("print only accepts i64, f64 and bool".into()));
                }
                Ok(false)
            }
            StmtKind::Call(c) => {
                if matches!(self.call(c, true)?, Type::List(_)) {
                    return Err(err("the returned list must be assigned to a new name".into()));
                }
                Ok(false)
            }
        }
    }

    fn calls_code(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Call(n, args) => {
                self.fns.contains_key(n.as_str())
                    || self.structs.iter().any(|s| &s.name == n)
                    || args.iter().any(|a| self.calls_code(a))
            }
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::ToFloat(a) | ExprKind::Field(a, _) | ExprKind::Index(_, a) => {
                self.calls_code(a)
            }
            ExprKind::Binary(_, a, b) => self.calls_code(a) || self.calls_code(b),
            _ => false,
        }
    }

    fn lookup(&self, name: &str, line: usize) -> R<Var> {
        self.vars.get(name).cloned().ok_or_else(|| {
            let msg = match name.strip_prefix("$old.") {
                Some(n) => format!("old({n}) needs a list parameter and is not allowed in requires"),
                None if name == "true" || name == "false" => format!("'{name}' is not defined, booleans are True and False"),
                None => format!("'{name}' is not defined"),
            };
            Error::new(line, msg)
        })
    }

    fn expect(&mut self, e: &Expr, want: Type) -> R<()> {
        let got = self.expr(e, false)?;
        if got != want {
            return Err(Error::new(e.line, format!("expected {}, found {}", want.name(), got.name())));
        }
        Ok(())
    }

    fn spec(&mut self, e: &Expr) -> R<()> {
        let t = self.expr(e, true)?;
        if t != Type::Bool {
            return Err(Error::new(e.line, "a contract must be a bool"));
        }
        Ok(())
    }

    /// `whole`: the call stands alone or is the entire right-hand side.
    fn call(&mut self, e: &Expr, whole: bool) -> R<Type> {
        let ExprKind::Call(name, args) = &e.kind else { unreachable!() };
        let err = |m: String| Error::new(e.line, m);
        if let Some(i) = self.structs.iter().position(|s| &s.name == name) {
            let fields = self.structs[i].fields.clone();
            if args.len() != fields.len() {
                return Err(err(format!("'{name}' has {} fields", fields.len())));
            }
            for (a, (_, t)) in args.iter().zip(fields) {
                self.expect(a, t)?;
            }
            self.types.insert(e.id, Type::Struct(i));
            return Ok(Type::Struct(i));
        }
        let callee = *self.fns.get(name.as_str()).ok_or_else(|| {
            let hint = if ["min", "max", "abs", "sum", "int"].contains(&name.as_str()) { " (there is no such builtin, write it yourself)" } else { "" };
            err(format!("unknown function '{name}'{hint}"))
        })?;
        if name == "main" {
            return Err(err("main cannot be called".into()));
        }
        if callee.uses_io && !self.f.uses_io {
            return Err(err(format!("'{name}' needs 'uses io', but '{}' does not declare it", self.f.name)));
        }
        if args.len() != callee.params.len() {
            return Err(err(format!("'{name}' expects {} arguments", callee.params.len())));
        }
        if !whole && callee.params.iter().any(|p| p.mutable) {
            return Err(err(format!("'{name}' modifies lists, so write the call alone or as 'x = {name}(...)', not inside an expression")));
        }
        for (i, (a, p)) in args.iter().zip(&callee.params).enumerate() {
            if !matches!(p.ty, Type::List(_)) {
                self.expect(a, p.ty)?;
                continue;
            }
            let ExprKind::Var(n) = &a.kind else {
                return Err(err("a list must be passed by name: assign it first, as in 'xs = [1, 2]'".into()));
            };
            if n.starts_with("$old.") {
                return Err(err("old(...) is only allowed in contracts".into()));
            }
            let v = self.lookup(n, a.line)?;
            if v.ty != p.ty {
                return Err(err(format!("'{n}' is not a {}", p.ty.name())));
            }
            if p.mutable {
                if !v.mutable {
                    return Err(err(format!("'{n}' is not 'mut'")));
                }
                // No aliasing: a mutable list may appear only once.
                let twice = args.iter().enumerate().any(|(j, b)| j != i && matches!(&b.kind, ExprKind::Var(m) if m == n));
                if twice {
                    return Err(err(format!("'{n}' is passed as mutable and a second time")));
                }
            }
        }
        if !whole && matches!(callee.ret, Type::List(_)) {
            return Err(err(format!("the list returned by '{name}' must be assigned to a new name")));
        }
        self.types.insert(e.id, callee.ret);
        Ok(callee.ret)
    }

    fn field(&self, ty: Type, field: &str, line: usize) -> R<Type> {
        let Type::Struct(i) = ty else {
            return Err(Error::new(line, format!("{} has no fields", ty.name())));
        };
        self.structs[i]
            .fields
            .iter()
            .find(|(n, _)| n == field)
            .map(|(_, t)| *t)
            .ok_or_else(|| Error::new(line, format!("'{}' has no field '{field}'", self.structs[i].name)))
    }

    fn expr(&mut self, e: &Expr, spec: bool) -> R<Type> {
        let t = self.expr_inner(e, spec)?;
        self.types.insert(e.id, t);
        Ok(t)
    }

    fn expr_inner(&mut self, e: &Expr, spec: bool) -> R<Type> {
        let err = |m: &str| Error::new(e.line, m);
        if !spec && matches!(&e.kind, ExprKind::Index(n, _) | ExprKind::Len(n) if n.starts_with("$old.")) {
            return Err(err("old(...) is only allowed in contracts"));
        }
        let want = |cx: &mut Self, x: &Expr, t: Type| -> R<()> {
            if cx.expr(x, spec)? != t {
                return Err(Error::new(x.line, format!("expected {}", t.name())));
            }
            Ok(())
        };
        Ok(match &e.kind {
            ExprKind::Int(_) => Type::I64,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Float(_) => Type::F64,
            ExprKind::ToFloat(a) => {
                want(self, a, Type::I64)?;
                Type::F64
            }
            ExprKind::Permutation(a, b) => {
                if !spec {
                    return Err(err("permutation(...) is only allowed in contracts"));
                }
                for n in [a, b] {
                    if self.lookup(n, e.line)?.ty != Type::List(Elem::I64) {
                        return Err(err("permutation works on list[i64]"));
                    }
                }
                Type::Bool
            }
            ExprKind::Field(base, f) => {
                let t = self.expr(base, spec)?;
                self.field(t, f, e.line)?
            }
            ExprKind::Var(n) => {
                let t = self.lookup(n, e.line)?.ty;
                if matches!(t, Type::List(_)) {
                    return Err(err("a list cannot be used as a value here"));
                }
                t
            }
            ExprKind::Neg(a) => match self.expr(a, spec)? {
                t @ (Type::I64 | Type::F64) => t,
                _ => return Err(err("expected a number")),
            },
            ExprKind::Not(a) => {
                want(self, a, Type::Bool)?;
                Type::Bool
            }
            ExprKind::Binary(op, a, b) => {
                use BinOp::*;
                match op {
                    And | Or => {
                        want(self, a, Type::Bool)?;
                        want(self, b, Type::Bool)?;
                        Type::Bool
                    }
                    Eq | Ne => {
                        let t = self.expr(a, spec)?;
                        if matches!(t, Type::Struct(_)) {
                            return Err(err("structs cannot be compared"));
                        }
                        want(self, b, t)?;
                        Type::Bool
                    }
                    _ => {
                        let t = self.expr(a, spec)?;
                        let ok = match op {
                            Div | Mod => t == Type::I64,
                            FDiv => t == Type::F64,
                            _ => matches!(t, Type::I64 | Type::F64),
                        };
                        if !ok {
                            return Err(err("wrong operand type ('//' and '%' need i64, '/' needs f64)"));
                        }
                        want(self, b, t)?;
                        if matches!(op, Lt | Le | Gt | Ge) { Type::Bool } else { t }
                    }
                }
            }
            ExprKind::Index(n, i) => {
                let Type::List(elem) = self.lookup(n, e.line)?.ty else {
                    return Err(err("only lists can be indexed"));
                };
                want(self, i, Type::I64)?;
                elem.ty()
            }
            ExprKind::Len(n) => {
                if !matches!(self.lookup(n, e.line)?.ty, Type::List(_)) {
                    return Err(err("len only works on lists"));
                }
                Type::I64
            }
            ExprKind::Call(name, args) if self.specs.iter().any(|s| &s.name == name) => {
                if !spec {
                    return Err(err("a spec fn can only be used in contracts"));
                }
                if args.len() != 1 {
                    return Err(err("a spec fn takes one argument"));
                }
                want(self, &args[0], Type::I64)?;
                Type::I64
            }
            ExprKind::Call(..) => {
                if spec {
                    return Err(err("contracts must not call functions"));
                }
                self.call(e, false)?
            }
            ExprKind::ListLit(_) | ExprKind::Zeros(_) => {
                return Err(err("lists only as 'name = [...]' or 'name = zeros(n)'"))
            }
            ExprKind::All { body, var, lo, hi } => {
                if !spec {
                    return Err(err("all(...) is only allowed in contracts"));
                }
                want(self, lo, Type::I64)?;
                want(self, hi, Type::I64)?;
                if self.vars.contains_key(var) {
                    return Err(err("name in all(...) is already in use"));
                }
                self.vars.insert(var.clone(), Var { ty: Type::I64, mutable: false, owned: false });
                let r = want(self, body, Type::Bool);
                self.vars.remove(var);
                r?;
                Type::Bool
            }
        })
    }
}
