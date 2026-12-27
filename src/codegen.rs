//! Erzeugt LLVM IR als Text. Bewiesene Pflichten erzeugen keine Prüfung und
//! dürfen als `nsw` / `inbounds` an LLVM weitergegeben werden.

use crate::ast::*;
use crate::verify::{Key, Kind};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[derive(Clone)]
enum Slot {
    /// Zeiger auf einen Stack-Platz mit diesem Typ.
    Scalar(String, Type),
    List { ptr: String, len: String },
}

struct Gen<'a> {
    fns: &'a HashMap<&'a str, &'a Function>,
    proven: &'a HashSet<Key>,
    f: &'a Function,
    out: String,
    allocas: String,
    strings: &'a mut Vec<String>,
    n: usize,
    env: HashMap<String, Slot>,
    heap: Vec<String>,
}

fn llty(t: Type) -> &'static str {
    match t {
        Type::I64 => "i64",
        Type::Bool => "i1",
        Type::Unit => "void",
        Type::List => "ptr",
    }
}

pub fn emit(fns: &[Function], proven: &HashSet<Key>) -> String {
    let map: HashMap<&str, &Function> = fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut strings = Vec::new();
    let mut body = String::new();
    for f in fns {
        let mut g = Gen {
            fns: &map,
            proven,
            f,
            out: String::new(),
            allocas: String::new(),
            strings: &mut strings,
            n: 0,
            env: HashMap::new(),
            heap: Vec::new(),
        };
        g.function(&mut body);
    }
    let mut m = String::from(
        "declare i32 @printf(ptr, ...)\n\
         declare i32 @dprintf(i32, ptr, ...)\n\
         declare ptr @calloc(i64, i64)\n\
         declare void @free(ptr)\n\
         declare void @exit(i32) noreturn\n\
         declare {i64, i1} @llvm.sadd.with.overflow.i64(i64, i64)\n\
         declare {i64, i1} @llvm.ssub.with.overflow.i64(i64, i64)\n\
         declare {i64, i1} @llvm.smul.with.overflow.i64(i64, i64)\n\
         declare {i128, i1} @llvm.sadd.with.overflow.i128(i128, i128)\n\
         declare {i128, i1} @llvm.ssub.with.overflow.i128(i128, i128)\n\
         declare {i128, i1} @llvm.smul.with.overflow.i128(i128, i128)\n\
         @.int = private constant [6 x i8] c\"%lld\\0A\\00\"\n\
         @.str = private constant [4 x i8] c\"%s\\0A\\00\"\n\
         @.true = private constant [5 x i8] c\"True\\00\"\n\
         @.false = private constant [6 x i8] c\"False\\00\"\n\
         define internal void @sl_fail(ptr %msg) noreturn cold {\n\
         \x20 call i32 (i32, ptr, ...) @dprintf(i32 2, ptr @.str, ptr %msg)\n\
         \x20 call void @exit(i32 101)\n\
         \x20 unreachable\n\
         }\n",
    );
    for (i, s) in strings.iter().enumerate() {
        // Meldungen als Bytes kodieren, damit Umlaute und Anführungszeichen sicher sind.
        let mut enc = String::new();
        for b in s.bytes() {
            if (b' '..=b'~').contains(&b) && b != b'"' && b != b'\\' {
                enc.push(b as char);
            } else {
                write!(enc, "\\{b:02X}").unwrap();
            }
        }
        writeln!(m, "@.msg{i} = private constant [{} x i8] c\"{enc}\\00\"", s.len() + 1).unwrap();
    }
    m.push_str(&body);
    if map.contains_key("main") {
        m.push_str("define i32 @main() {\n  call void @sl_main()\n  ret i32 0\n}\n");
    }
    m
}

impl<'a> Gen<'a> {
    fn tmp(&mut self) -> String {
        self.n += 1;
        format!("%t{}", self.n)
    }
    fn label(&mut self) -> String {
        self.n += 1;
        format!("L{}", self.n)
    }
    fn line(&mut self, s: impl AsRef<str>) {
        self.out.push_str("  ");
        self.out.push_str(s.as_ref());
        self.out.push('\n');
    }
    fn place(&mut self, l: &str) {
        writeln!(self.out, "{l}:").unwrap();
    }
    fn val(&mut self, rhs: impl AsRef<str>) -> String {
        let t = self.tmp();
        self.line(format!("{t} = {}", rhs.as_ref()));
        t
    }
    fn alloca(&mut self, ty: &str) -> String {
        self.n += 1;
        let p = format!("%a{}", self.n);
        writeln!(self.allocas, "  {p} = alloca {ty}").unwrap();
        p
    }

    /// Bricht mit Meldung ab, wenn `ok` falsch ist.
    fn guard(&mut self, ok: &str, line: usize, what: &str) {
        let (yes, no) = (self.label(), self.label());
        let id = self.strings.len();
        self.strings.push(format!("sloop: Zeile {line}: {what} verletzt"));
        self.line(format!("br i1 {ok}, label %{yes}, label %{no}"));
        self.place(&no);
        self.line(format!("call void @sl_fail(ptr @.msg{id})"));
        self.line("unreachable");
        self.place(&yes);
    }

    fn is_proven(&self, id: usize, k: Kind) -> bool {
        self.proven.contains(&(id, k))
    }

    fn checked(&mut self, ty: &str, op: &str, a: &str, b: &str, line: usize) -> String {
        let pair = self.val(format!("call {{{ty}, i1}} @llvm.s{op}.with.overflow.{ty}({ty} {a}, {ty} {b})"));
        let r = self.val(format!("extractvalue {{{ty}, i1}} {pair}, 0"));
        let o = self.val(format!("extractvalue {{{ty}, i1}} {pair}, 1"));
        let ok = self.val(format!("xor i1 {o}, true"));
        self.guard(&ok, line, "Überlauf-Prüfung");
        r
    }

    fn function(&mut self, module: &mut String) {
        let f = self.f;
        let mut params = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            if p.ty == Type::List {
                // Kein Aliasing: in Sloop garantiert der Prüfer das, C-Aufrufer müssen es einhalten.
                let ro = if p.mutable { "" } else { " readonly" };
                params.push(format!("ptr noalias{ro} %p{i}, i64 %n{i}"));
                self.env.insert(p.name.clone(), Slot::List { ptr: format!("%p{i}"), len: format!("%n{i}") });
            } else {
                let ty = llty(p.ty);
                params.push(format!("{ty} %p{i}"));
                let a = self.alloca(ty);
                self.line(format!("store {ty} %p{i}, ptr {a}"));
                self.env.insert(p.name.clone(), Slot::Scalar(a, p.ty));
            }
        }
        if self.block(&f.body) {
            self.finish(f.id, f.line, None);
        }
        writeln!(
            module,
            "define {} @sl_{}({}) {{\nentry:\n{}{}}}",
            llty(f.ret),
            f.name,
            params.join(", "),
            self.allocas,
            self.out
        )
        .unwrap();
    }

    /// ensures prüfen, Listen freigeben, zurückkehren.
    fn finish(&mut self, site: usize, line: usize, result: Option<String>) {
        let f = self.f;
        if let Some(r) = &result {
            let ty = llty(f.ret);
            let a = self.alloca(ty);
            self.line(format!("store {ty} {r}, ptr {a}"));
            self.env.insert("result".into(), Slot::Scalar(a, f.ret));
        }
        for (k, e) in f.ensures.iter().enumerate() {
            if !self.is_proven(site, Kind::Ensures(k)) {
                let ok = self.spec(e);
                self.guard(&ok, line, &format!("ensures aus Zeile {}", e.line));
            }
        }
        self.env.remove("result");
        for p in self.heap.clone() {
            self.line(format!("call void @free(ptr {p})"));
        }
        match result {
            Some(r) => self.line(format!("ret {} {r}", llty(f.ret))),
            None => self.line("ret void"),
        }
    }

    fn block(&mut self, stmts: &[Stmt]) -> bool {
        let outer = self.env.clone();
        let mut falls = true;
        for s in stmts {
            falls = self.stmt(s);
            if !falls {
                break;
            }
        }
        self.env = outer;
        falls
    }

    fn element(&mut self, name: &str, idx: &str, id: usize, line: usize) -> String {
        let Slot::List { ptr, len } = self.env[name].clone() else { unreachable!() };
        let inb = if self.is_proven(id, Kind::Bounds) {
            "inbounds "
        } else {
            // Vorzeichenloser Vergleich deckt negative Indizes mit ab.
            let ok = self.val(format!("icmp ult i64 {idx}, {len}"));
            self.guard(&ok, line, "Index-Prüfung");
            ""
        };
        self.val(format!("getelementptr {inb}i64, ptr {ptr}, i64 {idx}"))
    }

    fn invariants(&mut self, s: &Stmt, invariants: &[Expr], entry: bool) {
        for (k, inv) in invariants.iter().enumerate() {
            let kind = if entry { Kind::InvEntry(k) } else { Kind::InvKeep(k) };
            if !self.is_proven(s.id, kind) {
                let ok = self.spec(inv);
                self.guard(&ok, inv.line, "invariant");
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Assign { name, value, .. } => match &value.kind {
                ExprKind::ListLit(items) => {
                    let vals: Vec<String> = items.iter().map(|i| self.expr(i)).collect();
                    let len = vals.len().to_string();
                    let ptr = self.new_list(name, &len, value.line);
                    for (i, v) in vals.iter().enumerate() {
                        let p = self.val(format!("getelementptr inbounds i64, ptr {ptr}, i64 {i}"));
                        self.line(format!("store i64 {v}, ptr {p}"));
                    }
                }
                ExprKind::Zeros(n) => {
                    let len = self.expr(n);
                    if !self.is_proven(value.id, Kind::Size) {
                        let ok = self.val(format!("icmp ult i64 {len}, 1152921504606846976"));
                        self.guard(&ok, value.line, "Listengröße");
                    }
                    self.new_list(name, &len, value.line);
                }
                _ => {
                    let v = self.expr(value);
                    let (slot, ty) = match self.env.get(name) {
                        Some(Slot::Scalar(a, t)) => (a.clone(), *t),
                        _ => {
                            let t = self.type_of(value);
                            let a = self.alloca(llty(t));
                            self.env.insert(name.clone(), Slot::Scalar(a.clone(), t));
                            (a, t)
                        }
                    };
                    self.line(format!("store {} {v}, ptr {slot}", llty(ty)));
                }
            },
            StmtKind::IndexAssign { name, index, value } => {
                let i = self.expr(index);
                let v = self.expr(value);
                let p = self.element(name, &i, s.id, s.line);
                self.line(format!("store i64 {v}, ptr {p}"));
            }
            StmtKind::If { cond, then, els } => {
                let c = self.expr(cond);
                let (a, b, end) = (self.label(), self.label(), self.label());
                self.line(format!("br i1 {c}, label %{a}, label %{b}"));
                self.place(&a);
                let af = self.block(then);
                if af {
                    self.line(format!("br label %{end}"));
                }
                self.place(&b);
                let bf = self.block(els);
                if bf {
                    self.line(format!("br label %{end}"));
                }
                if !af && !bf {
                    return false;
                }
                self.place(&end);
            }
            StmtKind::While { cond, invariants, body } => {
                self.invariants(s, invariants, true);
                let (head, inner, end) = (self.label(), self.label(), self.label());
                self.line(format!("br label %{head}"));
                self.place(&head);
                let c = self.expr(cond);
                self.line(format!("br i1 {c}, label %{inner}, label %{end}"));
                self.place(&inner);
                if self.block(body) {
                    self.invariants(s, invariants, false);
                    self.line(format!("br label %{head}"));
                }
                self.place(&end);
            }
            StmtKind::For { var, lo, hi, invariants, body } => {
                let lo = self.expr(lo);
                let hi = self.expr(hi);
                let slot = self.alloca("i64");
                self.line(format!("store i64 {lo}, ptr {slot}"));
                self.env.insert(var.clone(), Slot::Scalar(slot.clone(), Type::I64));
                self.invariants(s, invariants, true);
                let (head, inner, end) = (self.label(), self.label(), self.label());
                self.line(format!("br label %{head}"));
                self.place(&head);
                let i = self.val(format!("load i64, ptr {slot}"));
                let c = self.val(format!("icmp slt i64 {i}, {hi}"));
                self.line(format!("br i1 {c}, label %{inner}, label %{end}"));
                self.place(&inner);
                if self.block(body) {
                    let i = self.val(format!("load i64, ptr {slot}"));
                    let next = self.val(format!("add nsw i64 {i}, 1"));
                    self.line(format!("store i64 {next}, ptr {slot}"));
                    self.invariants(s, invariants, false);
                    self.line(format!("br label %{head}"));
                }
                self.place(&end);
                self.env.remove(var);
            }
            StmtKind::Return(value) => {
                let r = value.as_ref().map(|v| self.expr(v));
                self.finish(s.id, s.line, r);
                return false;
            }
            StmtKind::Assert(e) => {
                let c = self.expr(e);
                if !self.is_proven(s.id, Kind::Assert) {
                    self.guard(&c, s.line, "assert");
                }
            }
            StmtKind::Print(e) => {
                let v = self.expr(e);
                if self.type_of(e) == Type::Bool {
                    let p = self.val(format!("select i1 {v}, ptr @.true, ptr @.false"));
                    self.val(format!("call i32 (ptr, ...) @printf(ptr @.str, ptr {p})"));
                } else {
                    self.val(format!("call i32 (ptr, ...) @printf(ptr @.int, i64 {v})"));
                }
            }
            StmtKind::Call(c) => {
                self.expr(c);
            }
        }
        true
    }

    fn new_list(&mut self, name: &str, len: &str, line: usize) -> String {
        // calloc(0) darf NULL liefern, darum mindestens ein Element.
        let empty = self.val(format!("icmp eq i64 {len}, 0"));
        let n = self.val(format!("select i1 {empty}, i64 1, i64 {len}"));
        let ptr = self.val(format!("call ptr @calloc(i64 {n}, i64 8)"));
        let ok = self.val(format!("icmp ne ptr {ptr}, null"));
        self.guard(&ok, line, "Speicherreservierung");
        self.heap.push(ptr.clone());
        self.env.insert(name.to_string(), Slot::List { ptr: ptr.clone(), len: len.to_string() });
        ptr
    }

    fn type_of(&self, e: &Expr) -> Type {
        match &e.kind {
            ExprKind::Bool(_) | ExprKind::Not(_) | ExprKind::All { .. } => Type::Bool,
            ExprKind::Binary(op, ..) => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => Type::I64,
                _ => Type::Bool,
            },
            ExprKind::Var(n) => match &self.env[n] {
                Slot::Scalar(_, t) => *t,
                Slot::List { .. } => Type::List,
            },
            ExprKind::Call(n, _) => self.fns[n.as_str()].ret,
            _ => Type::I64,
        }
    }

    fn load(&mut self, name: &str) -> String {
        let Slot::Scalar(a, t) = self.env[name].clone() else { unreachable!() };
        self.val(format!("load {}, ptr {a}", llty(t)))
    }

    fn expr(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => v.to_string(),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => self.load(n),
            ExprKind::Neg(a) => {
                let a = self.expr(a);
                if self.is_proven(e.id, Kind::Overflow) {
                    self.val(format!("sub nsw i64 0, {a}"))
                } else {
                    self.checked("i64", "sub", "0", &a, e.line)
                }
            }
            ExprKind::Not(a) => {
                let a = self.expr(a);
                self.val(format!("xor i1 {a}, true"))
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => self.short_circuit(*op, a, b, false),
            ExprKind::Binary(op, a, b) => {
                let ty = llty(self.type_of(a));
                let a = self.expr(a);
                let b = self.expr(b);
                use BinOp::*;
                match op {
                    Add | Sub | Mul => {
                        let name = match op {
                            Add => "add",
                            Sub => "sub",
                            _ => "mul",
                        };
                        if self.is_proven(e.id, Kind::Overflow) {
                            self.val(format!("{name} nsw i64 {a}, {b}"))
                        } else {
                            self.checked("i64", name, &a, &b, e.line)
                        }
                    }
                    Div | Mod => {
                        if !self.is_proven(e.id, Kind::DivZero) {
                            let ok = self.val(format!("icmp ne i64 {b}, 0"));
                            self.guard(&ok, e.line, "Division durch null:");
                        }
                        if *op == Div {
                            if !self.is_proven(e.id, Kind::Overflow) {
                                let x = self.val(format!("icmp eq i64 {a}, -9223372036854775808"));
                                let y = self.val(format!("icmp eq i64 {b}, -1"));
                                let both = self.val(format!("and i1 {x}, {y}"));
                                let ok = self.val(format!("xor i1 {both}, true"));
                                self.guard(&ok, e.line, "Überlauf-Prüfung");
                            }
                            self.floor_div("i64", &a, &b)
                        } else {
                            // MIN % -1 wäre in LLVM undefiniert; das Ergebnis ist immer 0.
                            let m1 = self.val(format!("icmp eq i64 {b}, -1"));
                            let safe = self.val(format!("select i1 {m1}, i64 1, i64 {b}"));
                            self.floor_mod("i64", &a, &safe)
                        }
                    }
                    _ => self.compare(*op, ty, &a, &b),
                }
            }
            ExprKind::Index(n, i) => {
                let i = self.expr(i);
                let p = self.element(n, &i, e.id, e.line);
                self.val(format!("load i64, ptr {p}"))
            }
            ExprKind::Len(n) => match &self.env[n] {
                Slot::List { len, .. } => len.clone(),
                _ => unreachable!(),
            },
            ExprKind::Call(name, args) => self.call(e, name, args),
            _ => unreachable!("vom Typprüfer ausgeschlossen"),
        }
    }

    fn compare(&mut self, op: BinOp, ty: &str, a: &str, b: &str) -> String {
        let c = match op {
            BinOp::Eq => "eq",
            BinOp::Ne => "ne",
            BinOp::Lt => "slt",
            BinOp::Le => "sle",
            BinOp::Gt => "sgt",
            BinOp::Ge => "sge",
            _ => unreachable!(),
        };
        self.val(format!("icmp {c} {ty} {a}, {b}"))
    }

    /// true, wenn C-Division und abrundende Division sich unterscheiden.
    fn needs_adjust(&mut self, ty: &str, a: &str, b: &str) -> String {
        let r = self.val(format!("srem {ty} {a}, {b}"));
        let nz = self.val(format!("icmp ne {ty} {r}, 0"));
        let x = self.val(format!("xor {ty} {a}, {b}"));
        let neg = self.val(format!("icmp slt {ty} {x}, 0"));
        self.val(format!("and i1 {nz}, {neg}"))
    }

    fn floor_div(&mut self, ty: &str, a: &str, b: &str) -> String {
        let q = self.val(format!("sdiv {ty} {a}, {b}"));
        let adj = self.needs_adjust(ty, a, b);
        let z = self.val(format!("zext i1 {adj} to {ty}"));
        self.val(format!("sub {ty} {q}, {z}"))
    }

    fn floor_mod(&mut self, ty: &str, a: &str, b: &str) -> String {
        let r = self.val(format!("srem {ty} {a}, {b}"));
        let adj = self.needs_adjust(ty, a, b);
        let fixed = self.val(format!("add {ty} {r}, {b}"));
        self.val(format!("select i1 {adj}, {ty} {fixed}, {ty} {r}"))
    }

    fn short_circuit(&mut self, op: BinOp, a: &Expr, b: &Expr, spec: bool) -> String {
        let slot = self.alloca("i1");
        let a = if spec { self.spec(a) } else { self.expr(a) };
        self.line(format!("store i1 {a}, ptr {slot}"));
        let (rhs, end) = (self.label(), self.label());
        let (t, f) = if op == BinOp::And { (&rhs, &end) } else { (&end, &rhs) };
        self.line(format!("br i1 {a}, label %{t}, label %{f}"));
        self.place(&rhs);
        let b = if spec { self.spec(b) } else { self.expr(b) };
        self.line(format!("store i1 {b}, ptr {slot}"));
        self.line(format!("br label %{end}"));
        self.place(&end);
        self.val(format!("load i1, ptr {slot}"))
    }

    fn call(&mut self, e: &Expr, name: &str, args: &[Expr]) -> String {
        let callee: &Function = self.fns[name];
        let mut passed = Vec::new();
        let mut inner = HashMap::new();
        for (a, p) in args.iter().zip(&callee.params) {
            if p.ty == Type::List {
                let ExprKind::Var(n) = &a.kind else { unreachable!() };
                let Slot::List { ptr, len } = self.env[n].clone() else { unreachable!() };
                passed.push(format!("ptr {ptr}, i64 {len}"));
                inner.insert(p.name.clone(), Slot::List { ptr, len });
            } else {
                let v = self.expr(a);
                let ty = llty(p.ty);
                passed.push(format!("{ty} {v}"));
                let slot = self.alloca(ty);
                self.line(format!("store {ty} {v}, ptr {slot}"));
                inner.insert(p.name.clone(), Slot::Scalar(slot, p.ty));
            }
        }
        // Unbewiesene requires an der Aufrufstelle prüfen.
        let caller = std::mem::replace(&mut self.env, inner);
        for (k, r) in callee.requires.iter().enumerate() {
            if !self.is_proven(e.id, Kind::Requires(k)) {
                let ok = self.spec(r);
                self.guard(&ok, e.line, &format!("requires von {name}"));
            }
        }
        self.env = caller;
        let call = format!("call {} @sl_{name}({})", llty(callee.ret), passed.join(", "));
        if callee.ret == Type::Unit {
            self.line(call);
            String::new()
        } else {
            self.val(call)
        }
    }

    /// Vertrag zur Laufzeit auswerten. Gerechnet wird mit i128 und Überlaufprüfung,
    /// weil Verträge mathematische ganze Zahlen meinen.
    fn spec(&mut self, e: &Expr) -> String {
        if self.type_of_spec(e) == Type::I64 {
            return self.spec_int(e);
        }
        match &e.kind {
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => self.load(n),
            ExprKind::Not(a) => {
                let a = self.spec(a);
                self.val(format!("xor i1 {a}, true"))
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => self.short_circuit(*op, a, b, true),
            ExprKind::Binary(op, a, b) => {
                let ty = if self.type_of_spec(a) == Type::Bool { "i1" } else { "i128" };
                let a = self.spec(a);
                let b = self.spec(b);
                self.compare(*op, ty, &a, &b)
            }
            ExprKind::Call(..) => unreachable!(),
            ExprKind::All { body, var, lo, hi } => {
                let lo = self.spec_int(lo);
                let hi = self.spec_int(hi);
                let idx = self.alloca("i128");
                let res = self.alloca("i1");
                self.line(format!("store i128 {lo}, ptr {idx}"));
                self.line(format!("store i1 true, ptr {res}"));
                let (head, inner, step, fail, end) =
                    (self.label(), self.label(), self.label(), self.label(), self.label());
                self.line(format!("br label %{head}"));
                self.place(&head);
                let i = self.val(format!("load i128, ptr {idx}"));
                let c = self.val(format!("icmp slt i128 {i}, {hi}"));
                self.line(format!("br i1 {c}, label %{inner}, label %{end}"));
                self.place(&inner);
                let small = self.alloca("i64");
                let t = self.val(format!("trunc i128 {i} to i64"));
                self.line(format!("store i64 {t}, ptr {small}"));
                self.env.insert(var.clone(), Slot::Scalar(small, Type::I64));
                let ok = self.spec(body);
                self.env.remove(var);
                self.line(format!("br i1 {ok}, label %{step}, label %{fail}"));
                self.place(&step);
                let next = self.val(format!("add i128 {i}, 1"));
                self.line(format!("store i128 {next}, ptr {idx}"));
                self.line(format!("br label %{head}"));
                self.place(&fail);
                self.line(format!("store i1 false, ptr {res}"));
                self.line(format!("br label %{end}"));
                self.place(&end);
                self.val(format!("load i1, ptr {res}"))
            }
            _ => unreachable!(),
        }
    }

    fn type_of_spec(&self, e: &Expr) -> Type {
        self.type_of(e)
    }

    fn spec_int(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => v.to_string(),
            ExprKind::Var(n) => {
                let v = self.load(n);
                self.val(format!("sext i64 {v} to i128"))
            }
            ExprKind::Len(n) => {
                let Slot::List { len, .. } = self.env[n].clone() else { unreachable!() };
                self.val(format!("sext i64 {len} to i128"))
            }
            ExprKind::Neg(a) => {
                let a = self.spec_int(a);
                self.checked("i128", "sub", "0", &a, e.line)
            }
            ExprKind::Index(n, i) => {
                let i = self.spec_int(i);
                let Slot::List { ptr, len } = self.env[n].clone() else { unreachable!() };
                let len = self.val(format!("sext i64 {len} to i128"));
                let ok = self.val(format!("icmp ult i128 {i}, {len}"));
                self.guard(&ok, e.line, "Index-Prüfung im Vertrag");
                let t = self.val(format!("trunc i128 {i} to i64"));
                let p = self.val(format!("getelementptr i64, ptr {ptr}, i64 {t}"));
                let v = self.val(format!("load i64, ptr {p}"));
                self.val(format!("sext i64 {v} to i128"))
            }
            ExprKind::Binary(op, a, b) => {
                let a = self.spec_int(a);
                let b = self.spec_int(b);
                match op {
                    BinOp::Add => self.checked("i128", "add", &a, &b, e.line),
                    BinOp::Sub => self.checked("i128", "sub", &a, &b, e.line),
                    BinOp::Mul => self.checked("i128", "mul", &a, &b, e.line),
                    BinOp::Div | BinOp::Mod => {
                        let nz = self.val(format!("icmp ne i128 {b}, 0"));
                        self.guard(&nz, e.line, "Division durch null:");
                        let m1 = self.val(format!("icmp eq i128 {b}, -1"));
                        let min = self.val(format!("icmp eq i128 {a}, -170141183460469231731687303715884105728"));
                        let both = self.val(format!("and i1 {m1}, {min}"));
                        let ok = self.val(format!("xor i1 {both}, true"));
                        self.guard(&ok, e.line, "Überlauf-Prüfung");
                        if *op == BinOp::Div {
                            self.floor_div("i128", &a, &b)
                        } else {
                            self.floor_mod("i128", &a, &b)
                        }
                    }
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
    }
}
