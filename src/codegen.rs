//! Emits LLVM IR as text. Proven obligations emit no check and may be passed
//! on to LLVM as `nsw` / `inbounds`.

use crate::ast::*;
use crate::check::Types;
use crate::spec::SpecTable;
use crate::verify::{Key, Kind};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[derive(Clone)]
enum Slot {
    /// Pointer to a stack slot of this type.
    Scalar(String, Type),
    List { ptr: String, len: String, elem: Elem },
}

struct Gen<'a> {
    structs: &'a [StructDef],
    types: &'a Types,
    specs: &'a [SpecTable],
    fns: &'a HashMap<&'a str, &'a Function>,
    proven: &'a HashSet<Key>,
    f: &'a Function,
    out: String,
    allocas: String,
    strings: &'a mut Vec<String>,
    n: usize,
    env: HashMap<String, Slot>,
    heap: Vec<String>,
    /// Parameters whose `old(...)` copy is actually read by a runtime check.
    old_used: HashSet<String>,
}

fn elem_ty(e: Elem, structs: &[StructDef]) -> String {
    llty_of(e.ty(), structs)
}

fn llty_of(t: Type, structs: &[StructDef]) -> String {
    match t {
        Type::I64 => "i64".into(),
        Type::F64 => "double".into(),
        Type::Bool => "i1".into(),
        Type::Unit => "void".into(),
        Type::List(_) => "{ptr, i64}".into(),
        Type::Struct(i) => format!("%s.{}", structs[i].name),
    }
}

/// Floating point constants are written as their exact bit pattern.
fn float(v: f64) -> String {
    format!("0x{:016X}", v.to_bits())
}

pub fn emit(program: &Program, types: &Types, specs: &[SpecTable], proven: &HashSet<Key>) -> String {
    let fns = &program.fns;
    let map: HashMap<&str, &Function> = fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut strings = Vec::new();
    let mut body = String::new();
    for f in fns {
        let mut g = Gen {
            structs: &program.structs,
            types,
            specs,
            fns: &map,
            proven,
            f,
            out: String::new(),
            allocas: String::new(),
            strings: &mut strings,
            n: 0,
            env: HashMap::new(),
            heap: Vec::new(),
            old_used: HashSet::new(),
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
         declare double @llvm.fabs.f64(double)\n\
         @.float = private constant [7 x i8] c\"%.15g\\0A\\00\"\n\
         @.str = private constant [4 x i8] c\"%s\\0A\\00\"\n\
         @.true = private constant [5 x i8] c\"True\\00\"\n\
         @.false = private constant [6 x i8] c\"False\\00\"\n\
         declare ptr @malloc(i64)\n\
         declare i32 @memcmp(ptr, ptr, i64)\n\
         declare void @qsort(ptr, i64, i64, ptr)\n\
         declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n\
         @.oom = private constant [21 x i8] c\"sloop: out of memory\\00\"\n\
         define internal ptr @sl_copy(ptr %src, i64 %n, i64 %size) {\n\
         \x20 %raw = mul i64 %n, %size\n\
         \x20 %empty = icmp eq i64 %raw, 0\n\
         \x20 %bytes = select i1 %empty, i64 1, i64 %raw\n\
         \x20 %p = call ptr @malloc(i64 %bytes)\n\
         \x20 %bad = icmp eq ptr %p, null\n\
         \x20 br i1 %bad, label %fail, label %ok\n\
         fail:\n\
         \x20 call void @sl_fail(ptr @.oom)\n\
         \x20 unreachable\n\
         ok:\n\
         \x20 call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %src, i64 %raw, i1 false)\n\
         \x20 ret ptr %p\n\
         }\n\
         define internal i32 @sl_order(ptr %a, ptr %b) {\n\
         \x20 %x = load i64, ptr %a\n\
         \x20 %y = load i64, ptr %b\n\
         \x20 %gt = icmp sgt i64 %x, %y\n\
         \x20 %lt = icmp slt i64 %x, %y\n\
         \x20 %g = zext i1 %gt to i32\n\
         \x20 %l = zext i1 %lt to i32\n\
         \x20 %r = sub i32 %g, %l\n\
         \x20 ret i32 %r\n\
         }\n\
         ; same elements: sort copies of both and compare\n\
         define internal i1 @sl_permutation(ptr %a, i64 %m, ptr %b, i64 %n) {\n\
         \x20 %same = icmp eq i64 %m, %n\n\
         \x20 br i1 %same, label %cmp, label %no\n\
         no:\n\
         \x20 ret i1 false\n\
         cmp:\n\
         \x20 %x = call ptr @sl_copy(ptr %a, i64 %m, i64 8)\n\
         \x20 %y = call ptr @sl_copy(ptr %b, i64 %n, i64 8)\n\
         \x20 call void @qsort(ptr %x, i64 %m, i64 8, ptr @sl_order)\n\
         \x20 call void @qsort(ptr %y, i64 %n, i64 8, ptr @sl_order)\n\
         \x20 %bytes = mul i64 %m, 8\n\
         \x20 %d = call i32 @memcmp(ptr %x, ptr %y, i64 %bytes)\n\
         \x20 call void @free(ptr %x)\n\
         \x20 call void @free(ptr %y)\n\
         \x20 %r = icmp eq i32 %d, 0\n\
         \x20 ret i1 %r\n\
         }\n\
         define internal void @sl_fail(ptr %msg) noreturn cold {\n\
         \x20 call i32 (i32, ptr, ...) @dprintf(i32 2, ptr @.str, ptr %msg)\n\
         \x20 call void @exit(i32 101)\n\
         \x20 unreachable\n\
         }\n",
    );
    for s in &program.structs {
        let fields: Vec<String> = s.fields.iter().map(|(_, t)| llty_of(*t, &program.structs)).collect();
        writeln!(m, "%s.{} = type {{ {} }}", s.name, fields.join(", ")).unwrap();
    }
    for t in specs {
        let values: Vec<String> = t.values.iter().map(|v| format!("i64 {v}")).collect();
        writeln!(m, "@spec.{} = private constant [{} x i64] [{}]", t.name, t.values.len(), values.join(", ")).unwrap();
    }
    for (i, s) in strings.iter().enumerate() {
        // encode messages byte by byte so quotes and non-ASCII are safe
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
    fn llty(&self, t: Type) -> String {
        llty_of(t, self.structs)
    }
    fn type_of(&self, e: &Expr) -> Type {
        self.types[&e.id]
    }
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

    /// Aborts with a message if `ok` is false.
    fn guard(&mut self, ok: &str, line: usize, what: &str) {
        let (yes, no) = (self.label(), self.label());
        let id = self.strings.len();
        self.strings.push(format!("sloop: line {line}: {what} failed"));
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
        self.guard(&ok, line, "overflow check");
        r
    }

    fn function(&mut self, module: &mut String) {
        let f = self.f;
        let mut params = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            if let Type::List(elem) = p.ty {
                // no aliasing: the checker guarantees it in Sloop, C callers must respect it
                let ro = if p.mutable { "" } else { " readonly" };
                params.push(format!("ptr noalias{ro} %p{i}, i64 %n{i}"));
                self.env.insert(p.name.clone(), Slot::List { ptr: format!("%p{i}"), len: format!("%n{i}"), elem });
                let old = Slot::List { ptr: format!("%old.{}", p.name), len: format!("%n{i}"), elem };
                self.env.insert(format!("$old.{}", p.name), old);
            } else {
                let ty = self.llty(p.ty);
                params.push(format!("{ty} %p{i}"));
                let a = self.alloca(&ty);
                self.line(format!("store {ty} %p{i}, ptr {a}"));
                self.env.insert(p.name.clone(), Slot::Scalar(a, p.ty));
            }
        }
        if self.block(&f.body) {
            self.finish(f.id, f.line, None);
        }
        // Copy a list on entry only if some runtime check reads its old value.
        for (i, p) in f.params.iter().enumerate() {
            let Type::List(elem) = p.ty else { continue };
            let size = elem_ty(elem, self.structs);
            let rhs = if self.old_used.contains(&p.name) {
                format!("call ptr @sl_copy(ptr %p{i}, i64 %n{i}, i64 ptrtoint (ptr getelementptr ({size}, ptr null, i32 1) to i64))")
            } else {
                "getelementptr i8, ptr null, i64 0".to_string()
            };
            writeln!(self.allocas, "  %old.{} = {rhs}", p.name).unwrap();
        }
        writeln!(
            module,
            "define {} @sl_{}({}) {{\nentry:\n{}{}}}",
            self.llty(f.ret),
            f.name,
            params.join(", "),
            self.allocas,
            self.out
        )
        .unwrap();
    }

    /// Check ensures, free lists, return.
    fn finish(&mut self, site: usize, line: usize, result: Option<&Expr>) {
        let f = self.f;
        let ret = self.llty(f.ret);
        let mut value = None;
        let mut keep = None;
        if let Some(e) = result {
            if let (ExprKind::Var(n), Type::List(_)) = (&e.kind, f.ret) {
                let slot = self.env[n].clone();
                let Slot::List { ptr, len, .. } = &slot else { unreachable!() };
                let a = self.val(format!("insertvalue {ret} undef, ptr {ptr}, 0"));
                value = Some(self.val(format!("insertvalue {ret} {a}, i64 {len}, 1")));
                keep = Some(ptr.clone());
                self.env.insert("result".into(), slot);
            } else {
                let r = self.expr(e);
                let a = self.alloca(&ret);
                self.line(format!("store {ret} {r}, ptr {a}"));
                self.env.insert("result".into(), Slot::Scalar(a, f.ret));
                value = Some(r);
            }
        }
        for (k, e) in f.ensures.iter().enumerate() {
            if !self.is_proven(site, Kind::Ensures(k)) {
                let ok = self.spec(e);
                self.guard(&ok, line, &format!("ensures from line {}", e.line));
            }
        }
        self.env.remove("result");
        for p in &f.params {
            if let Type::List(_) = p.ty {
                self.line(format!("call void @free(ptr %old.{})", p.name));
            }
        }
        for p in self.heap.clone() {
            if Some(&p) != keep.as_ref() {
                self.line(format!("call void @free(ptr {p})"));
            }
        }
        match value {
            Some(r) => self.line(format!("ret {ret} {r}")),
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

    /// Address and element type of `name[idx]`.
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

    fn list(&mut self, name: &str) -> (String, String, Elem) {
        if let Some(n) = name.strip_prefix("$old.") {
            self.old_used.insert(n.to_string());
        }
        let Slot::List { ptr, len, elem } = self.env[name].clone() else { unreachable!() };
        (ptr, len, elem)
    }

    fn element(&mut self, name: &str, idx: &str, key: Key, line: usize) -> (String, String) {
        let Slot::List { ptr, len, elem } = self.env[name].clone() else { unreachable!() };
        let inb = if self.is_proven(key.0, key.1) {
            "inbounds "
        } else {
            // the unsigned comparison also covers negative indices
            let ok = self.val(format!("icmp ult i64 {idx}, {len}"));
            self.guard(&ok, line, "index check");
            ""
        };
        let ty = elem_ty(elem, self.structs);
        (self.val(format!("getelementptr {inb}{ty}, ptr {ptr}, i64 {idx}")), ty)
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
            StmtKind::Assign { name, value, .. } => {
                let ty = self.type_of(value);
                match (&value.kind, ty) {
                    (ExprKind::ListLit(items), Type::List(elem)) => {
                        let vals: Vec<String> = items.iter().map(|i| self.expr(i)).collect();
                        let len = vals.len().to_string();
                        let ptr = self.new_list(name, &len, elem, value.line);
                        let et = elem_ty(elem, self.structs);
                        for (i, v) in vals.iter().enumerate() {
                            let p = self.val(format!("getelementptr inbounds {et}, ptr {ptr}, i64 {i}"));
                            self.line(format!("store {et} {v}, ptr {p}"));
                        }
                    }
                    (ExprKind::Zeros(n), Type::List(elem)) => {
                        let len = self.expr(n);
                        if !self.is_proven(value.id, Kind::Size) {
                            let ok = self.val(format!("icmp ult i64 {len}, 1152921504606846976"));
                            self.guard(&ok, value.line, "list size");
                        }
                        self.new_list(name, &len, elem, value.line);
                    }
                    (_, Type::List(elem)) => {
                        let v = self.expr(value);
                        let ptr = self.val(format!("extractvalue {{ptr, i64}} {v}, 0"));
                        let len = self.val(format!("extractvalue {{ptr, i64}} {v}, 1"));
                        self.heap.push(ptr.clone());
                        self.env.insert(name.clone(), Slot::List { ptr, len, elem });
                    }
                    _ => {
                        let v = self.expr(value);
                        let slot = match self.env.get(name) {
                            Some(Slot::Scalar(a, _)) => a.clone(),
                            _ => {
                                let a = self.alloca(&self.llty(ty));
                                self.env.insert(name.clone(), Slot::Scalar(a.clone(), ty));
                                a
                            }
                        };
                        self.line(format!("store {} {v}, ptr {slot}", self.llty(ty)));
                    }
                }
            }
            StmtKind::Swap { name, i, j } => {
                let i = self.expr(i);
                let j = self.expr(j);
                let (p, ty) = self.element(name, &i, (s.id, Kind::Bounds), s.line);
                let (q, _) = self.element(name, &j, (s.id, Kind::Bounds2), s.line);
                let a = self.val(format!("load {ty}, ptr {p}"));
                let b = self.val(format!("load {ty}, ptr {q}"));
                self.line(format!("store {ty} {b}, ptr {p}"));
                self.line(format!("store {ty} {a}, ptr {q}"));
            }
            StmtKind::FieldAssign { name, field, value } => {
                let v = self.expr(value);
                let Slot::Scalar(slot, ty @ Type::Struct(i)) = self.env[name].clone() else { unreachable!() };
                let k = self.structs[i].fields.iter().position(|(f, _)| f == field).unwrap();
                let st = self.llty(ty);
                let ft = self.llty(self.structs[i].fields[k].1);
                let old = self.val(format!("load {st}, ptr {slot}"));
                let new = self.val(format!("insertvalue {st} {old}, {ft} {v}, {k}"));
                self.line(format!("store {st} {new}, ptr {slot}"));
            }
            StmtKind::IndexAssign { name, field, index, value } => {
                let i = self.expr(index);
                let v = self.expr(value);
                let (mut p, mut ty) = self.element(name, &i, (s.id, Kind::Bounds), s.line);
                if let Some(field) = field {
                    let Slot::List { elem: Elem::Struct(n), .. } = self.env[name] else { unreachable!() };
                    let k = self.structs[n].fields.iter().position(|(f, _)| f == field).unwrap();
                    p = self.val(format!("getelementptr inbounds {ty}, ptr {p}, i64 0, i32 {k}"));
                    ty = self.llty(self.structs[n].fields[k].1);
                }
                self.line(format!("store {ty} {v}, ptr {p}"));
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
                self.finish(s.id, s.line, value.as_ref());
                return false;
            }
            StmtKind::Assert(e) => {
                if self.calls_code(e) {
                    // The calls may have effects, so they always run.
                    let c = self.expr(e);
                    if !self.is_proven(s.id, Kind::Assert) {
                        self.guard(&c, s.line, "assert");
                    }
                } else if !self.is_proven(s.id, Kind::Assert) {
                    let c = self.spec(e);
                    self.guard(&c, s.line, "assert");
                }
            }
            StmtKind::Print(e) => {
                let v = self.expr(e);
                if self.type_of(e) == Type::F64 {
                    self.val(format!("call i32 (ptr, ...) @printf(ptr @.float, double {v})"));
                } else if self.type_of(e) == Type::Bool {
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

    fn new_list(&mut self, name: &str, len: &str, elem: Elem, line: usize) -> String {
        // calloc(0) may return NULL, so allocate at least one element
        let empty = self.val(format!("icmp eq i64 {len}, 0"));
        let n = self.val(format!("select i1 {empty}, i64 1, i64 {len}"));
        let ty = elem_ty(elem, self.structs);
        let size = format!("ptrtoint (ptr getelementptr ({ty}, ptr null, i32 1) to i64)");
        let ptr = self.val(format!("call ptr @calloc(i64 {n}, i64 {size})"));
        let ok = self.val(format!("icmp ne ptr {ptr}, null"));
        self.guard(&ok, line, "memory allocation");
        self.heap.push(ptr.clone());
        self.env.insert(name.to_string(), Slot::List { ptr: ptr.clone(), len: len.to_string(), elem });
        ptr
    }

    fn load(&mut self, name: &str) -> String {
        let Slot::Scalar(a, t) = self.env[name].clone() else { unreachable!() };
        self.val(format!("load {}, ptr {a}", self.llty(t)))
    }

    fn expr(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => v.to_string(),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => self.load(n),
            ExprKind::Float(v) => float(*v),
            ExprKind::ToFloat(a) => {
                let a = self.expr(a);
                self.val(format!("sitofp i64 {a} to double"))
            }
            ExprKind::Field(base, field) => {
                let v = self.expr(base);
                self.field(base, &v, field)
            }
            ExprKind::Neg(a) => {
                let a = self.expr(a);
                if self.type_of(e) == Type::F64 {
                    self.val(format!("fneg double {a}"))
                } else if self.is_proven(e.id, Kind::Overflow) {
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
                let t = self.type_of(a);
                let ty = self.llty(t);
                let a = self.expr(a);
                let b = self.expr(b);
                use BinOp::*;
                if t == Type::F64 {
                    return self.float_op(*op, &a, &b);
                }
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
                        // The zero check comes first: the sign fact only holds once it passed.
                        if !self.is_proven(e.id, Kind::DivZero) {
                            let ok = self.val(format!("icmp ne i64 {b}, 0"));
                            self.guard(&ok, e.line, "division by zero check");
                        }
                        if self.is_proven(e.id, Kind::NonNegative) {
                            let i = if *op == Div { "udiv" } else { "urem" };
                            return self.val(format!("{i} i64 {a}, {b}"));
                        }
                        if *op == Div {
                            if !self.is_proven(e.id, Kind::Overflow) {
                                let x = self.val(format!("icmp eq i64 {a}, -9223372036854775808"));
                                let y = self.val(format!("icmp eq i64 {b}, -1"));
                                let both = self.val(format!("and i1 {x}, {y}"));
                                let ok = self.val(format!("xor i1 {both}, true"));
                                self.guard(&ok, e.line, "overflow check");
                            }
                            self.floor_div("i64", &a, &b)
                        } else {
                            // MIN % -1 is undefined in LLVM; the result is always 0
                            let m1 = self.val(format!("icmp eq i64 {b}, -1"));
                            let safe = self.val(format!("select i1 {m1}, i64 1, i64 {b}"));
                            self.floor_mod("i64", &a, &safe)
                        }
                    }
                    _ => self.compare(*op, &ty, &a, &b),
                }
            }
            ExprKind::Index(n, i) => {
                let i = self.expr(i);
                let (p, ty) = self.element(n, &i, (e.id, Kind::Bounds), e.line);
                self.val(format!("load {ty}, ptr {p}"))
            }
            ExprKind::Len(n) => match &self.env[n] {
                Slot::List { len, .. } => len.clone(),
                _ => unreachable!(),
            },
            ExprKind::Call(name, args) => self.call(e, name, args),
            _ => unreachable!("ruled out by the type checker"),
        }
    }

    fn field(&mut self, base: &Expr, value: &str, field: &str) -> String {
        let ty @ Type::Struct(i) = self.type_of(base) else { unreachable!() };
        let k = self.structs[i].fields.iter().position(|(f, _)| f == field).unwrap();
        self.val(format!("extractvalue {} {value}, {k}", self.llty(ty)))
    }

    fn float_op(&mut self, op: BinOp, a: &str, b: &str) -> String {
        let i = match op {
            BinOp::Add => "fadd",
            BinOp::Sub => "fsub",
            BinOp::Mul => "fmul",
            BinOp::FDiv => "fdiv",
            BinOp::Eq => "fcmp oeq",
            BinOp::Ne => "fcmp une",
            BinOp::Lt => "fcmp olt",
            BinOp::Le => "fcmp ole",
            BinOp::Gt => "fcmp ogt",
            BinOp::Ge => "fcmp oge",
            _ => unreachable!(),
        };
        self.val(format!("{i} double {a}, {b}"))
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

    /// True if C division and floor division differ.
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
        let Some(&callee) = self.fns.get(name) else {
            // struct constructor
            let ty = self.llty(self.type_of(e));
            let mut v = String::from("undef");
            for (k, a) in args.iter().enumerate() {
                let x = self.expr(a);
                let xt = self.llty(self.type_of(a));
                v = self.val(format!("insertvalue {ty} {v}, {xt} {x}, {k}"));
            }
            return v;
        };
        let mut passed = Vec::new();
        let mut inner = HashMap::new();
        for (a, p) in args.iter().zip(&callee.params) {
            if let Type::List(_) = p.ty {
                let ExprKind::Var(n) = &a.kind else { unreachable!() };
                let slot = self.env[n].clone();
                let Slot::List { ptr, len, .. } = &slot else { unreachable!() };
                passed.push(format!("ptr {ptr}, i64 {len}"));
                inner.insert(p.name.clone(), slot);
            } else {
                let v = self.expr(a);
                let ty = self.llty(p.ty);
                passed.push(format!("{ty} {v}"));
                let slot = self.alloca(&ty);
                self.line(format!("store {ty} {v}, ptr {slot}"));
                inner.insert(p.name.clone(), Slot::Scalar(slot, p.ty));
            }
        }
        // check unproven requires at the call site
        let caller = std::mem::replace(&mut self.env, inner);
        for (k, r) in callee.requires.iter().enumerate() {
            if !self.is_proven(e.id, Kind::Requires(k)) {
                let ok = self.spec(r);
                self.guard(&ok, e.line, &format!("requires of {name}"));
            }
        }
        self.env = caller;
        let call = format!("call {} @sl_{name}({})", self.llty(callee.ret), passed.join(", "));
        if callee.ret == Type::Unit {
            self.line(call);
            String::new()
        } else {
            self.val(call)
        }
    }

    /// Evaluate a contract at runtime, using i128 with overflow checks because
    /// contracts mean mathematical integers.
    fn spec(&mut self, e: &Expr) -> String {
        if self.type_of(e) == Type::I64 {
            return self.spec_int(e);
        }
        match &e.kind {
            ExprKind::Float(v) => float(*v),
            ExprKind::ToFloat(a) => {
                let a = self.spec_int(a);
                self.val(format!("sitofp i128 {a} to double"))
            }
            ExprKind::Field(base, field) => {
                let v = self.expr(base);
                self.field(base, &v, field)
            }
            ExprKind::Neg(a) => {
                let a = self.spec(a);
                self.val(format!("fneg double {a}"))
            }
            ExprKind::Index(n, i) => self.spec_index(n, i, e.line),
            ExprKind::Permutation(a, b) => {
                let (p, m, _) = self.list(a);
                let (q, n, _) = self.list(b);
                self.val(format!("call i1 @sl_permutation(ptr {p}, i64 {m}, ptr {q}, i64 {n})"))
            }
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => self.load(n),
            ExprKind::Not(a) => {
                let a = self.spec(a);
                self.val(format!("xor i1 {a}, true"))
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => self.short_circuit(*op, a, b, true),
            ExprKind::Binary(op, a, b) => {
                let t = self.type_of(a);
                let a = self.spec(a);
                let b = self.spec(b);
                match t {
                    Type::F64 => self.float_op(*op, &a, &b),
                    Type::Bool => self.compare(*op, "i1", &a, &b),
                    _ => self.compare(*op, "i128", &a, &b),
                }
            }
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

    fn spec_index(&mut self, name: &str, index: &Expr, line: usize) -> String {
        let i = self.spec_int(index);
        let (ptr, len, elem) = self.list(name);
        let len = self.val(format!("sext i64 {len} to i128"));
        let ok = self.val(format!("icmp ult i128 {i}, {len}"));
        self.guard(&ok, line, "index check in contract");
        let t = self.val(format!("trunc i128 {i} to i64"));
        let ty = elem_ty(elem, self.structs);
        let p = self.val(format!("getelementptr {ty}, ptr {ptr}, i64 {t}"));
        self.val(format!("load {ty}, ptr {p}"))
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
                let v = self.spec_index(n, i, e.line);
                self.val(format!("sext i64 {v} to i128"))
            }
            ExprKind::Field(base, field) => {
                let v = self.spec(base);
                let v = self.field(base, &v, field);
                self.val(format!("sext i64 {v} to i128"))
            }
            ExprKind::Call(name, args) => {
                let specs = self.specs;
                let t = specs.iter().find(|t| &t.name == name).unwrap();
                let a = self.spec_int(&args[0]);
                let n = t.values.len();
                let k = self.checked("i128", "sub", &a, &t.lo.to_string(), e.line);
                let ok = self.val(format!("icmp ult i128 {k}, {n}"));
                self.guard(&ok, e.line, &format!("range check of {name}"));
                let k = self.val(format!("trunc i128 {k} to i64"));
                let p = self.val(format!("getelementptr [{n} x i64], ptr @spec.{name}, i64 0, i64 {k}"));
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
                        self.guard(&nz, e.line, "division by zero check");
                        let m1 = self.val(format!("icmp eq i128 {b}, -1"));
                        let min = self.val(format!("icmp eq i128 {a}, -170141183460469231731687303715884105728"));
                        let both = self.val(format!("and i1 {m1}, {min}"));
                        let ok = self.val(format!("xor i1 {both}, true"));
                        self.guard(&ok, e.line, "overflow check");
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
