//! Symbolische Ausführung: jede Pflicht (Index, Überlauf, Vertrag, ...) wird als
//! SMT-Anfrage an Z3 gestellt. Bewiesene Pflichten brauchen keine Laufzeitprüfung.
//!
//! Regel für die Korrektheit: Nach jeder Pflicht darf die Aussage angenommen
//! werden, weil sie entweder bewiesen ist oder zur Laufzeit geprüft wird.

use crate::ast::*;
use crate::Error;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Overflow,
    DivZero,
    Bounds,
    Size,
    Assert,
    Requires(usize),
    Ensures(usize),
    InvEntry(usize),
    InvKeep(usize),
}

pub type Key = (usize, Kind);

#[derive(Default)]
pub struct Report {
    pub proven: HashSet<Key>,
    /// Nicht bewiesen: (Zeile, Beschreibung). Dort bleibt eine Laufzeitprüfung.
    pub unproven: Vec<(usize, String)>,
}

#[derive(Clone)]
enum Val {
    Scalar(String),
    List { data: String, len: String },
}

impl Val {
    fn scalar(&self) -> &str {
        match self {
            Val::Scalar(s) => s,
            Val::List { .. } => unreachable!("vom Typprüfer ausgeschlossen"),
        }
    }
}

type Env = BTreeMap<String, Val>;
type R<T> = Result<T, Error>;

const MIN: &str = "(- 9223372036854775808)";
const MAX: &str = "9223372036854775807";

fn num(v: i64) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

fn in_i64(t: &str) -> String {
    format!("(and (<= {MIN} {t}) (<= {t} {MAX}))")
}

struct Verifier<'a> {
    fns: &'a HashMap<&'a str, &'a Function>,
    f: &'a Function,
    decls: Vec<String>,
    assume: Vec<String>,
    env: Env,
    fresh: usize,
    report: Report,
    failed: HashSet<Key>,
}

pub fn verify(fns: &[Function]) -> R<Report> {
    let map: HashMap<&str, &Function> = fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut total = Report::default();
    for f in fns {
        let mut v = Verifier {
            fns: &map,
            f,
            decls: Vec::new(),
            assume: Vec::new(),
            env: Env::new(),
            fresh: 0,
            report: Report::default(),
            failed: HashSet::new(),
        };
        v.function()?;
        let failed = v.failed;
        total.proven.extend(v.report.proven.into_iter().filter(|k| !failed.contains(k)));
        total.unproven.extend(v.report.unproven);
    }
    Ok(total)
}

fn z3(query: &str) -> R<bool> {
    let mut child = Command::new(std::env::var("SLOOP_Z3").unwrap_or_else(|_| "z3".into()))
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| Error::new(0, format!("Z3 konnte nicht gestartet werden ({e}). Installiere z3 oder nutze --no-verify.")))?;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(query.as_bytes())
        .map_err(|e| Error::new(0, format!("Z3: {e}")))?;
    let out = child.wait_with_output().map_err(|e| Error::new(0, format!("Z3: {e}")))?;
    let text = String::from_utf8_lossy(&out.stdout);
    if text.contains("(error") {
        return Err(Error::new(0, format!("interner Fehler in der SMT-Anfrage: {text}")));
    }
    // Nur ein klares "unsat" zählt als Beweis. "unknown" und Timeout nicht.
    Ok(text.lines().next() == Some("unsat"))
}

impl<'a> Verifier<'a> {
    fn constant(&mut self, hint: &str, sort: &str) -> String {
        self.fresh += 1;
        let n = format!("{hint}!{}", self.fresh);
        self.decls.push(format!("(declare-const {n} {sort})"));
        n
    }

    fn define(&mut self, hint: &str, sort: &str, term: &str) -> String {
        let n = self.constant(hint, sort);
        self.assume.push(format!("(= {n} {term})"));
        n
    }

    fn fresh_scalar(&mut self, hint: &str, ty: Type) -> String {
        if ty == Type::Bool {
            self.constant(hint, "Bool")
        } else {
            let n = self.constant(hint, "Int");
            self.assume.push(in_i64(&n));
            n
        }
    }

    fn fresh_list(&mut self, hint: &str) -> Val {
        let data = self.constant(hint, "(Array Int Int)");
        let len = self.constant(&format!("{hint}_len"), "Int");
        self.assume.push(format!("(<= 0 {len} 1152921504606846975)"));
        Val::List { data, len }
    }

    fn prove(&mut self, goal: &str) -> R<bool> {
        let mut q = self.decls.join("\n");
        for a in &self.assume {
            q.push_str("\n(assert ");
            q.push_str(a);
            q.push(')');
        }
        q.push_str(&format!("\n(assert (not {goal}))\n(check-sat)\n"));
        z3(&q)
    }

    /// Pflicht mit Laufzeitprüfung als Rückfall.
    fn oblige(&mut self, key: Key, line: usize, goal: String, what: &str) -> R<()> {
        if self.prove(&goal)? {
            self.report.proven.insert(key);
        } else {
            self.failed.insert(key);
            self.report.unproven.push((line, what.to_string()));
        }
        self.assume.push(goal);
        Ok(())
    }

    /// Pflicht ohne Rückfall: Verträge müssen selbst wohldefiniert sein.
    fn must(&mut self, line: usize, goal: String, what: &str) -> R<()> {
        if !self.prove(&goal)? {
            return Err(Error::new(line, format!("Vertrag ist nicht wohldefiniert: {what}")));
        }
        self.assume.push(goal);
        Ok(())
    }

    /// Führt `f` unter der Bedingung `cond` aus; dabei gelernte Fakten gelten nur dort.
    fn under<T>(&mut self, cond: &str, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let base = self.assume.len();
        self.assume.push(cond.to_string());
        let r = f(self)?;
        let learned: Vec<String> = self.assume.drain(base..).skip(1).collect();
        if !learned.is_empty() {
            self.assume.push(format!("(=> {cond} (and true {}))", learned.join(" ")));
        }
        Ok(r)
    }

    fn function(&mut self) -> R<()> {
        let f = self.f;
        for p in &f.params {
            let v = if p.ty == Type::List {
                self.fresh_list(&p.name)
            } else {
                Val::Scalar(self.fresh_scalar(&p.name, p.ty))
            };
            self.env.insert(p.name.clone(), v);
        }
        for r in &f.requires {
            let t = self.expr(r, true)?;
            self.assume.push(t);
        }
        if self.block(&f.body)? && f.ret == Type::Unit {
            self.ensures(f.id, f.line, None)?;
        }
        Ok(())
    }

    fn ensures(&mut self, site: usize, line: usize, result: Option<String>) -> R<()> {
        let f = self.f;
        if let Some(r) = result {
            self.env.insert("result".into(), Val::Scalar(r));
        }
        for (k, e) in f.ensures.iter().enumerate() {
            let goal = self.expr(e, true)?;
            self.oblige((site, Kind::Ensures(k)), line, goal, &format!("ensures aus Zeile {}", e.line))?;
        }
        self.env.remove("result");
        Ok(())
    }

    /// Liefert true, wenn die Ausführung hinter dem Block weiterlaufen kann.
    fn block(&mut self, stmts: &[Stmt]) -> R<bool> {
        let outer: Vec<String> = self.env.keys().cloned().collect();
        for s in stmts {
            if !self.stmt(s)? {
                self.env.retain(|k, _| outer.contains(k));
                return Ok(false);
            }
        }
        self.env.retain(|k, _| outer.contains(k));
        Ok(true)
    }

    fn set_scalar(&mut self, name: &str, ty_bool: bool, term: &str) {
        let sort = if ty_bool { "Bool" } else { "Int" };
        let n = self.define(name, sort, term);
        self.env.insert(name.to_string(), Val::Scalar(n));
    }

    fn stmt(&mut self, s: &Stmt) -> R<bool> {
        match &s.kind {
            StmtKind::Assign { name, value, .. } => match &value.kind {
                ExprKind::ListLit(items) => {
                    let mut data = self.constant(name, "(Array Int Int)");
                    for (i, it) in items.iter().enumerate() {
                        let v = self.expr(it, false)?;
                        data = self.define(name, "(Array Int Int)", &format!("(store {data} {i} {v})"));
                    }
                    let len = items.len().to_string();
                    self.env.insert(name.clone(), Val::List { data, len });
                }
                ExprKind::Zeros(n) => {
                    let n = self.expr(n, false)?;
                    let goal = format!("(<= 0 {n} 1152921504606846975)");
                    self.oblige((value.id, Kind::Size), value.line, goal, "Listengröße ist gültig")?;
                    let data = self.define(name, "(Array Int Int)", "((as const (Array Int Int)) 0)");
                    let len = self.define(name, "Int", &n);
                    self.env.insert(name.clone(), Val::List { data, len });
                }
                _ => {
                    let t = self.expr(value, false)?;
                    let is_bool = is_bool(value, &self.env, self.fns, &self.decls, &t);
                    self.set_scalar(name, is_bool, &t);
                }
            },
            StmtKind::IndexAssign { name, index, value } => {
                let i = self.expr(index, false)?;
                let v = self.expr(value, false)?;
                let Val::List { data, len } = self.env[name].clone() else { unreachable!() };
                let goal = format!("(and (<= 0 {i}) (< {i} {len}))");
                self.oblige((s.id, Kind::Bounds), s.line, goal, &format!("Index in '{name}' ist gültig"))?;
                let data = self.define(name, "(Array Int Int)", &format!("(store {data} {i} {v})"));
                self.env.insert(name.clone(), Val::List { data, len });
            }
            StmtKind::If { cond, then, els } => {
                let c = self.expr(cond, false)?;
                let base = self.assume.len();
                let before = self.env.clone();

                self.assume.push(c.clone());
                let then_falls = self.block(then)?;
                let then_facts: Vec<String> = self.assume.drain(base..).collect();
                let then_env = std::mem::replace(&mut self.env, before);

                self.assume.push(format!("(not {c})"));
                let else_falls = self.block(els)?;
                let else_facts: Vec<String> = self.assume.drain(base..).collect();

                match (then_falls, else_falls) {
                    (true, true) => {
                        self.assume.push(format!(
                            "(or (and true {}) (and true {}))",
                            then_facts.join(" "),
                            else_facts.join(" ")
                        ));
                        self.merge(&c, then_env);
                    }
                    (true, false) => {
                        self.assume.extend(then_facts);
                        self.env = then_env;
                    }
                    (false, true) => self.assume.extend(else_facts),
                    (false, false) => return Ok(false),
                }
            }
            StmtKind::While { cond, invariants, body } => {
                self.check_invariants(s, invariants, true)?;
                self.havoc(body);
                self.assume_invariants(invariants)?;
                let c = self.expr(cond, false)?;
                let head = self.env.clone();
                let base = self.assume.len();
                self.assume.push(c.clone());
                if self.block(body)? {
                    self.check_invariants(s, invariants, false)?;
                }
                self.assume.truncate(base);
                self.env = head;
                self.assume.push(format!("(not {c})"));
            }
            StmtKind::For { var, lo, hi, invariants, body } => {
                let lo = self.expr(lo, false)?;
                let hi = self.expr(hi, false)?;
                self.env.insert(var.clone(), Val::Scalar(lo.clone()));
                self.check_invariants(s, invariants, true)?;
                self.havoc(body);
                let head = self.env.clone();
                let base = self.assume.len();

                let i = self.fresh_scalar(var, Type::I64);
                self.assume.push(format!("(and (<= {lo} {i}) (< {i} {hi}))"));
                self.env.insert(var.clone(), Val::Scalar(i.clone()));
                self.assume_invariants(invariants)?;
                if self.block(body)? {
                    let next = self.define(var, "Int", &format!("(+ {i} 1)"));
                    self.env.insert(var.clone(), Val::Scalar(next));
                    self.check_invariants(s, invariants, false)?;
                }
                self.assume.truncate(base);
                self.env = head;

                let end = self.define(var, "Int", &format!("(ite (<= {lo} {hi}) {hi} {lo})"));
                self.env.insert(var.clone(), Val::Scalar(end));
                self.assume_invariants(invariants)?;
                self.env.remove(var);
            }
            StmtKind::Return(value) => {
                let r = match value {
                    Some(v) => Some(self.expr(v, false)?),
                    None => None,
                };
                self.ensures(s.id, s.line, r)?;
                return Ok(false);
            }
            StmtKind::Assert(e) => {
                let t = self.expr(e, false)?;
                self.oblige((s.id, Kind::Assert), s.line, t, "assert")?;
            }
            StmtKind::Print(e) => {
                self.expr(e, false)?;
            }
            StmtKind::Call(c) => {
                self.expr(c, false)?;
            }
        }
        Ok(true)
    }

    fn merge(&mut self, cond: &str, then_env: Env) {
        let else_env = self.env.clone();
        for (name, a) in then_env {
            let Some(b) = else_env.get(&name) else { continue };
            match (&a, b) {
                (Val::Scalar(a), Val::Scalar(b)) if a != b => {
                    // Sorte aus der Deklaration der ersten Version ablesen.
                    let sort = if self.decls.contains(&format!("(declare-const {a} Bool)")) { "Bool" } else { "Int" };
                    let n = self.define(&name, sort, &format!("(ite {cond} {a} {b})"));
                    self.env.insert(name, Val::Scalar(n));
                }
                (Val::List { data: a, len }, Val::List { data: b, .. }) if a != b => {
                    let data = self.define(&name, "(Array Int Int)", &format!("(ite {cond} {a} {b})"));
                    self.env.insert(name, Val::List { data, len: len.clone() });
                }
                _ => {}
            }
        }
    }

    /// Alles, was der Schleifenrumpf ändern kann, wird unbekannt.
    fn havoc(&mut self, body: &[Stmt]) {
        let mut names = HashSet::new();
        changed(body, self.fns, &mut names);
        for n in names {
            match self.env.get(&n).cloned() {
                Some(Val::Scalar(old)) => {
                    let is_bool = self.decls.contains(&format!("(declare-const {old} Bool)")) || old == "true" || old == "false";
                    let v = self.fresh_scalar(&n, if is_bool { Type::Bool } else { Type::I64 });
                    self.env.insert(n, Val::Scalar(v));
                }
                Some(Val::List { len, .. }) => {
                    let data = self.constant(&n, "(Array Int Int)");
                    self.env.insert(n, Val::List { data, len });
                }
                None => {} // erst im Rumpf angelegt
            }
        }
    }

    fn check_invariants(&mut self, s: &Stmt, invariants: &[Expr], entry: bool) -> R<()> {
        for (k, inv) in invariants.iter().enumerate() {
            let goal = self.expr(inv, true)?;
            let (kind, what) = if entry {
                (Kind::InvEntry(k), "invariant gilt vor der Schleife")
            } else {
                (Kind::InvKeep(k), "invariant bleibt erhalten")
            };
            self.oblige((s.id, kind), inv.line, goal, what)?;
        }
        Ok(())
    }

    fn assume_invariants(&mut self, invariants: &[Expr]) -> R<()> {
        for inv in invariants {
            let t = self.expr(inv, true)?;
            self.assume.push(t);
        }
        Ok(())
    }

    fn overflow(&mut self, e: &Expr, term: String) -> R<String> {
        let n = self.define("t", "Int", &term);
        self.oblige((e.id, Kind::Overflow), e.line, in_i64(&n), "kein Überlauf")?;
        Ok(n)
    }

    /// Übersetzt einen Ausdruck in einen SMT-Term. In Verträgen (`spec`) wird
    /// mit unbegrenzten ganzen Zahlen gerechnet.
    fn expr(&mut self, e: &Expr, spec: bool) -> R<String> {
        Ok(match &e.kind {
            ExprKind::Int(v) => num(*v),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Var(n) => self.env[n].scalar().to_string(),
            ExprKind::Neg(a) => {
                let a = self.expr(a, spec)?;
                let t = format!("(- {a})");
                if spec { t } else { self.overflow(e, t)? }
            }
            ExprKind::Not(a) => format!("(not {})", self.expr(a, spec)?),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                let a = self.expr(a, spec)?;
                let (guard, name) = if *op == BinOp::And {
                    (a.clone(), "and")
                } else {
                    (format!("(not {a})"), "or")
                };
                let b = self.under(&guard, |v| v.expr(b, spec))?;
                format!("({name} {a} {b})")
            }
            ExprKind::Binary(op, a, b) => {
                let a = self.expr(a, spec)?;
                let b = self.expr(b, spec)?;
                use BinOp::*;
                match op {
                    Add | Sub | Mul => {
                        let s = match op {
                            Add => "+",
                            Sub => "-",
                            _ => "*",
                        };
                        let t = format!("({s} {a} {b})");
                        if spec { t } else { self.overflow(e, t)? }
                    }
                    Div | Mod => {
                        let goal = format!("(not (= {b} 0))");
                        if spec {
                            self.must(e.line, goal, "Division durch null möglich")?;
                        } else {
                            self.oblige((e.id, Kind::DivZero), e.line, goal, "Teiler ist nicht null")?;
                        }
                        // Abrunden wie in Python; SMT-LIB rundet für positive Teiler so.
                        let q = format!("(ite (> {b} 0) (div {a} {b}) (div (- {a}) (- {b})))");
                        let t = if *op == Div { q } else { format!("(- {a} (* {b} {q}))") };
                        if spec {
                            t
                        } else if *op == Div {
                            self.overflow(e, t)?
                        } else {
                            self.define("m", "Int", &t)
                        }
                    }
                    Eq => format!("(= {a} {b})"),
                    Ne => format!("(not (= {a} {b}))"),
                    Lt => format!("(< {a} {b})"),
                    Le => format!("(<= {a} {b})"),
                    Gt => format!("(> {a} {b})"),
                    Ge => format!("(>= {a} {b})"),
                    And | Or => unreachable!(),
                }
            }
            ExprKind::Index(n, i) => {
                let i = self.expr(i, spec)?;
                let Val::List { data, len } = self.env[n].clone() else { unreachable!() };
                let goal = format!("(and (<= 0 {i}) (< {i} {len}))");
                if spec {
                    self.must(e.line, goal, &format!("Index in '{n}' kann ungültig sein"))?;
                    format!("(select {data} {i})")
                } else {
                    self.oblige((e.id, Kind::Bounds), e.line, goal, &format!("Index in '{n}' ist gültig"))?;
                    let v = self.define("x", "Int", &format!("(select {data} {i})"));
                    self.assume.push(in_i64(&v));
                    v
                }
            }
            ExprKind::Len(n) => match &self.env[n] {
                Val::List { len, .. } => len.clone(),
                Val::Scalar(_) => unreachable!(),
            },
            ExprKind::Call(name, args) => self.call(e, name, args)?,
            ExprKind::All { body, var, lo, hi } => {
                let lo = self.expr(lo, true)?;
                let hi = self.expr(hi, true)?;
                self.fresh += 1;
                let q = format!("{var}!q{}", self.fresh);
                let range = format!("(and (<= {lo} {q}) (< {q} {hi}))");
                // Wohldefiniertheit für ein beliebiges q prüfen.
                let (n_decls, n_assume) = (self.decls.len(), self.assume.len());
                self.decls.push(format!("(declare-const {q} Int)"));
                self.assume.push(range.clone());
                self.env.insert(var.clone(), Val::Scalar(q.clone()));
                let body = self.expr(body, true);
                self.env.remove(var);
                self.decls.truncate(n_decls);
                self.assume.truncate(n_assume);
                format!("(forall (({q} Int)) (=> {range} {}))", body?)
            }
            ExprKind::ListLit(_) | ExprKind::Zeros(_) => unreachable!(),
        })
    }

    fn call(&mut self, e: &Expr, name: &str, args: &[Expr]) -> R<String> {
        let callee: &Function = self.fns[name];
        let mut inner = Env::new();
        for (a, p) in args.iter().zip(&callee.params) {
            let v = match &a.kind {
                ExprKind::Var(n) if p.ty == Type::List => self.env[n].clone(),
                _ => Val::Scalar(self.expr(a, false)?),
            };
            inner.insert(p.name.clone(), v);
        }
        let caller = std::mem::replace(&mut self.env, inner);
        for (k, r) in callee.requires.iter().enumerate() {
            // Wohldefiniertheit wird bei der aufgerufenen Funktion selbst geprüft.
            let goal = self.spec_term(r)?;
            self.oblige((e.id, Kind::Requires(k)), e.line, goal, &format!("requires von '{name}' (Zeile {})", r.line))?;
        }
        let mut inner = std::mem::replace(&mut self.env, caller);
        for (a, p) in args.iter().zip(&callee.params) {
            if p.mutable {
                let ExprKind::Var(n) = &a.kind else { unreachable!() };
                let Val::List { len, .. } = self.env[n].clone() else { unreachable!() };
                let data = self.constant(n, "(Array Int Int)");
                let v = Val::List { data, len };
                self.env.insert(n.clone(), v.clone());
                inner.insert(p.name.clone(), v);
            }
        }
        let result = if callee.ret == Type::Unit {
            String::new()
        } else {
            self.fresh_scalar("r", callee.ret)
        };
        inner.insert("result".into(), Val::Scalar(result.clone()));
        let caller = std::mem::replace(&mut self.env, inner);
        for post in &callee.ensures {
            let t = self.spec_term(post)?;
            self.assume.push(t);
        }
        self.env = caller;
        Ok(result)
    }

    /// Term eines fremden Vertrags, ohne dessen Wohldefiniertheit erneut zu prüfen.
    fn spec_term(&mut self, e: &Expr) -> R<String> {
        Ok(match &e.kind {
            ExprKind::Index(n, i) => {
                let i = self.spec_term(i)?;
                let Val::List { data, .. } = &self.env[n] else { unreachable!() };
                format!("(select {data} {i})")
            }
            ExprKind::Neg(a) => format!("(- {})", self.spec_term(a)?),
            ExprKind::Not(a) => format!("(not {})", self.spec_term(a)?),
            ExprKind::Binary(op, a, b) => {
                let a = self.spec_term(a)?;
                let b = self.spec_term(b)?;
                use BinOp::*;
                let q = format!("(ite (> {b} 0) (div {a} {b}) (div (- {a}) (- {b})))");
                match op {
                    Add => format!("(+ {a} {b})"),
                    Sub => format!("(- {a} {b})"),
                    Mul => format!("(* {a} {b})"),
                    Div => q,
                    Mod => format!("(- {a} (* {b} {q}))"),
                    Eq => format!("(= {a} {b})"),
                    Ne => format!("(not (= {a} {b}))"),
                    Lt => format!("(< {a} {b})"),
                    Le => format!("(<= {a} {b})"),
                    Gt => format!("(> {a} {b})"),
                    Ge => format!("(>= {a} {b})"),
                    And => format!("(and {a} {b})"),
                    Or => format!("(or {a} {b})"),
                }
            }
            ExprKind::All { body, var, lo, hi } => {
                let lo = self.spec_term(lo)?;
                let hi = self.spec_term(hi)?;
                self.fresh += 1;
                let q = format!("{var}!q{}", self.fresh);
                self.env.insert(var.clone(), Val::Scalar(q.clone()));
                let body = self.spec_term(body);
                self.env.remove(var);
                format!("(forall (({q} Int)) (=> (and (<= {lo} {q}) (< {q} {hi})) {}))", body?)
            }
            _ => self.expr(e, true)?,
        })
    }
}

fn is_bool(e: &Expr, _env: &Env, fns: &HashMap<&str, &Function>, decls: &[String], term: &str) -> bool {
    match &e.kind {
        ExprKind::Bool(_) | ExprKind::Not(_) => true,
        ExprKind::Binary(op, ..) => !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod),
        ExprKind::Call(n, _) => fns[n.as_str()].ret == Type::Bool,
        ExprKind::Var(_) => decls.contains(&format!("(declare-const {term} Bool)")) || term == "true" || term == "false",
        _ => false,
    }
}

/// Namen, deren Wert sich in diesen Anweisungen ändern kann.
fn changed(stmts: &[Stmt], fns: &HashMap<&str, &Function>, out: &mut HashSet<String>) {
    fn calls(e: &Expr, fns: &HashMap<&str, &Function>, out: &mut HashSet<String>) {
        if let ExprKind::Call(n, args) = &e.kind {
            for (a, p) in args.iter().zip(&fns[n.as_str()].params) {
                if let (true, ExprKind::Var(v)) = (p.mutable, &a.kind) {
                    out.insert(v.clone());
                }
            }
        }
    }
    for s in stmts {
        match &s.kind {
            StmtKind::Assign { name, value, .. } => {
                out.insert(name.clone());
                calls(value, fns, out);
            }
            StmtKind::IndexAssign { name, .. } => {
                out.insert(name.clone());
            }
            StmtKind::Call(c) => calls(c, fns, out),
            StmtKind::If { then, els, .. } => {
                changed(then, fns, out);
                changed(els, fns, out);
            }
            StmtKind::While { body, .. } | StmtKind::For { body, .. } => changed(body, fns, out),
            _ => {}
        }
    }
}
