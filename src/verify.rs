//! Symbolic execution: every obligation (index, overflow, contract, ...) is sent
//! to Z3 as an SMT query. Proven obligations need no runtime check.
//!
//! Soundness rule: after each obligation the statement may be assumed, because it
//! is either proven or checked at runtime.

use crate::ast::*;
use crate::check::Types;
use crate::solver::Solver;
use crate::spec::SpecTable;
use crate::Error;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Overflow,
    DivZero,
    Bounds,
    /// The second index of a swap.
    Bounds2,
    Size,
    Assert,
    Requires(usize),
    Ensures(usize),
    InvEntry(usize),
    InvKeep(usize),
    /// Not an obligation: dividend >= 0 and divisor > 0, so unsigned division works.
    NonNegative,
}

pub type Key = (usize, Kind);

#[derive(Default)]
pub struct Report {
    pub proven: HashSet<Key>,
    /// Facts that only help the optimizer.
    pub hints: HashSet<Key>,
    /// Not proven: (line, description). A runtime check stays there.
    pub unproven: Vec<(usize, String)>,
}

#[derive(Clone)]
enum Val {
    Scalar(String, Type),
    /// `bag` stands for the multiset of elements. Swaps keep it, writes replace it.
    List { data: String, len: String, elem: Elem, bag: String },
}

impl Val {
    fn scalar(&self) -> &str {
        match self {
            Val::Scalar(s, _) => s,
            Val::List { .. } => unreachable!("ruled out by the type checker"),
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

const FLOAT: &str = "(_ FloatingPoint 11 53)";

/// Exact bit pattern, so that no rounding happens between source and solver.
fn float(v: f64) -> String {
    let b = v.to_bits();
    format!("(fp #b{:01b} #b{:011b} #b{:052b})", b >> 63, (b >> 52) & 0x7ff, b & ((1 << 52) - 1))
}

struct Verifier<'a> {
    structs: &'a [StructDef],
    types: &'a Types,
    specs: &'a [SpecTable],
    solver: &'a mut Solver,
    prelude: &'a str,
    /// Off while assuming a callee's contract, which was checked in the callee.
    check_wd: bool,
    in_assert: bool,
    /// The current assert reads something that may not exist.
    assert_undefined: bool,
    fns: &'a HashMap<&'a str, &'a Function>,
    f: &'a Function,
    decls: Vec<String>,
    assume: Vec<String>,
    env: Env,
    fresh: usize,
    report: Report,
    failed: HashSet<Key>,
}

pub fn verify(program: &Program, types: &Types, specs: &[SpecTable], use_cache: bool) -> R<Report> {
    let map: HashMap<&str, &Function> = program.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut solver = Solver::new(use_cache);
    let mut prelude = String::from("(declare-sort Bag 0)\n");
    for s in &program.structs {
        let fields: Vec<String> = s.fields.iter().map(|(n, t)| format!("({}.{n} {})", s.name, sort_of(*t, &program.structs))).collect();
        prelude.push_str(&format!("(declare-datatypes ((S_{0} 0)) (((mk-{0} {1}))))\n", s.name, fields.join(" ")));
    }
    for t in specs {
        // Outside its range a spec fn is unknown; contracts must prove they stay inside.
        let mut body = format!("(spec-outside.{} n)", t.name);
        for (k, v) in t.values.iter().enumerate().rev() {
            body = format!("(ite (= n {}) {} {body})", num(t.lo + k as i64), num(*v));
        }
        prelude.push_str(&format!("(declare-fun spec-outside.{0} (Int) Int)\n(define-fun spec.{0} ((n Int)) Int {body})\n", t.name));
    }
    let mut total = Report::default();
    for f in &program.fns {
        let mut v = Verifier {
            structs: &program.structs,
            types,
            specs,
            solver: &mut solver,
            prelude: &prelude,
            check_wd: true,
            in_assert: false,
            assert_undefined: false,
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
        total.hints.extend(v.report.hints);
    }
    Ok(total)
}

fn sort_of(t: Type, structs: &[StructDef]) -> String {
    match t {
        Type::I64 => "Int".into(),
        Type::F64 => FLOAT.into(),
        Type::Bool => "Bool".into(),
        Type::Struct(i) => format!("S_{}", structs[i].name),
        Type::List(e) => format!("(Array Int {})", sort_of(e.ty(), structs)),
        Type::Unit => unreachable!(),
    }
}

impl<'a> Verifier<'a> {
    fn sort(&self, t: Type) -> String {
        sort_of(t, self.structs)
    }

    fn constant(&mut self, hint: &str, sort: &str) -> String {
        self.fresh += 1;
        // `$` marks hidden loop counters, which are valid SMT symbol characters.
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
        let sort = self.sort(ty);
        let n = self.constant(hint, &sort);
        if ty == Type::I64 {
            self.assume.push(in_i64(&n));
        }
        n
    }

    fn fresh_list(&mut self, hint: &str, elem: Elem) -> Val {
        let sort = self.sort(Type::List(elem));
        let data = self.constant(hint, &sort);
        let len = self.constant(&format!("{hint}_len"), "Int");
        self.assume.push(format!("(<= 0 {len} 1152921504606846975)"));
        let bag = self.bag(hint);
        Val::List { data, len, elem, bag }
    }

    fn bag(&mut self, hint: &str) -> String {
        self.constant(&format!("{hint}_bag"), "Bag")
    }

    fn fresh_value(&mut self, hint: &str, ty: Type) -> Val {
        match ty {
            Type::List(e) => self.fresh_list(hint, e),
            _ => Val::Scalar(self.fresh_scalar(hint, ty), ty),
        }
    }

    fn query(&self, goal: &str) -> String {
        let mut q = self.prelude.to_string();
        q.push_str(&self.decls.join("\n"));
        for a in &self.assume {
            q.push_str("\n(assert ");
            q.push_str(a);
            q.push(')');
        }
        q.push_str(&format!("\n(assert (not {goal}))\n(check-sat)\n"));
        q
    }

    fn prove(&mut self, goal: &str) -> R<bool> {
        let q = self.query(goal);
        self.solver.unsat(&q)
    }

    /// Values of the visible variables for which the goal is false. Inside loops
    /// these describe a state the prover cannot exclude, reachable or not.
    fn counterexample(&mut self, goal: &str) -> R<Option<String>> {
        let mut names = Vec::new();
        let mut terms = Vec::new();
        for (name, v) in &self.env {
            if name.starts_with('$') {
                continue;
            }
            match v {
                Val::Scalar(t, Type::I64 | Type::Bool) => {
                    names.push(name.clone());
                    terms.push(t.clone());
                }
                Val::List { len, .. } => {
                    names.push(format!("len({name})"));
                    terms.push(len.clone());
                }
                _ => {}
            }
        }
        if terms.is_empty() {
            return Ok(None);
        }
        let q = self.query(goal);
        let Some(values) = self.solver.model(&q, &terms)? else { return Ok(None) };
        let parts: Vec<String> = names.iter().zip(values).map(|(n, v)| format!("{n} = {v}")).collect();
        Ok(Some(parts.join(", ")))
    }

    /// Obligation with a runtime check as fallback.
    fn oblige(&mut self, key: Key, line: usize, goal: String, what: &str) -> R<()> {
        if self.prove(&goal)? {
            self.report.proven.insert(key);
        } else {
            self.failed.insert(key);
            let what = match self.counterexample(&goal)? {
                Some(c) => format!("{what}; fails for {c}"),
                None => format!("{what}; the prover could not decide (no counterexample)"),
            };
            self.report.unproven.push((line, what));
        }
        self.assume.push(goal);
        Ok(())
    }

    /// Obligation without fallback: contracts themselves must be well-defined.
    fn must(&mut self, line: usize, goal: String, what: &str) -> R<()> {
        if !self.check_wd {
            return Ok(());
        }
        if !self.prove(&goal)? {
            // An assert keeps its runtime check instead of being rejected.
            if self.in_assert {
                self.assert_undefined = true;
                return Ok(());
            }
            let example = self.counterexample(&goal)?.map(|c| format!(", for example with {c}")).unwrap_or_default();
            let note = "; invariants are also checked before the first iteration and after the last";
            return Err(Error::new(line, format!("contract is not well-defined: {what}{example}{note}")));
        }
        self.assume.push(goal);
        Ok(())
    }

    /// Runs `f` under `cond`; facts learned there only hold under that condition.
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
            let v = self.fresh_value(&p.name, p.ty);
            if let Val::List { .. } = v {
                self.env.insert(format!("$old.{}", p.name), v.clone());
            }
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

    fn ensures(&mut self, site: usize, line: usize, result: Option<Val>) -> R<()> {
        let f = self.f;
        if let Some(r) = result {
            self.env.insert("result".into(), r);
        }
        for (k, e) in f.ensures.iter().enumerate() {
            let goal = self.expr(e, true)?;
            self.oblige((site, Kind::Ensures(k)), line, goal, &format!("ensures from line {}", e.line))?;
        }
        self.env.remove("result");
        Ok(())
    }

    /// Returns true if execution can continue past the block.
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

    /// The value of zero-initialized memory.
    fn zero(&self, t: Type) -> String {
        match t {
            Type::I64 => "0".into(),
            Type::F64 => float(0.0),
            Type::Bool => "false".into(),
            Type::Struct(i) => {
                let s = &self.structs[i];
                let parts: Vec<String> = s.fields.iter().map(|(_, t)| self.zero(*t)).collect();
                format!("(mk-{} {})", s.name, parts.join(" "))
            }
            Type::List(_) | Type::Unit => unreachable!(),
        }
    }

    /// `old` with one field replaced.
    fn with_field(&self, i: usize, old: &str, field: &str, value: &str) -> String {
        let def = &self.structs[i];
        let parts: Vec<String> = def
            .fields
            .iter()
            .map(|(f, _)| if f == field { value.to_string() } else { format!("({}.{f} {old})", def.name) })
            .collect();
        format!("(mk-{} {})", def.name, parts.join(" "))
    }

    fn set_scalar(&mut self, name: &str, ty: Type, term: &str) {
        let sort = self.sort(ty);
        let n = self.define(name, &sort, term);
        self.env.insert(name.to_string(), Val::Scalar(n, ty));
    }

    fn stmt(&mut self, s: &Stmt) -> R<bool> {
        match &s.kind {
            StmtKind::Assign { name, value, .. } => {
                let ty = self.types[&value.id];
                match (&value.kind, ty) {
                    (ExprKind::ListLit(items), Type::List(elem)) => {
                        let sort = self.sort(ty);
                        let mut data = self.constant(name, &sort);
                        for (i, it) in items.iter().enumerate() {
                            let v = self.expr(it, false)?;
                            data = self.define(name, &sort, &format!("(store {data} {i} {v})"));
                        }
                        let len = items.len().to_string();
                        let bag = self.bag(name);
                        self.env.insert(name.clone(), Val::List { data, len, elem, bag });
                    }
                    (ExprKind::Zeros(n), Type::List(elem)) => {
                        let n = self.expr(n, false)?;
                        let goal = format!("(<= 0 {n} 1152921504606846975)");
                        self.oblige((value.id, Kind::Size), value.line, goal, "list size is valid")?;
                        let sort = self.sort(ty);
                        let zero = self.zero(elem.ty());
                        let data = self.define(name, &sort, &format!("((as const {sort}) {zero})"));
                        let len = self.define(name, "Int", &n);
                        let bag = self.bag(name);
                        self.env.insert(name.clone(), Val::List { data, len, elem, bag });
                    }
                    (ExprKind::Call(f, args), Type::List(_)) => {
                        let v = self.call(value, f, args)?;
                        self.env.insert(name.clone(), v);
                    }
                    _ => {
                        let t = self.expr(value, false)?;
                        self.set_scalar(name, ty, &t);
                    }
                }
            }
            StmtKind::FieldAssign { name, field, value } => {
                let v = self.expr(value, false)?;
                let Val::Scalar(old, ty @ Type::Struct(i)) = self.env[name].clone() else { unreachable!() };
                let term = self.with_field(i, &old, field, &v);
                self.set_scalar(name, ty, &term);
            }
            StmtKind::IndexAssign { name, field, index, value } => {
                let i = self.expr(index, false)?;
                let v = self.expr(value, false)?;
                let Val::List { data, len, elem, .. } = self.env[name].clone() else { unreachable!() };
                let goal = format!("(and (<= 0 {i}) (< {i} {len}))");
                self.oblige((s.id, Kind::Bounds), s.line, goal, &format!("index into '{name}' is valid"))?;
                let sort = self.sort(Type::List(elem));
                let v = match (field, elem) {
                    (Some(f), Elem::Struct(k)) => self.with_field(k, &format!("(select {data} {i})"), f, &v),
                    _ => v,
                };
                let data = self.define(name, &sort, &format!("(store {data} {i} {v})"));
                let bag = self.bag(name);
                self.env.insert(name.clone(), Val::List { data, len, elem, bag });
            }
            StmtKind::Swap { name, i, j } => {
                let i = self.expr(i, false)?;
                let j = self.expr(j, false)?;
                let Val::List { data, len, elem, bag } = self.env[name].clone() else { unreachable!() };
                for (kind, k) in [(Kind::Bounds, &i), (Kind::Bounds2, &j)] {
                    let goal = format!("(and (<= 0 {k}) (< {k} {len}))");
                    self.oblige((s.id, kind), s.line, goal, &format!("index into '{name}' is valid"))?;
                }
                let sort = self.sort(Type::List(elem));
                let term = format!("(store (store {data} {i} (select {data} {j})) {j} (select {data} {i}))");
                let data = self.define(name, &sort, &term);
                self.env.insert(name.clone(), Val::List { data, len, elem, bag });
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
                self.env.insert(var.clone(), Val::Scalar(lo.clone(), Type::I64));
                self.check_invariants(s, invariants, true)?;
                self.havoc(body);
                let head = self.env.clone();
                let base = self.assume.len();

                let i = self.fresh_scalar(var, Type::I64);
                self.assume.push(format!("(and (<= {lo} {i}) (< {i} {hi}))"));
                self.env.insert(var.clone(), Val::Scalar(i.clone(), Type::I64));
                self.assume_invariants(invariants)?;
                if self.block(body)? {
                    let next = self.define(var, "Int", &format!("(+ {i} 1)"));
                    self.env.insert(var.clone(), Val::Scalar(next, Type::I64));
                    self.check_invariants(s, invariants, false)?;
                }
                self.assume.truncate(base);
                self.env = head;

                let end = self.define(var, "Int", &format!("(ite (<= {lo} {hi}) {hi} {lo})"));
                self.env.insert(var.clone(), Val::Scalar(end, Type::I64));
                self.assume_invariants(invariants)?;
                self.env.remove(var);
            }
            StmtKind::Return(value) => {
                let r = match value {
                    Some(v) => Some(match (&v.kind, self.types[&v.id]) {
                        (ExprKind::Var(n), Type::List(_)) => self.env[n].clone(),
                        (_, t) => Val::Scalar(self.expr(v, false)?, t),
                    }),
                    None => None,
                };
                self.ensures(s.id, s.line, r)?;
                return Ok(false);
            }
            StmtKind::Assert(e) => {
                let spec = !calls_code(e, self.fns, self.structs);
                self.in_assert = true;
                self.assert_undefined = false;
                let t = self.expr(e, spec);
                self.in_assert = false;
                let t = t?;
                if self.assert_undefined {
                    self.failed.insert((s.id, Kind::Assert));
                    self.report.unproven.push((s.line, "assert; it may read outside a list or divide by zero".into()));
                } else {
                    self.oblige((s.id, Kind::Assert), s.line, t, "assert")?;
                }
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
                (Val::Scalar(a, ty), Val::Scalar(b, _)) if a != b => {
                    let term = format!("(ite {cond} {a} {b})");
                    self.set_scalar(&name, *ty, &term);
                }
                (Val::List { data: a, len, elem, bag: x }, Val::List { data: b, bag: y, .. }) if a != b => {
                    let sort = self.sort(Type::List(*elem));
                    let data = self.define(&name, &sort, &format!("(ite {cond} {a} {b})"));
                    let bag = if x == y { x.clone() } else { self.define(&name, "Bag", &format!("(ite {cond} {x} {y})")) };
                    self.env.insert(name, Val::List { data, len: len.clone(), elem: *elem, bag });
                }
                _ => {}
            }
        }
    }

    /// Everything the loop body can change becomes unknown.
    fn havoc(&mut self, body: &[Stmt]) {
        let mut names = std::collections::BTreeSet::new();
        changed(body, self.fns, &mut names);
        // Lists that are only swapped keep their elements.
        let mut rewritten = std::collections::BTreeSet::new();
        overwritten(body, self.fns, &mut rewritten);
        for n in names {
            match self.env.get(&n).cloned() {
                Some(Val::Scalar(_, ty)) => {
                    let v = self.fresh_scalar(&n, ty);
                    self.env.insert(n, Val::Scalar(v, ty));
                }
                Some(Val::List { len, elem, bag, .. }) => {
                    let sort = self.sort(Type::List(elem));
                    let data = self.constant(&n, &sort);
                    let bag = if rewritten.contains(&n) { self.bag(&n) } else { bag };
                    self.env.insert(n, Val::List { data, len, elem, bag });
                }
                None => {} // created inside the body
            }
        }
    }

    fn check_invariants(&mut self, s: &Stmt, invariants: &[Expr], entry: bool) -> R<()> {
        for (k, inv) in invariants.iter().enumerate() {
            let goal = self.expr(inv, true)?;
            let (kind, what) = if entry {
                (Kind::InvEntry(k), "invariant holds before the loop")
            } else {
                (Kind::InvKeep(k), "invariant is preserved")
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
        self.oblige((e.id, Kind::Overflow), e.line, in_i64(&n), "no overflow")?;
        Ok(n)
    }

    /// Translates an expression into an SMT term. Contracts (`spec`) use
    /// unbounded integers.
    fn expr(&mut self, e: &Expr, spec: bool) -> R<String> {
        Ok(match &e.kind {
            ExprKind::Int(v) => num(*v),
            ExprKind::Float(v) => float(*v),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::ToFloat(a) => {
                let a = self.expr(a, spec)?;
                format!("((_ to_fp 11 53) RNE (to_real {a}))")
            }
            ExprKind::Var(n) => self.env[n].scalar().to_string(),
            ExprKind::Field(base, field) => {
                let Type::Struct(i) = self.types[&base.id] else { unreachable!() };
                let v = self.expr(base, spec)?;
                let term = format!("({}.{field} {v})", self.structs[i].name);
                if spec {
                    term
                } else {
                    let ty = self.types[&e.id];
                    let sort = self.sort(ty);
                    let x = self.define("f", &sort, &term);
                    if ty == Type::I64 {
                        self.assume.push(in_i64(&x));
                    }
                    x
                }
            }
            ExprKind::Neg(a) => {
                let a = self.expr(a, spec)?;
                if self.types[&e.id] == Type::F64 {
                    return Ok(format!("(fp.neg {a})"));
                }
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
            ExprKind::Binary(op, x, y) => {
                let float_op = self.types[&x.id] == Type::F64;
                let a = self.expr(x, spec)?;
                let b = self.expr(y, spec)?;
                use BinOp::*;
                if float_op {
                    let f = match op {
                        Add => "fp.add RNE",
                        Sub => "fp.sub RNE",
                        Mul => "fp.mul RNE",
                        FDiv => "fp.div RNE",
                        Eq => "fp.eq",
                        Ne => return Ok(format!("(not (fp.eq {a} {b}))")),
                        Lt => "fp.lt",
                        Le => "fp.leq",
                        Gt => "fp.gt",
                        Ge => "fp.geq",
                        _ => unreachable!(),
                    };
                    return Ok(format!("({f} {a} {b})"));
                }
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
                            self.must(e.line, goal, "possible division by zero")?;
                        } else {
                            self.oblige((e.id, Kind::DivZero), e.line, goal, "divisor is not zero")?;
                            if self.prove(&format!("(and (>= {a} 0) (> {b} 0))"))? {
                                self.report.hints.insert((e.id, Kind::NonNegative));
                            }
                        }
                        // floor division as in Python; SMT-LIB does this for positive divisors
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
                    And | Or | FDiv => unreachable!(),
                }
            }
            ExprKind::Index(n, i) => {
                let i = self.expr(i, spec)?;
                let Val::List { data, len, elem, .. } = self.env[n].clone() else { unreachable!() };
                let goal = format!("(and (<= 0 {i}) (< {i} {len}))");
                if spec {
                    self.must(e.line, goal, &format!("index into '{n}' may be out of bounds"))?;
                    format!("(select {data} {i})")
                } else {
                    self.oblige((e.id, Kind::Bounds), e.line, goal, &format!("index into '{n}' is valid"))?;
                    let sort = self.sort(elem.ty());
                    let v = self.define("x", &sort, &format!("(select {data} {i})"));
                    if elem == Elem::I64 {
                        self.assume.push(in_i64(&v));
                    }
                    v
                }
            }
            ExprKind::Permutation(a, b) => {
                let (Val::List { bag: x, len: m, .. }, Val::List { bag: y, len: n, .. }) = (&self.env[a], &self.env[b]) else {
                    unreachable!()
                };
                format!("(and (= {x} {y}) (= {m} {n}))")
            }
            ExprKind::Len(n) => match &self.env[n] {
                Val::List { len, .. } => len.clone(),
                Val::Scalar(..) => unreachable!(),
            },
            ExprKind::Call(name, args) if self.specs.iter().any(|t| &t.name == name) => {
                let specs = self.specs;
                let t = specs.iter().find(|t| &t.name == name).unwrap();
                let a = self.expr(&args[0], spec)?;
                let (lo, hi) = (num(t.lo), num(t.lo + t.values.len() as i64 - 1));
                self.must(e.line, format!("(<= {lo} {a} {hi})"), &format!("argument of '{name}' may leave its range"))?;
                format!("(spec.{name} {a})")
            }
            ExprKind::Call(name, args) => match self.types[&e.id] {
                Type::Struct(i) if !self.fns.contains_key(name.as_str()) => {
                    let mut parts = Vec::new();
                    for a in args {
                        parts.push(self.expr(a, spec)?);
                    }
                    format!("(mk-{} {})", self.structs[i].name, parts.join(" "))
                }
                _ => self.call(e, name, args)?.scalar().to_string(),
            },
            ExprKind::All { body, var, lo, hi } => {
                let lo = self.expr(lo, true)?;
                let hi = self.expr(hi, true)?;
                self.fresh += 1;
                let q = format!("{var}!q{}", self.fresh);
                let range = format!("(and (<= {lo} {q}) (< {q} {hi}))");
                // check well-definedness for an arbitrary q
                let (n_decls, n_assume) = (self.decls.len(), self.assume.len());
                self.decls.push(format!("(declare-const {q} Int)"));
                self.assume.push(range.clone());
                self.env.insert(var.clone(), Val::Scalar(q.clone(), Type::I64));
                let body = self.expr(body, true);
                self.env.remove(var);
                self.decls.truncate(n_decls);
                self.assume.truncate(n_assume);
                format!("(forall (({q} Int)) (=> {range} {}))", body?)
            }
            ExprKind::ListLit(_) | ExprKind::Zeros(_) => unreachable!(),
        })
    }

    fn call(&mut self, e: &Expr, name: &str, args: &[Expr]) -> R<Val> {
        let callee: &Function = self.fns[name];
        let mut inner = Env::new();
        for (a, p) in args.iter().zip(&callee.params) {
            let v = match (&a.kind, p.ty) {
                (ExprKind::Var(n), Type::List(_)) => self.env[n].clone(),
                _ => Val::Scalar(self.expr(a, false)?, p.ty),
            };
            if let Val::List { .. } = v {
                inner.insert(format!("$old.{}", p.name), v.clone());
            }
            inner.insert(p.name.clone(), v);
        }
        let caller = std::mem::replace(&mut self.env, inner);
        for (k, r) in callee.requires.iter().enumerate() {
            // well-definedness is checked in the callee itself
            self.check_wd = false;
            let goal = self.expr(r, true)?;
            self.check_wd = true;
            self.oblige((e.id, Kind::Requires(k)), e.line, goal, &format!("requires of '{name}' (line {})", r.line))?;
        }
        let mut inner = std::mem::replace(&mut self.env, caller);
        for (a, p) in args.iter().zip(&callee.params) {
            if p.mutable {
                let ExprKind::Var(n) = &a.kind else { unreachable!() };
                let Val::List { len, elem, .. } = self.env[n].clone() else { unreachable!() };
                let sort = self.sort(p.ty);
                let data = self.constant(n, &sort);
                let bag = self.bag(n);
                let v = Val::List { data, len, elem, bag };
                self.env.insert(n.clone(), v.clone());
                inner.insert(p.name.clone(), v);
            }
        }
        let result = if callee.ret == Type::Unit {
            Val::Scalar(String::new(), Type::Unit)
        } else {
            self.fresh_value("r", callee.ret)
        };
        inner.insert("result".into(), result.clone());
        let caller = std::mem::replace(&mut self.env, inner);
        for post in &callee.ensures {
            self.check_wd = false;
            let t = self.expr(post, true)?;
            self.check_wd = true;
            self.assume.push(t);
        }
        self.env = caller;
        Ok(result)
    }
}

/// Names whose value may change in these statements.
fn changed(stmts: &[Stmt], fns: &HashMap<&str, &Function>, out: &mut std::collections::BTreeSet<String>) {
    fn calls(e: &Expr, fns: &HashMap<&str, &Function>, out: &mut std::collections::BTreeSet<String>) {
        if let ExprKind::Call(n, args) = &e.kind {
            // Struct constructors are not functions and change nothing.
            for (a, p) in args.iter().zip(fns.get(n.as_str()).map_or(&[][..], |f| &f.params)) {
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
            StmtKind::IndexAssign { name, .. } | StmtKind::FieldAssign { name, .. } | StmtKind::Swap { name, .. } => {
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

/// Lists whose elements may be replaced: written by index, or passed as `mut`.
fn overwritten(stmts: &[Stmt], fns: &HashMap<&str, &Function>, out: &mut std::collections::BTreeSet<String>) {
    for s in stmts {
        match &s.kind {
            StmtKind::IndexAssign { name, .. } => {
                out.insert(name.clone());
            }
            StmtKind::Assign { .. } | StmtKind::Call(_) => {
                // Calls to functions with `mut` parameters are the only other writers.
                changed(std::slice::from_ref(s), fns, out);
            }
            StmtKind::If { then, els, .. } => {
                overwritten(then, fns, out);
                overwritten(els, fns, out);
            }
            StmtKind::While { body, .. } | StmtKind::For { body, .. } => overwritten(body, fns, out),
            _ => {}
        }
    }
}

/// Whether an expression calls a function or builds a struct.
fn calls_code(e: &Expr, fns: &HashMap<&str, &Function>, structs: &[StructDef]) -> bool {
    let go = |a: &Expr| calls_code(a, fns, structs);
    match &e.kind {
        ExprKind::Call(n, args) => {
            fns.contains_key(n.as_str()) || structs.iter().any(|s| &s.name == n) || args.iter().any(go)
        }
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::ToFloat(a) | ExprKind::Field(a, _) | ExprKind::Index(_, a) => go(a),
        ExprKind::Binary(_, a, b) => go(a) || go(b),
        _ => false,
    }
}
