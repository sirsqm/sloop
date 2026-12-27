//! `spec fn`: a pure function of one bounded i64, usable in contracts.
//!
//! The compiler evaluates it for its whole domain. The solver and the generated
//! code then both work with that exact table, so no induction is needed.

use crate::ast::*;
use crate::Error;

const MAX_DOMAIN: i64 = 1001;
const MAX_STEPS: u64 = 1_000_000;

pub struct SpecTable {
    pub name: String,
    pub lo: i64,
    pub values: Vec<i64>,
}

#[derive(Clone, Copy)]
enum V {
    Int(i64),
    Bool(bool),
}

struct Eval<'a> {
    done: &'a [SpecTable],
    f: &'a Function,
    lo: i64,
    memo: Vec<Option<i64>>,
    active: Vec<bool>,
    steps: u64,
}

fn bad(line: usize, msg: impl Into<String>) -> Error {
    Error::new(line, msg)
}

/// Reads `requires LO <= p <= HI` with literal bounds.
fn domain(f: &Function) -> Result<(i64, i64), Error> {
    let shape = || bad(f.line, format!("spec fn '{}' needs 'requires LO <= {} <= HI' with numbers", f.name, f.params[0].name));
    let lit = |e: &Expr| match &e.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Neg(a) => match a.kind {
            ExprKind::Int(v) => Some(-v),
            _ => None,
        },
        _ => None,
    };
    let is_param = |e: &Expr| matches!(&e.kind, ExprKind::Var(n) if *n == f.params[0].name);
    let [req] = f.requires.as_slice() else { return Err(shape()) };
    let ExprKind::Binary(BinOp::And, a, b) = &req.kind else { return Err(shape()) };
    let (ExprKind::Binary(x, lo, p), ExprKind::Binary(y, q, hi)) = (&a.kind, &b.kind) else { return Err(shape()) };
    if !is_param(p) || !is_param(q) {
        return Err(shape());
    }
    let lo = lit(lo).and_then(|v| match x {
        BinOp::Le => Some(v),
        BinOp::Lt => v.checked_add(1),
        _ => None,
    });
    let hi = lit(hi).and_then(|v| match y {
        BinOp::Le => Some(v),
        BinOp::Lt => v.checked_sub(1),
        _ => None,
    });
    match (lo, hi) {
        (Some(lo), Some(hi)) if lo <= hi && hi.checked_sub(lo).is_some_and(|d| d < MAX_DOMAIN) => Ok((lo, hi)),
        (Some(lo), Some(hi)) => Err(bad(
            f.line,
            format!("spec fn '{}': the range {lo}..={hi} must hold 1 to {MAX_DOMAIN} values", f.name),
        )),
        _ => Err(shape()),
    }
}

pub fn tables(specs: &[Function]) -> Result<Vec<SpecTable>, Error> {
    let mut done: Vec<SpecTable> = Vec::new();
    for f in specs {
        if f.params.len() != 1 || f.params[0].ty != Type::I64 || f.ret != Type::I64 || f.uses_io || !f.ensures.is_empty() {
            return Err(bad(f.line, "a spec fn has the form 'spec fn name(n: i64) -> i64' with one requires"));
        }
        if done.iter().any(|t| t.name == f.name) {
            return Err(bad(f.line, format!("'{}' is defined twice", f.name)));
        }
        let (lo, hi) = domain(f)?;
        let n = (hi - lo + 1) as usize;
        let mut ev = Eval { done: &done, f, lo, memo: vec![None; n], active: vec![false; n], steps: 0 };
        let values = (lo..=hi).map(|k| ev.value(k, f.line)).collect::<Result<_, _>>()?;
        done.push(SpecTable { name: f.name.clone(), lo, values });
    }
    Ok(done)
}

impl Eval<'_> {
    fn value(&mut self, arg: i64, line: usize) -> Result<i64, Error> {
        let name = &self.f.name;
        let k = arg
            .checked_sub(self.lo)
            .filter(|k| *k >= 0 && (*k as usize) < self.memo.len())
            .ok_or_else(|| bad(line, format!("spec fn '{name}' is called outside its range with {arg}")))? as usize;
        if let Some(v) = self.memo[k] {
            return Ok(v);
        }
        if self.active[k] {
            return Err(bad(line, format!("spec fn '{name}' does not terminate for {arg}")));
        }
        self.active[k] = true;
        let body = &self.f.body;
        let v = self
            .block(body, arg)?
            .ok_or_else(|| bad(self.f.line, format!("spec fn '{}' returns nothing for {arg}", self.f.name)))?;
        self.memo[k] = Some(v);
        Ok(v)
    }

    fn block(&mut self, stmts: &[Stmt], arg: i64) -> Result<Option<i64>, Error> {
        for s in stmts {
            match &s.kind {
                StmtKind::Return(Some(e)) => return self.int(e, arg).map(Some),
                StmtKind::If { cond, then, els } => {
                    let branch = if self.boolean(cond, arg)? { then } else { els };
                    if let Some(v) = self.block(branch, arg)? {
                        return Ok(Some(v));
                    }
                }
                _ => return Err(bad(s.line, "a spec fn may only use if and return")),
            }
        }
        Ok(None)
    }

    fn int(&mut self, e: &Expr, arg: i64) -> Result<i64, Error> {
        match self.eval(e, arg)? {
            V::Int(v) => Ok(v),
            V::Bool(_) => Err(bad(e.line, "expected i64")),
        }
    }

    fn boolean(&mut self, e: &Expr, arg: i64) -> Result<bool, Error> {
        match self.eval(e, arg)? {
            V::Bool(v) => Ok(v),
            V::Int(_) => Err(bad(e.line, "expected bool")),
        }
    }

    fn eval(&mut self, e: &Expr, arg: i64) -> Result<V, Error> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(bad(e.line, "spec fn takes too long to evaluate"));
        }
        let over = || bad(e.line, format!("spec fn '{}' leaves the i64 range", self.f.name));
        Ok(match &e.kind {
            ExprKind::Int(v) => V::Int(*v),
            ExprKind::Bool(b) => V::Bool(*b),
            ExprKind::Var(n) if *n == self.f.params[0].name => V::Int(arg),
            ExprKind::Neg(a) => {
                let a = self.int(a, arg)?;
                V::Int(a.checked_neg().ok_or_else(over)?)
            }
            ExprKind::Not(a) => V::Bool(!self.boolean(a, arg)?),
            ExprKind::Binary(BinOp::And, a, b) => V::Bool(self.boolean(a, arg)? && self.boolean(b, arg)?),
            ExprKind::Binary(BinOp::Or, a, b) => V::Bool(self.boolean(a, arg)? || self.boolean(b, arg)?),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.int(a, arg)?, self.int(b, arg)?);
                // floor division and remainder, as everywhere in Sloop
                let floor = || -> Option<(i64, i64)> {
                    let (mut q, mut r) = (a.checked_div(b)?, a.checked_rem(b)?);
                    if r != 0 && (r < 0) != (b < 0) {
                        q -= 1;
                        r += b;
                    }
                    Some((q, r))
                };
                match op {
                    BinOp::Add => V::Int(a.checked_add(b).ok_or_else(over)?),
                    BinOp::Sub => V::Int(a.checked_sub(b).ok_or_else(over)?),
                    BinOp::Mul => V::Int(a.checked_mul(b).ok_or_else(over)?),
                    BinOp::Div => V::Int(floor().ok_or_else(over)?.0),
                    BinOp::Mod => V::Int(floor().ok_or_else(over)?.1),
                    BinOp::Eq => V::Bool(a == b),
                    BinOp::Ne => V::Bool(a != b),
                    BinOp::Lt => V::Bool(a < b),
                    BinOp::Le => V::Bool(a <= b),
                    BinOp::Gt => V::Bool(a > b),
                    BinOp::Ge => V::Bool(a >= b),
                    _ => return Err(bad(e.line, "not allowed in a spec fn")),
                }
            }
            ExprKind::Call(name, args) if args.len() == 1 => {
                let x = self.int(&args[0], arg)?;
                if *name == self.f.name {
                    V::Int(self.value(x, e.line)?)
                } else {
                    let t = self.done.iter().find(|t| t.name == *name);
                    let t = t.ok_or_else(|| bad(e.line, format!("unknown spec fn '{name}' (declare it earlier)")))?;
                    let v = x.checked_sub(t.lo).and_then(|k| usize::try_from(k).ok()).and_then(|k| t.values.get(k));
                    V::Int(*v.ok_or_else(|| bad(e.line, format!("'{name}' is called outside its range with {x}")))?)
                }
            }
            _ => return Err(bad(e.line, "not allowed in a spec fn")),
        })
    }
}
