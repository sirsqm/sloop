//! `spec fn name(...) -> bool` over lists: a named condition. It is expanded
//! into every contract that uses it, so the prover sees ordinary formulas.

use crate::ast::*;
use crate::Error;
use std::collections::HashMap;

const MAX_NODES: usize = 100_000;

struct Expand {
    preds: HashMap<String, (Vec<Param>, Expr)>,
    next_id: usize,
}

impl Expand {
    fn expr(&mut self, e: &Expr) -> Result<Expr, Error> {
        if let ExprKind::Call(name, args) = &e.kind {
            if let Some((params, body)) = self.preds.get(name).cloned() {
                if args.len() != params.len() {
                    return Err(Error::new(e.line, format!("'{name}' expects {} arguments", params.len())));
                }
                let mut lists = HashMap::new();
                let mut scalars = HashMap::new();
                for (a, p) in args.iter().zip(&params) {
                    if let Type::List(_) = p.ty {
                        let ExprKind::Var(n) = &a.kind else {
                            return Err(Error::new(e.line, "a list must be passed by name"));
                        };
                        lists.insert(p.name.clone(), n.clone());
                    } else {
                        scalars.insert(p.name.clone(), self.expr(a)?);
                    }
                }
                return self.subst(&body, e.line, &lists, &scalars, &mut HashMap::new());
            }
        }
        self.subst(e, e.line, &HashMap::new(), &HashMap::new(), &mut HashMap::new())
    }

    /// Copy of `e` with fresh ids, parameters replaced by arguments and bound
    /// variables renamed so that they cannot capture a name from an argument.
    fn subst(
        &mut self,
        e: &Expr,
        line: usize,
        lists: &HashMap<String, String>,
        scalars: &HashMap<String, Expr>,
        bound: &mut HashMap<String, String>,
    ) -> Result<Expr, Error> {
        self.next_id += 1;
        let id = self.next_id;
        if id > (1 << 40) + MAX_NODES {
            return Err(Error::new(line, "contract becomes too large after expansion"));
        }
        let list = |n: &String| lists.get(n).unwrap_or(n).clone();
        macro_rules! go {
            ($x:expr) => {
                Box::new(self.subst($x, line, lists, scalars, bound)?)
            };
        }
        let kind = match &e.kind {
            ExprKind::Var(n) => {
                if let Some(b) = bound.get(n) {
                    ExprKind::Var(b.clone())
                } else if let Some(a) = scalars.get(n) {
                    return self.subst(&a.clone(), line, &HashMap::new(), &HashMap::new(), &mut HashMap::new());
                } else {
                    ExprKind::Var(list(n))
                }
            }
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::Len(n) => ExprKind::Len(list(n)),
            ExprKind::Permutation(a, b) => ExprKind::Permutation(list(a), list(b)),
            ExprKind::Index(n, i) => ExprKind::Index(list(n), go!(i)),
            ExprKind::Neg(a) => ExprKind::Neg(go!(a)),
            ExprKind::Not(a) => ExprKind::Not(go!(a)),
            ExprKind::ToFloat(a) => ExprKind::ToFloat(go!(a)),
            ExprKind::Field(a, f) => ExprKind::Field(go!(a), f.clone()),
            ExprKind::Binary(op, a, b) => ExprKind::Binary(*op, go!(a), go!(b)),
            ExprKind::All { body, var, lo, hi } => {
                let (lo, hi) = (go!(lo), go!(hi));
                let fresh = format!("{var}$q{id}");
                let outer = bound.insert(var.clone(), fresh.clone());
                let body = go!(body);
                match outer {
                    Some(o) => bound.insert(var.clone(), o),
                    None => bound.remove(var),
                };
                ExprKind::All { body, var: fresh, lo, hi }
            }
            ExprKind::Call(name, args) => {
                let mut new = Vec::new();
                for a in args {
                    new.push(*go!(a));
                }
                let call = Expr { id, line, kind: ExprKind::Call(name.clone(), new) };
                // A predicate used inside another expression.
                return if self.preds.contains_key(name) { self.expr(&call) } else { Ok(call) };
            }
            ExprKind::ListLit(_) | ExprKind::Zeros(_) => {
                return Err(Error::new(line, "lists cannot be created in a contract"))
            }
        };
        Ok(Expr { id, line, kind })
    }

    fn all(&mut self, list: &mut [Expr]) -> Result<(), Error> {
        for e in list {
            *e = self.expr(e)?;
        }
        Ok(())
    }

    fn block(&mut self, stmts: &mut [Stmt]) -> Result<(), Error> {
        for s in stmts {
            match &mut s.kind {
                StmtKind::If { then, els, .. } => {
                    self.block(then)?;
                    self.block(els)?;
                }
                StmtKind::While { invariants, body, .. } | StmtKind::For { invariants, body, .. } => {
                    self.all(invariants)?;
                    self.block(body)?;
                }
                StmtKind::Assert(e) => *e = self.expr(e)?,
                _ => {}
            }
        }
        Ok(())
    }
}

fn calls(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Call(n, args) => n == name || args.iter().any(|a| calls(a, name)),
        ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::ToFloat(a) | ExprKind::Field(a, _) | ExprKind::Index(_, a) => {
            calls(a, name)
        }
        ExprKind::Binary(_, a, b) => calls(a, name) || calls(b, name),
        ExprKind::All { body, lo, hi, .. } => calls(body, name) || calls(lo, name) || calls(hi, name),
        _ => false,
    }
}

/// Moves the boolean spec functions into `program.predicates` and expands them.
pub fn expand(program: &mut Program) -> Result<(), Error> {
    let (preds, tables): (Vec<Function>, Vec<Function>) =
        std::mem::take(&mut program.specs).into_iter().partition(|f| f.ret == Type::Bool);
    program.specs = tables;
    let mut x = Expand { preds: HashMap::new(), next_id: 1 << 40 };
    for p in &preds {
        let body = match p.body.as_slice() {
            [Stmt { kind: StmtKind::Return(Some(e)), .. }] if p.requires.is_empty() && p.ensures.is_empty() && !p.uses_io => e,
            _ => return Err(Error::new(p.line, format!("spec fn '{}' must consist of one 'return <condition>'", p.name))),
        };
        // Earlier predicates are expanded first, so there can be no recursion.
        let body = x.expr(body)?;
        if calls(&body, &p.name) {
            return Err(Error::new(p.line, format!("spec fn '{}' must not call itself", p.name)));
        }
        let clash = x.preds.contains_key(&p.name)
            || program.fns.iter().any(|f| f.name == p.name)
            || program.specs.iter().any(|f| f.name == p.name)
            || program.structs.iter().any(|s| s.name == p.name);
        if clash {
            return Err(Error::new(p.line, format!("'{}' is defined twice", p.name)));
        }
        x.preds.insert(p.name.clone(), (p.params.clone(), body));
    }
    for f in &mut program.fns {
        x.all(&mut f.requires)?;
        x.all(&mut f.ensures)?;
        x.block(&mut f.body)?;
    }
    program.predicates = preds;
    Ok(())
}
