//! Typ-, Effekt- und Mutationsprüfung.

use crate::ast::*;
use crate::Error;
use std::collections::HashMap;

type R<T> = Result<T, Error>;

#[derive(Clone)]
struct Var {
    ty: Type,
    /// Darf neu zugewiesen (Skalar) bzw. verändert (Liste) werden.
    mutable: bool,
}

struct Ctx<'a> {
    fns: HashMap<&'a str, &'a Function>,
    f: &'a Function,
    vars: HashMap<String, Var>,
}

pub fn check(fns: &[Function]) -> R<()> {
    let mut map = HashMap::new();
    for f in fns {
        if map.insert(f.name.as_str(), f).is_some() {
            return Err(Error::new(f.line, format!("'{}' ist doppelt definiert", f.name)));
        }
    }
    for f in fns {
        let mut cx = Ctx { fns: map.clone(), f, vars: HashMap::new() };
        for p in &f.params {
            let v = Var { ty: p.ty, mutable: p.mutable };
            if cx.vars.insert(p.name.clone(), v).is_some() {
                return Err(Error::new(f.line, format!("Parameter '{}' doppelt", p.name)));
            }
        }
        if f.ret == Type::List {
            return Err(Error::new(f.line, "Listen können noch nicht zurückgegeben werden"));
        }
        if f.name == "main" && (!f.params.is_empty() || f.ret != Type::Unit || !f.requires.is_empty()) {
            return Err(Error::new(f.line, "main hat keine Parameter, Rückgabe oder requires"));
        }
        for r in &f.requires {
            cx.spec(r)?;
        }
        if f.ret != Type::Unit {
            cx.vars.insert("result".into(), Var { ty: f.ret, mutable: false });
        }
        for e in &f.ensures {
            cx.spec(e)?;
        }
        cx.vars.remove("result");
        let returns = cx.block(&f.body, true)?;
        if !returns && f.ret != Type::Unit {
            return Err(Error::new(f.line, format!("'{}' gibt nicht auf jedem Weg etwas zurück", f.name)));
        }
    }
    Ok(())
}

impl<'a> Ctx<'a> {
    /// Liefert true, wenn jeder Weg durch den Block mit return endet.
    fn block(&mut self, stmts: &[Stmt], top: bool) -> R<bool> {
        let outer = self.vars.clone();
        let mut returned = false;
        for s in stmts {
            if returned {
                return Err(Error::new(s.line, "Code nach return wird nie ausgeführt"));
            }
            returned = self.stmt(s, top)?;
        }
        self.vars = outer;
        Ok(returned)
    }

    fn stmt(&mut self, s: &Stmt, top: bool) -> R<bool> {
        let err = |m: String| Error::new(s.line, m);
        match &s.kind {
            StmtKind::Assign { name, ann, value } => {
                let ty = match &value.kind {
                    ExprKind::ListLit(items) => {
                        for i in items {
                            self.expect(i, Type::I64)?;
                        }
                        Type::List
                    }
                    ExprKind::Zeros(n) => {
                        self.expect(n, Type::I64)?;
                        Type::List
                    }
                    ExprKind::Call(..) => self.call(value, true)?,
                    _ => self.expr(value, false)?,
                };
                if ty == Type::Unit {
                    return Err(err("diese Funktion gibt nichts zurück".into()));
                }
                if ann.is_some_and(|a| a != ty) {
                    return Err(err(format!("Typ passt nicht: {} erwartet, {} gefunden", ann.unwrap().name(), ty.name())));
                }
                if let Some(v) = self.vars.get(name) {
                    if ty == Type::List || v.ty == Type::List {
                        return Err(err(format!("die Liste '{name}' kann nicht neu zugewiesen werden")));
                    }
                    if !v.mutable {
                        return Err(err(format!("'{name}' ist unveränderlich (Parameter oder Schleifenzähler)")));
                    }
                    if v.ty != ty {
                        return Err(err(format!("'{name}' hat den Typ {}", v.ty.name())));
                    }
                } else {
                    if ty == Type::List && (!top || !matches!(value.kind, ExprKind::ListLit(_) | ExprKind::Zeros(_))) {
                        return Err(err("Listen können nur direkt im Funktionsrumpf angelegt werden".into()));
                    }
                    self.vars.insert(name.clone(), Var { ty, mutable: true });
                }
                Ok(false)
            }
            StmtKind::IndexAssign { name, index, value } => {
                let v = self.lookup(name, s.line)?;
                if v.ty != Type::List {
                    return Err(err(format!("'{name}' ist keine Liste")));
                }
                if !v.mutable {
                    return Err(err(format!("'{name}' ist nicht 'mut' und darf nicht verändert werden")));
                }
                self.expect(index, Type::I64)?;
                self.expect(value, Type::I64)?;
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
                    return Err(err(format!("'{var}' ist schon vergeben")));
                }
                self.vars.insert(var.clone(), Var { ty: Type::I64, mutable: false });
                for i in invariants {
                    self.spec(i)?;
                }
                self.block(body, false)?;
                self.vars.remove(var);
                Ok(false)
            }
            StmtKind::Return(value) => {
                match value {
                    Some(v) if self.f.ret != Type::Unit => self.expect(v, self.f.ret)?,
                    None if self.f.ret == Type::Unit => {}
                    _ => return Err(err("return passt nicht zum Rückgabetyp".into())),
                }
                Ok(true)
            }
            StmtKind::Assert(e) => {
                self.expect(e, Type::Bool)?;
                Ok(false)
            }
            StmtKind::Print(e) => {
                if !self.f.uses_io {
                    return Err(err(format!("'{}' nutzt print, deklariert aber nicht 'uses io'", self.f.name)));
                }
                let t = self.expr(e, false)?;
                if t != Type::I64 && t != Type::Bool {
                    return Err(err("print kann nur i64 und bool ausgeben".into()));
                }
                Ok(false)
            }
            StmtKind::Call(c) => {
                self.call(c, true)?;
                Ok(false)
            }
        }
    }

    fn lookup(&self, name: &str, line: usize) -> R<Var> {
        self.vars
            .get(name)
            .cloned()
            .ok_or_else(|| Error::new(line, format!("'{name}' ist nicht definiert")))
    }

    fn expect(&mut self, e: &Expr, want: Type) -> R<()> {
        let got = self.expr(e, false)?;
        if got != want {
            return Err(Error::new(e.line, format!("{} erwartet, {} gefunden", want.name(), got.name())));
        }
        Ok(())
    }

    fn spec(&mut self, e: &Expr) -> R<()> {
        let t = self.expr(e, true)?;
        if t != Type::Bool {
            return Err(Error::new(e.line, "Vertrag muss bool ergeben"));
        }
        Ok(())
    }

    /// `whole`: der Aufruf steht allein oder ist die ganze rechte Seite.
    fn call(&mut self, e: &Expr, whole: bool) -> R<Type> {
        let ExprKind::Call(name, args) = &e.kind else { unreachable!() };
        let err = |m: String| Error::new(e.line, m);
        let callee = *self.fns.get(name.as_str()).ok_or_else(|| err(format!("unbekannte Funktion '{name}'")))?;
        if name == "main" {
            return Err(err("main kann nicht aufgerufen werden".into()));
        }
        if callee.uses_io && !self.f.uses_io {
            return Err(err(format!("'{name}' braucht 'uses io', '{}' deklariert es nicht", self.f.name)));
        }
        if args.len() != callee.params.len() {
            return Err(err(format!("'{name}' erwartet {} Argumente", callee.params.len())));
        }
        if !whole && callee.params.iter().any(|p| p.mutable) {
            return Err(err(format!("'{name}' verändert Listen und muss allein in einer Zeile stehen")));
        }
        for (i, (a, p)) in args.iter().zip(&callee.params).enumerate() {
            if p.ty != Type::List {
                self.expect(a, p.ty)?;
                continue;
            }
            let ExprKind::Var(n) = &a.kind else {
                return Err(err("eine Liste muss als Name übergeben werden".into()));
            };
            let v = self.lookup(n, a.line)?;
            if v.ty != Type::List {
                return Err(err(format!("'{n}' ist keine Liste")));
            }
            if p.mutable {
                if !v.mutable {
                    return Err(err(format!("'{n}' ist nicht 'mut'")));
                }
                // Kein Aliasing: eine veränderbare Liste darf nur einmal vorkommen.
                let twice = args.iter().enumerate().any(|(j, b)| j != i && matches!(&b.kind, ExprKind::Var(m) if m == n));
                if twice {
                    return Err(err(format!("'{n}' wird veränderbar und zugleich ein zweites Mal übergeben")));
                }
            }
        }
        Ok(callee.ret)
    }

    fn expr(&mut self, e: &Expr, spec: bool) -> R<Type> {
        let err = |m: &str| Error::new(e.line, m);
        let want = |cx: &mut Self, x: &Expr, t: Type| -> R<()> {
            if cx.expr(x, spec)? != t {
                return Err(Error::new(x.line, format!("{} erwartet", t.name())));
            }
            Ok(())
        };
        Ok(match &e.kind {
            ExprKind::Int(_) => Type::I64,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Var(n) => {
                let t = self.lookup(n, e.line)?.ty;
                if t == Type::List {
                    return Err(err("eine Liste kann hier nicht als Wert stehen"));
                }
                t
            }
            ExprKind::Neg(a) => {
                want(self, a, Type::I64)?;
                Type::I64
            }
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
                        want(self, b, t)?;
                        Type::Bool
                    }
                    _ => {
                        want(self, a, Type::I64)?;
                        want(self, b, Type::I64)?;
                        if matches!(op, Lt | Le | Gt | Ge) { Type::Bool } else { Type::I64 }
                    }
                }
            }
            ExprKind::Index(n, i) => {
                if self.lookup(n, e.line)?.ty != Type::List {
                    return Err(err("Index nur auf Listen"));
                }
                want(self, i, Type::I64)?;
                Type::I64
            }
            ExprKind::Len(n) => {
                if self.lookup(n, e.line)?.ty != Type::List {
                    return Err(err("len nur auf Listen"));
                }
                Type::I64
            }
            ExprKind::Call(..) => {
                if spec {
                    return Err(err("Verträge dürfen keine Funktionen aufrufen"));
                }
                self.call(e, false)?
            }
            ExprKind::ListLit(_) | ExprKind::Zeros(_) => {
                return Err(err("Liste nur als 'name = [...]' oder 'name = zeros(n)'"))
            }
            ExprKind::All { body, var, lo, hi } => {
                if !spec {
                    return Err(err("all(...) gibt es nur in Verträgen"));
                }
                want(self, lo, Type::I64)?;
                want(self, hi, Type::I64)?;
                if self.vars.contains_key(var) {
                    return Err(err("Name in all(...) ist schon vergeben"));
                }
                self.vars.insert(var.clone(), Var { ty: Type::I64, mutable: false });
                let r = want(self, body, Type::Bool);
                self.vars.remove(var);
                r?;
                Type::Bool
            }
        })
    }
}
