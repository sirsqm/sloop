//! Syntaxbaum. Jeder Ausdruck und jede Anweisung hat eine eindeutige `id`,
//! über die Prüfer und Codegenerator dieselbe Stelle wiederfinden.

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Type {
    I64,
    Bool,
    List,
    Unit,
}

impl Type {
    pub fn name(self) -> &'static str {
        match self {
            Type::I64 => "i64",
            Type::Bool => "bool",
            Type::List => "list[i64]",
            Type::Unit => "()",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub id: usize,
    pub line: usize,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i64),
    Bool(bool),
    Var(String),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Index(String, Box<Expr>),
    Len(String),
    Call(String, Vec<Expr>),
    ListLit(Vec<Expr>),
    Zeros(Box<Expr>),
    /// `all(body for var in range(lo, hi))`, nur in Verträgen.
    All {
        body: Box<Expr>,
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
    },
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub id: usize,
    pub line: usize,
    pub kind: StmtKind,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Assign {
        name: String,
        ann: Option<Type>,
        value: Expr,
    },
    IndexAssign {
        name: String,
        index: Expr,
        value: Expr,
    },
    If {
        cond: Expr,
        then: Vec<Stmt>,
        els: Vec<Stmt>,
    },
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        body: Vec<Stmt>,
    },
    For {
        var: String,
        lo: Expr,
        hi: Expr,
        invariants: Vec<Expr>,
        body: Vec<Stmt>,
    },
    Return(Option<Expr>),
    Assert(Expr),
    Print(Expr),
    Call(Expr),
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub id: usize,
    pub line: usize,
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Type,
    pub uses_io: bool,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Vec<Stmt>,
}
