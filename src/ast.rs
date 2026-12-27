//! Syntax tree. Every expression and statement has a unique `id`,
//! which the verifier and code generator use to refer to the same place.

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Elem {
    I64,
    F64,
    Struct(usize),
}

impl Elem {
    pub fn ty(self) -> Type {
        match self {
            Elem::I64 => Type::I64,
            Elem::F64 => Type::F64,
            Elem::Struct(i) => Type::Struct(i),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Type {
    I64,
    F64,
    Bool,
    List(Elem),
    /// Index into `Program::structs`.
    Struct(usize),
    Unit,
}

impl Type {
    pub fn name(self) -> &'static str {
        match self {
            Type::I64 => "i64",
            Type::F64 => "f64",
            Type::Bool => "bool",
            Type::List(Elem::I64) => "list[i64]",
            Type::List(Elem::F64) => "list[f64]",
            Type::List(Elem::Struct(_)) => "list of structs",
            Type::Struct(_) => "struct",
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
    /// `/`, only for f64.
    FDiv,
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
    Float(f64),
    /// `permutation(a, b)`: the same elements, in any order. Only in contracts.
    Permutation(String, String),
    /// `float(i)`
    ToFloat(Box<Expr>),
    Field(Box<Expr>, String),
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
    /// `all(body for var in range(lo, hi))`, only in contracts.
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
        /// Must introduce a new name (element variable of `for x in xs`).
        fresh: bool,
    },
    /// `swap(xs, i, j)`
    Swap {
        name: String,
        i: Expr,
        j: Expr,
    },
    FieldAssign {
        name: String,
        field: String,
        value: Expr,
    },
    IndexAssign {
        name: String,
        /// `name[index].field = value`
        field: Option<String>,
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

#[derive(Clone, Debug)]
pub struct StructDef {
    pub line: usize,
    pub name: String,
    pub fields: Vec<(String, Type)>,
}

pub struct Program {
    pub structs: Vec<StructDef>,
    pub specs: Vec<Function>,
    /// Boolean spec functions, already expanded into the contracts.
    pub predicates: Vec<Function>,
    pub fns: Vec<Function>,
}
