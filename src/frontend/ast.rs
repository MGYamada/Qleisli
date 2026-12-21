//! Syntax tree for the provisional `.qli` surface grammar.
//!
//! Every span is a half-open UTF-8 byte range in the original source. The
//! parser deliberately records syntax only; an AST is not a type or resource
//! safety certificate.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub const fn cover(self, other: Self) -> Self {
        Self::new(self.start, other.end)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    /// One identifier, or a root-qualified declaration reference. Declaration
    /// and binder positions are parsed as unqualified identifiers only.
    /// An external path retains its leading `@`, including on the first
    /// segment of every expanded import. Its span starts at that marker.
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    /// The leading module header disables only implicit ordinary prelude lookup.
    pub no_implicit_prelude: bool,
    pub uses: Vec<UseDecl>,
    /// Ordinary nominal type declarations, retaining their original source order.
    /// Parsing these does not establish finite-carrier or quantum contracts.
    pub type_decls: Vec<TypeDecl>,
    pub decls: Vec<Decl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDecl {
    pub public: bool,
    pub name: Ident,
    pub kind: TypeDeclKind,
    pub body_span: Span,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDeclKind {
    Enum { variants: Vec<Ident> },
    Record { fields: Vec<RecordField> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordField {
    pub public: bool,
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

impl TypeDecl {
    pub fn member_spans(&self) -> impl Iterator<Item = Span> + '_ {
        let (variants, fields): (&[Ident], &[RecordField]) = match &self.kind {
            TypeDeclKind::Enum { variants } => (variants, &[]),
            TypeDeclKind::Record { fields } => (&[], fields),
        };
        variants
            .iter()
            .map(|v| v.span)
            .chain(fields.iter().map(|f| f.span))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseDecl {
    /// Public imports reexport the original public declaration, not a wrapper.
    pub public: bool,
    /// The final segment is the imported name; preceding segments name its module.
    pub path: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    /// A provisional bounded Nat helper; never an ordinary runtime function.
    Static,
    /// A finite mathematical target, never a callable runtime function.
    Meaning,
    /// A total finite classical expression, reusable ordinarily and in basis maps.
    Classical,
    /// An ordinary body-bearing function with no effect assertion.
    Inferred,
    Isometry,
    Unitary,
    Observe,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    pub public: bool,
    pub kind: FnKind,
    pub name: Ident,
    pub static_params: Vec<StaticParam>,
    pub requires: Vec<Requirement>,
    pub params: Vec<Param>,
    /// Explicit domain of a Meaning arrow; omission means its codomain.
    /// Ordinary functions retain their runtime parameter list instead.
    pub meaning_domain: Option<Type>,
    pub return_type: Type,
    pub body: FnBody,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    /// One typed pattern is one argument. Name/wildcard/product patterns retain
    /// immediate tuple arity; their ownership rules depend on the value's type.
    pub pattern: Pattern,
    /// The original temporary access marker and its source span.
    pub access: Option<(QuantumAccess, Span)>,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeKind {
    Unit,
    Bit,
    Bits(Natural),
    Named(Ident),
    Q(Box<Type>),
    Tuple(Vec<Type>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FnBody {
    Natural(Natural),
    Meaning { permutation: bool, function: Ident },
    MeaningReference { function: Ident },
    MeaningCompose { first: Ident, second: Ident },
    MeaningTensor { left: Ident, right: Ident },
    Basis(BasisExpr),
    Quantum(Block),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// True only when source omitted its tail expression; profile checks decide support.
    pub implicit_result: bool,
    pub statements: Vec<Stmt>,
    pub result: Box<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StmtKind {
    StaticLet {
        name: Ident,
        value: Natural,
    },
    Let {
        pattern: Pattern,
        value: Expr,
    },
    /// Retained only for a typed refusal; never an accepted binding form.
    MutableLet {
        marker: Span,
        pattern: Pattern,
        value: Expr,
    },
    /// Retained only for a typed refusal; never lowered as replacement.
    Assign {
        target: Ident,
        value: Expr,
    },
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Name(Ident),
    Wildcard,
    Tuple(Vec<Pattern>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// A clean scope allocates its auxiliary. A dirty scope takes an explicit
/// existing owner and returns it alongside the data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceScope {
    pub data: Expr,
    pub dirty: Option<Expr>,
    pub logical: Ident,
    pub data_binder: Ident,
    pub scratch_binder: Ident,
    pub body: Block,
}

/// Explicit ordinary constructors retain their original type/member occurrences.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantValue {
    pub type_name: Ident,
    pub variant: Ident,
}

/// Ordinary finite-enum selection retains every written label and branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchExpr<E, A> {
    pub scrutinee: Box<E>,
    pub arms: Vec<MatchArm<A>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm<A> {
    pub label: VariantValue,
    pub body: A,
    pub span: Span,
}

/// Exact source labels only; physical encoding coordinates are not labels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantumLabel {
    Ordinal(u32),
    Variant(VariantValue),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoherentArm {
    Operation(StaticOp),
    Block(Box<Block>),
}

impl CoherentArm {
    pub fn span(&self) -> Span {
        match self {
            Self::Operation(operation) => operation.span,
            Self::Block(block) => block.span,
        }
    }

    pub fn operation(&self) -> Option<&StaticOp> {
        match self {
            Self::Operation(operation) => Some(operation),
            Self::Block(_) => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantumMatchArm {
    pub label: QuantumLabel,
    /// Original operation expression or inline block with its source span.
    pub body: CoherentArm,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantumMatch {
    /// Original keyword token, independent of any enclosing grouping span.
    pub keyword: Span,
    pub selector: Box<Expr>,
    pub target: Box<Expr>,
    /// Written order, independent of canonical enum declaration order.
    pub arms: Vec<QuantumMatchArm>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordValue<E> {
    pub type_name: Ident,
    /// Written evaluation order; declaration order is a separate checked fact.
    pub fields: Vec<ValueField<E>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueField<E> {
    pub name: Ident,
    pub value: E,
    pub span: Span,
}

/// Diagnostic syntax only. Common checking always refuses this expression;
/// neither its parameters nor its body describe an executable callable value.
/// Optional annotations are parsed for bounded syntax only, not type facts;
/// their original bytes remain in the retained source collection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsupportedClosure {
    pub parameters: Vec<Pattern>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Match(Box<MatchExpr<Expr, Block>>),
    Variant(Box<VariantValue>),
    Record(Box<RecordValue<Expr>>),
    Field {
        receiver: Box<Expr>,
        field: Ident,
    },
    /// Retain lexical identities for capture diagnostics, never for lowering.
    UnsupportedClosure(Box<UnsupportedClosure>),
    Workspace(Box<WorkspaceScope>),
    AccessCall {
        callee: Ident,
        static_args: Vec<StaticOp>,
        args: Vec<AccessArgument>,
    },
    ApplyStatic {
        operation: StaticOp,
        input: Box<Expr>,
    },
    ApplyContract {
        implementation: Ident,
        specification: Ident,
        input: Box<Expr>,
    },
    Adjoint {
        operation: StaticOp,
        input: Box<Expr>,
    },
    RepeatStatic {
        count: u16,
        function: Ident,
        input: Box<Expr>,
    },
    QuantumMatch(Box<QuantumMatch>),
    QuantumIf {
        control: Box<Expr>,
        target: Box<Expr>,
        zero: CoherentArm,
        one: CoherentArm,
    },
    Controlled {
        operation: StaticOp,
        args: Vec<Expr>,
    },
    StaticIf {
        predicate: Predicate,
        then_branch: Block,
        else_branch: Block,
    },
    StaticFold {
        /// True for explicit quantum-owner threading; false for ordinary carry.
        quantum: bool,
        index: Ident,
        start: Natural,
        end: Natural,
        carry: Pattern,
        initial: Box<Expr>,
        body: Block,
    },
    Name(Ident),
    Bit(bool),
    Unit,
    Tuple(Vec<Expr>),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
    Call {
        callee: Ident,
        static_args: Vec<StaticOp>,
        args: Vec<Expr>,
    },
    If {
        condition: Box<Expr>,
        then_branch: Block,
        else_branch: Block,
    },
    CoherentLift {
        binder: Pattern,
        input: Box<Expr>,
        basis: BasisExpr,
    },
    WithComputed {
        source: Box<Expr>,
        function: Ident,
        static_args: Vec<StaticOp>,
        binder: Ident,
        body: Block,
    },
    CertifiedComputed {
        source: Box<Expr>,
        function: Ident,
        static_args: Vec<StaticOp>,
        // Keep the expression enum small: the parser bounds nesting, and
        // adding several inline identifiers would inflate every stack frame.
        logical: Box<Ident>,
        data_binder: Box<Ident>,
        ancilla_binder: Box<Ident>,
        body: Block,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantumAccess {
    Excl,
    Ctrl,
}

/// Written actuals in a call containing at least one explicit access.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccessArgument {
    pub value: Expr,
    pub kind: CallArgumentKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallArgumentKind {
    Ordinary,
    Access {
        mode: QuantumAccess,
        /// A static place selector, never a value extraction or a reference.
        selection: Option<AxisSelection>,
    },
}

impl AccessArgument {
    pub fn access(&self) -> Option<QuantumAccess> {
        match self.kind {
            CallArgumentKind::Ordinary => None,
            CallArgumentKind::Access { mode, .. } => Some(mode),
        }
    }

    pub fn selection(&self) -> Option<&AxisSelection> {
        match &self.kind {
            CallArgumentKind::Ordinary => None,
            CallArgumentKind::Access { selection, .. } => selection.as_ref(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AxisSelection {
    Index(Natural),
    Range { start: Natural, end: Natural },
}
impl AxisSelection {
    pub(in crate::frontend) fn naturals(&self) -> impl Iterator<Item = &Natural> {
        let values = match self {
            Self::Index(index) => [Some(index), None],
            Self::Range { start, end } => [Some(start), Some(end)],
        };
        values.into_iter().flatten()
    }
}

/// Borrow original expressions; lexical occurrence identity must survive
/// access adaptation. No copied AST or second resolution table is created.
#[derive(Clone, Copy)]
pub(in crate::frontend) enum RuntimeArguments<'a> {
    Values(&'a [Expr]),
    Accesses(&'a [AccessArgument]),
}

impl<'a> RuntimeArguments<'a> {
    pub(in crate::frontend) fn len(self) -> usize {
        match self {
            Self::Values(args) => args.len(),
            Self::Accesses(args) => args.len(),
        }
    }

    pub(in crate::frontend) fn get(self, index: usize) -> &'a Expr {
        match self {
            Self::Values(args) => &args[index],
            Self::Accesses(args) => &args[index].value,
        }
    }

    pub(in crate::frontend) fn iter(self) -> impl ExactSizeIterator<Item = &'a Expr> {
        (0..self.len()).map(move |index| self.get(index))
    }
    pub(in crate::frontend) fn optional(self, index: usize) -> Option<&'a Expr> {
        (index < self.len()).then(|| self.get(index))
    }
    pub(in crate::frontend) fn first(self) -> Option<&'a Expr> {
        self.optional(0)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Access {
    Apply,
    Adjoint,
    Controlled,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AccessConstraint {
    pub span: Span,
    pub access: Access,
    pub name: Ident,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StaticParam {
    pub name: Ident,
    pub kind: StaticParamKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StaticParamKind {
    Natural,
    Basis,
    Operation {
        basis: Type,
        codomain: Option<Box<Type>>,
        meaning: Option<Ident>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Requirement {
    Access(AccessConstraint),
    Predicate(Predicate),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StaticOp {
    pub kind: StaticOpKind,
    pub span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StaticOpKind {
    Name(Ident),
    Type(Type),
    Bind {
        implementation: Ident,
        meaning: Ident,
    },
    Inverse(Box<StaticOp>),
    Then(Box<StaticOp>, Box<StaticOp>),
    Tensor(Box<StaticOp>, Box<StaticOp>),
    Controlled(Box<StaticOp>),
    Repeat(Count, Box<StaticOp>),
    Natural(Natural),
    Specialize {
        name: Ident,
        arguments: Vec<StaticOp>,
    },
    Conjugate(Box<StaticOp>, Box<StaticOp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasisExpr {
    pub kind: BasisExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BasisExprKind {
    Match(Box<MatchExpr<BasisExpr, BasisExpr>>),
    Variant(Box<VariantValue>),
    Record(Box<RecordValue<BasisExpr>>),
    Field {
        receiver: Box<BasisExpr>,
        field: Ident,
    },
    BitIndex {
        receiver: Box<BasisExpr>,
        index: u32,
        index_span: Span,
    },
    Name(Ident),
    Bit(bool),
    Unit,
    Tuple(Vec<BasisExpr>),
    Call {
        callee: Ident,
        args: Vec<BasisExpr>,
    },
    Not(Box<BasisExpr>),
    Xor(Box<BasisExpr>, Box<BasisExpr>),
    And(Box<BasisExpr>, Box<BasisExpr>),
}

/// Symbolic natural syntax, with a bounded tree depth; not a checked size.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Natural {
    pub kind: NatKind,
    pub span: Span,
    pub depth: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NatKind {
    Call {
        callee: Ident,
        arguments: Vec<Natural>,
    },
    Number(i128),
    Name(String),
    Add(Box<Natural>, Box<Natural>),
    Sub(Box<Natural>, Box<Natural>),
    Mul(Box<Natural>, Box<Natural>),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Predicate {
    pub left: Natural,
    pub comparison: Compare,
    pub right: Natural,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Count {
    Natural(Natural),
    Power(Natural),
}

/// The direct literal named-function repetition profile. This classification
/// does not grant static-provider access or validate the count or target.
pub(crate) fn named_literal_repetition(operation: &StaticOp) -> Option<(&Ident, i128, Span)> {
    let StaticOpKind::Repeat(Count::Natural(count), target) = &operation.kind else {
        return None;
    };
    let (StaticOpKind::Name(name), NatKind::Number(number)) = (&target.kind, &count.kind) else {
        return None;
    };
    Some((name, *number, count.span))
}
