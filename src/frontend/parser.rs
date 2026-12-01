//! One source parser for the provisional finite and sized constructs.
//!
//! Parsing does not resolve names or establish typing, effects, linear use, or
//! quantum validity. Those checks must happen before producing trusted IR.

use std::fmt;
use std::mem::discriminant;

use super::ast::*;
use super::documentation::{DocumentedModule, attach};
use super::lexer::{LexError, Token, TokenKind, lex_documented};

#[cfg(test)]
mod aggregate_tests;
#[cfg(test)]
mod quantum_match_tests;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub span: Span,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at byte {}..{}",
            self.message, self.span.start, self.span.end
        )
    }
}

impl std::error::Error for ParseError {}

impl From<LexError> for ParseError {
    fn from(value: LexError) -> Self {
        Self {
            message: value.message,
            span: value.span,
        }
    }
}

pub fn parse_module(source: &str) -> Result<Module, ParseError> {
    parse_documented_module(source).map(|documented| documented.syntax)
}

/// Parse the same source grammar, retaining descriptive comments separately
/// from the existing AST. Documentation never establishes quantum validity.
pub fn parse_documented_module(source: &str) -> Result<DocumentedModule, ParseError> {
    parse_documented(source, None).map(|(documented, _)| documented)
}

pub(crate) fn parse_bounded_module(source: &str) -> Result<Module, ParseError> {
    parse_documented(source, Some((10_000, 64))).map(|(documented, _)| documented.syntax)
}

/// Parse a complete host-supplied ordinary type description with the source
/// grammar and the same token/depth limits. Trailing syntax is never ignored.
pub(crate) fn parse_closed_basis(source: &str) -> Result<Type, ParseError> {
    if source.len() > 65_536 {
        return Err(ParseError {
            message: "source exceeds 64 KiB limit".into(),
            span: Span::new(0, source.len()),
        });
    }
    let (tokens, _) = super::lexer::lex_documented_bounded(source, 10_000, 64)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        nesting: 0,
        allow_record_literals: true,
        remaining_import_prefix_identifiers: MAX_IMPORT_PREFIX_IDENTIFIERS,
        remaining_import_prefix_bytes: MAX_IMPORT_PREFIX_BYTES,
    };
    let ty = parser.basis_type()?;
    parser.expect(&TokenKind::Eof)?;
    Ok(ty)
}

pub(super) fn parse_documented(
    source: &str,
    limits: Option<(usize, usize)>,
) -> Result<(DocumentedModule, Vec<Token>), ParseError> {
    let (tokens, comments) = if let Some((tokens, comments)) = limits {
        super::lexer::lex_documented_bounded(source, tokens, comments)?
    } else {
        lex_documented(source)?
    };
    let mut parser = Parser {
        tokens,
        pos: 0,
        nesting: 0,
        allow_record_literals: true,
        remaining_import_prefix_identifiers: MAX_IMPORT_PREFIX_IDENTIFIERS,
        remaining_import_prefix_bytes: MAX_IMPORT_PREFIX_BYTES,
    };
    let syntax = parser.module(source.len())?;
    let documented = attach(syntax, &parser.tokens, comments)?;
    Ok((documented, parser.tokens))
}

/// An implementation limit on recursive syntax and left-associated expression ASTs.
const MAX_NESTING: usize = 64;
const MAX_TUPLE_FIELDS: usize = 64;
// Only group-induced prefix copies spend these module-wide budgets. Original
// path tokens remain linear in the input, including long ungrouped imports.
const MAX_IMPORT_PREFIX_IDENTIFIERS: usize = 65_536;
const MAX_IMPORT_PREFIX_BYTES: usize = 1_048_576;

const QIF_FORM: &str = "qif(control, target) { 0 => first, 1 => second }";
const QMATCH_FORM: &str = "qmatch(selector, target) { 0 => first, 1 => second }";
const QFOR_FORM: &str = "qfor static i in 0..count carry owner = input { yield owner; }";

enum ParsedRuntimeArguments {
    Ordinary(Vec<Expr>),
    Access(Vec<AccessArgument>),
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    nesting: usize,
    allow_record_literals: bool,
    remaining_import_prefix_identifiers: usize,
    remaining_import_prefix_bytes: usize,
}

fn misplaced_yield(span: Span) -> ParseError {
    ParseError {
        message: "`yield` must be the final statement of a static fold body. Use the final expression to return a value from a nested block.".into(),
        span,
    }
}

impl Parser {
    fn nested<T>(
        &mut self,
        parse: impl FnOnce(&mut Self) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        if self.nesting >= MAX_NESTING {
            return Err(self.error("syntax nesting exceeds the initial 64-level limit"));
        }
        self.nesting += 1;
        let result = parse(self);
        self.nesting -= 1;
        result
    }

    fn module(&mut self, source_len: usize) -> Result<Module, ParseError> {
        let no_implicit_prelude = self.consume(&TokenKind::Hash).is_some();
        if no_implicit_prelude {
            self.expect(&TokenKind::HeaderBang)?;
            self.expect(&TokenKind::LBracket)?;
            self.expect_word("no_implicit_prelude")?;
            self.expect(&TokenKind::RBracket)?;
        }
        let mut uses = Vec::new();
        let mut type_decls = Vec::new();
        let mut decls = Vec::new();
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::Hash) {
                return Err(self.error(
                    "`#![no_implicit_prelude]` may occur only once before imports and declarations",
                ));
            } else if self.at(&TokenKind::Use)
                || (self.at(&TokenKind::Pub)
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.kind == TokenKind::Use))
            {
                uses.extend(self.use_decl()?);
            } else if self.at(&TokenKind::Enum)
                || self.at(&TokenKind::Struct)
                || (self.at(&TokenKind::Pub)
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| matches!(t.kind, TokenKind::Enum | TokenKind::Struct)))
            {
                type_decls.push(self.type_decl()?);
            } else if self.at(&TokenKind::Pub)
                || self.at(&TokenKind::Classical)
                || self.at(&TokenKind::Static)
                || self.at(&TokenKind::Basis)
                || self.at(&TokenKind::Isometry)
                || self.at(&TokenKind::Unitary)
                || self.at(&TokenKind::Observe)
                || self.at(&TokenKind::Fn)
                || self.at(&TokenKind::Meaning)
            {
                decls.push(self.decl()?);
            } else {
                return Err(
                    self.error("expected `use`, a type declaration or a function declaration")
                );
            }
        }
        Ok(Module {
            no_implicit_prelude,
            uses,
            type_decls,
            decls,
            span: Span::new(0, source_len),
        })
    }

    fn type_decl(&mut self) -> Result<TypeDecl, ParseError> {
        let public = self.consume(&TokenKind::Pub);
        let start = public
            .as_ref()
            .map_or(self.current().span.start, |t| t.span.start);
        let enumeration = self.consume(&TokenKind::Enum).is_some();
        if !enumeration {
            self.expect(&TokenKind::Struct)?;
        }
        let name = self.ident()?;
        let open = self.expect(&TokenKind::LBrace)?;
        let mut variants = Vec::new();
        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            if variants.len() + fields.len() >= MAX_TUPLE_FIELDS {
                return Err(self.error("finite type declaration exceeds 64 members"));
            }
            if enumeration {
                variants.push(self.ident()?);
            } else {
                let public = self.consume(&TokenKind::Pub);
                let name = self.ident()?;
                let start = public.as_ref().map_or(name.span.start, |t| t.span.start);
                self.expect(&TokenKind::Colon)?;
                let ty = self.ty()?;
                let span = Span::new(start, ty.span.end);
                fields.push(RecordField {
                    public: public.is_some(),
                    name,
                    ty,
                    span,
                });
            }
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let close = self.expect(&TokenKind::RBrace)?;
        Ok(TypeDecl {
            public: public.is_some(),
            name,
            kind: if enumeration {
                TypeDeclKind::Enum { variants }
            } else {
                TypeDeclKind::Record { fields }
            },
            body_span: open.span.cover(close.span),
            span: Span::new(start, close.span.end),
        })
    }

    fn use_decl(&mut self) -> Result<Vec<UseDecl>, ParseError> {
        let public = self.consume(&TokenKind::Pub);
        let start = public
            .as_ref()
            .map_or(self.current().span.start, |t| t.span.start);
        self.expect(&TokenKind::Use)?;
        let paths = self.use_tree(&[])?;
        let end = self.expect(&TokenKind::Semicolon)?.span.end;
        Ok(paths
            .into_iter()
            .map(|path| UseDecl {
                public: public.is_some(),
                path,
                span: Span::new(start, end),
            })
            .collect())
    }

    // Grouping expands to the existing leaf AST, without changing resolution.
    fn use_tree(&mut self, prefix: &[Ident]) -> Result<Vec<Vec<Ident>>, ParseError> {
        if self.at(&TokenKind::LBrace) {
            return self.nested(|parser| {
                parser.bump();
                if parser.at(&TokenKind::RBrace) {
                    return Err(parser.error("import groups must contain at least one name"));
                }
                let mut paths = Vec::new();
                loop {
                    paths.extend(parser.use_tree(prefix)?);
                    if parser.consume(&TokenKind::Comma).is_none() || parser.at(&TokenKind::RBrace)
                    {
                        break;
                    }
                }
                parser.expect(&TokenKind::RBrace)?;
                Ok(paths)
            });
        }
        let mut path = self.clone_import_prefix(prefix)?;
        loop {
            // Declaration keywords are admitted only in the std module position.
            let name = if path.len() == 1
                && path[0].text == "std"
                && matches!(
                    self.current().kind,
                    TokenKind::Basis | TokenKind::Observe | TokenKind::Classical
                ) {
                let token = self.bump();
                Ident {
                    text: match token.kind {
                        TokenKind::Basis => "basis",
                        TokenKind::Observe => "observe",
                        TokenKind::Classical => "classical",
                        _ => unreachable!("matched std module keyword"),
                    }
                    .into(),
                    span: token.span,
                }
            } else {
                self.ident()?
            };
            path.push(name);
            if self.consume(&TokenKind::DoubleColon).is_none() {
                return if path.len() < 2 {
                    Err(self.error("imports require a module path and a name"))
                } else {
                    Ok(vec![path])
                };
            }
            if self.at(&TokenKind::LBrace) {
                return self.use_tree(&path);
            }
        }
    }

    fn clone_import_prefix(&mut self, prefix: &[Ident]) -> Result<Vec<Ident>, ParseError> {
        let identifiers = self
            .remaining_import_prefix_identifiers
            .checked_sub(prefix.len())
            .ok_or_else(|| {
                self.error("grouped import expansion exceeds the 65536 copied identifiers limit")
            })?;
        let bytes = prefix
            .iter()
            .try_fold(self.remaining_import_prefix_bytes, |remaining, name| {
                remaining.checked_sub(name.text.len())
            })
            .ok_or_else(|| {
                self.error("grouped import expansion exceeds the 1048576 copied name bytes limit")
            })?;
        self.remaining_import_prefix_identifiers = identifiers;
        self.remaining_import_prefix_bytes = bytes;
        Ok(prefix.to_vec())
    }

    fn decl(&mut self) -> Result<Decl, ParseError> {
        let pub_token = self.consume(&TokenKind::Pub);
        let public = pub_token.is_some();
        let start = pub_token.map_or_else(|| self.current().span.start, |token| token.span.start);
        if self.consume(&TokenKind::Meaning).is_some() {
            let name = self.ident()?;
            self.expect(&TokenKind::Colon)?;
            let first_type = self.basis_type()?;
            let (meaning_domain, return_type) = if self.consume(&TokenKind::Arrow).is_some() {
                (Some(first_type), self.basis_type()?)
            } else {
                (None, first_type)
            };
            self.expect(&TokenKind::Equals)?;
            let body = if self.word("reference") {
                self.bump();
                self.expect(&TokenKind::LParen)?;
                let function = self.reference_name()?;
                self.expect(&TokenKind::RParen)?;
                FnBody::MeaningReference { function }
            } else if self.word("compose") || self.word("tensor") {
                let tensor = self.word("tensor");
                self.bump();
                self.expect(&TokenKind::LParen)?;
                let first = self.reference_name()?;
                self.expect(&TokenKind::Comma)?;
                let second = self.reference_name()?;
                self.expect(&TokenKind::RParen)?;
                if tensor {
                    FnBody::MeaningTensor {
                        left: first,
                        right: second,
                    }
                } else {
                    FnBody::MeaningCompose { first, second }
                }
            } else {
                let permutation = if self.consume(&TokenKind::PermutationBy).is_some() {
                    true
                } else {
                    self.expect(&TokenKind::PhaseBy)?;
                    false
                };
                self.expect(&TokenKind::LParen)?;
                let function = self.reference_name()?;
                self.expect(&TokenKind::RParen)?;
                FnBody::Meaning {
                    permutation,
                    function,
                }
            };
            let end = self.expect(&TokenKind::Semicolon)?.span.end;
            return Ok(Decl {
                public,
                kind: FnKind::Meaning,
                name,
                static_params: vec![],
                requires: vec![],
                params: vec![],
                meaning_domain,
                return_type,
                body,
                span: Span::new(start, end),
            });
        }
        if self.at(&TokenKind::Basis) {
            return Err(self.error("`basis fn` was replaced by `classical fn` in Qleisli 0.3.0; `basis q as pattern { expression }` remains the coherent basis construct"));
        }
        let kind = if self.consume(&TokenKind::Static).is_some() {
            FnKind::Static
        } else if self.consume(&TokenKind::Classical).is_some() {
            FnKind::Classical
        } else if self.consume(&TokenKind::Isometry).is_some() {
            FnKind::Isometry
        } else if self.consume(&TokenKind::Unitary).is_some() {
            FnKind::Unitary
        } else if self.consume(&TokenKind::Observe).is_some() {
            FnKind::Observe
        } else if self.at(&TokenKind::Fn) {
            FnKind::Inferred
        } else {
            return Err(self.error(
                "expected `fn`, `classical fn`, `isometry`, `unitary`, `observe`, or `meaning` after `pub`",
            ));
        };
        self.expect(&TokenKind::Fn)?;
        let name = self.ident()?;
        let mut static_params = Vec::new();
        if self.consume(&TokenKind::LBracket).is_some() {
            loop {
                // Compile-time parameter markers are contextual: ordinary
                // functions and locals named `const` remain ordinary names.
                if self.word("const") {
                    self.bump();
                } else if self.at(&TokenKind::Static) {
                    return Err(self.error(
                        "compile-time parameter headers use `const`; replace `static` with `const`",
                    ));
                } else {
                    return Err(self.error("expected `const` before compile-time parameter"));
                }
                // The sized profile historically permits type words as Nat
                // names. Keep this contextual: operation/runtime identifiers
                // still use the ordinary reserved-word rules.
                let natural = self.tokens.get(self.pos + 2).is_some_and(
                    |token| matches!(&token.kind, TokenKind::Ident(name) if name == "Nat"),
                );
                let name = if natural {
                    self.natural_ident()?
                } else {
                    self.ident()?
                };
                self.expect(&TokenKind::Colon)?;
                let formal_kind = if self.word("Nat") {
                    self.bump();
                    StaticParamKind::Natural
                } else if self.word("Basis") {
                    self.bump();
                    StaticParamKind::Basis
                } else {
                    self.expect(&TokenKind::Op)?;
                    self.expect(&TokenKind::LAngle)?;
                    let basis = self.basis_type()?;
                    let codomain = if self.consume(&TokenKind::Arrow).is_some() {
                        Some(Box::new(self.basis_type()?))
                    } else {
                        None
                    };
                    let meaning = if self.consume(&TokenKind::Comma).is_some() {
                        Some(self.reference_name()?)
                    } else {
                        None
                    };
                    self.expect(&TokenKind::RAngle)?;
                    StaticParamKind::Operation {
                        basis,
                        codomain,
                        meaning,
                    }
                };
                if kind == FnKind::Classical && !matches!(formal_kind, StaticParamKind::Natural) {
                    return Err(ParseError {
                        message:
                            "classical functions cannot have Basis or Op compile-time parameters"
                                .into(),
                        span: name.span,
                    });
                }
                static_params.push(StaticParam {
                    name,
                    kind: formal_kind,
                });
                if self.consume(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket)?;
        }
        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        if !self.at(&TokenKind::RParen) {
            loop {
                let pattern = self.pattern()?;
                self.expect(&TokenKind::Colon)?;
                let access = match (
                    &self.current().kind,
                    self.tokens.get(self.pos + 1).map(|token| &token.kind),
                ) {
                    (TokenKind::Ident(word), Some(TokenKind::Q)) if word == "excl" => {
                        Some((QuantumAccess::Excl, self.bump().span))
                    }
                    (TokenKind::Ident(word), Some(TokenKind::Q)) if word == "ctrl" => {
                        Some((QuantumAccess::Ctrl, self.bump().span))
                    }
                    _ => None,
                };
                if let Some((_, marker)) = access {
                    if matches!(kind, FnKind::Static | FnKind::Classical) {
                        return Err(ParseError {
                            message: "quantum access parameters require a runtime function".into(),
                            span: marker,
                        });
                    }
                    if !matches!(pattern.kind, PatternKind::Name(_)) {
                        return Err(ParseError {
                            message: "quantum access parameters require one named owner".into(),
                            span: pattern.span,
                        });
                    }
                }
                let ty = if kind == FnKind::Classical {
                    self.classical_signature_type()?
                } else {
                    self.ty()?
                };
                let span = Span::new(pattern.span.start, ty.span.end);
                params.push(Param {
                    pattern,
                    access,
                    ty,
                    span,
                });
                if self.consume(&TokenKind::Comma).is_none() || self.at(&TokenKind::RParen) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::RParen)?;
        self.expect(&TokenKind::Arrow)?;
        let return_type = if kind == FnKind::Static {
            let name = self.ident()?;
            if name.text != "Nat" {
                return Err(self.error("a bounded static helper must return Nat"));
            }
            Type {
                span: name.span,
                kind: TypeKind::Named(name),
            }
        } else if kind == FnKind::Classical {
            self.classical_signature_type()?
        } else {
            self.ty()?
        };
        let mut requires = Vec::new();
        if let Some(requires_token) = self.consume(&TokenKind::Requires) {
            if kind == FnKind::Classical && static_params.is_empty() {
                return Err(ParseError {
                    message: "classical functions cannot have requires clauses".into(),
                    span: requires_token.span,
                });
            }
            loop {
                if matches!(
                    self.current().kind,
                    TokenKind::ApplyAccess | TokenKind::AdjointAccess | TokenKind::ControlledAccess
                ) {
                    let (old, current) = match self.current().kind {
                        TokenKind::ApplyAccess => ("Apply", "Applicable"),
                        TokenKind::AdjointAccess => ("Adjoint", "Adjointable"),
                        _ => ("Controlled", "Controllable"),
                    };
                    return Err(self.error(&format!("`{old}(U)` is retired; use `{current}(U)`")));
                }
                if (self.word("Applicable")
                    || self.word("Adjointable")
                    || self.word("Controllable"))
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|token| token.kind == TokenKind::LParen)
                {
                    let access_span = self.current().span;
                    let access = if self.word("Applicable") {
                        Access::Apply
                    } else if self.word("Adjointable") {
                        Access::Adjoint
                    } else {
                        Access::Controlled
                    };
                    self.bump();
                    self.expect(&TokenKind::LParen)?;
                    let name = self.ident()?;
                    self.expect(&TokenKind::RParen)?;
                    requires.push(Requirement::Access(AccessConstraint {
                        access,
                        name,
                        span: access_span,
                    }));
                } else {
                    requires.push(Requirement::Predicate(self.predicate()?));
                }
                if self.consume(&TokenKind::Comma).is_none() {
                    break;
                }
            }
        }
        let (body, end) = if kind == FnKind::Static {
            self.expect(&TokenKind::LBrace)?;
            let value = self.natural()?;
            let end = self.expect(&TokenKind::RBrace)?.span.end;
            (FnBody::Natural(value), end)
        } else if kind == FnKind::Classical {
            let (basis, block_span) = self.basis_block()?;
            (FnBody::Basis(basis), block_span.end)
        } else {
            let block = self.block()?;
            let end = block.span.end;
            (FnBody::Quantum(block), end)
        };
        Ok(Decl {
            public,
            kind,
            name,
            static_params,
            requires,
            params,
            meaning_domain: None,
            return_type,
            body,
            span: Span::new(start, end),
        })
    }

    fn ty(&mut self) -> Result<Type, ParseError> {
        let ty = self.nested(Self::ty_inner)?;
        Self::type_depth(&ty)?;
        Ok(ty)
    }

    fn static_op(&mut self) -> Result<StaticOp, ParseError> {
        self.nested(Self::static_op_inner)
    }

    fn repetition_count(&mut self) -> Result<Count, ParseError> {
        let natural = self.natural()?;
        if self.consume(&TokenKind::Caret).is_some() {
            if !matches!(natural.kind, NatKind::Number(2)) {
                return Err(ParseError {
                    message: "only 2^e repetition counts are supported".into(),
                    span: natural.span,
                });
            }
            Ok(Count::Power(self.natural_atom()?))
        } else {
            Ok(Count::Natural(natural))
        }
    }

    fn static_op_inner(&mut self) -> Result<StaticOp, ParseError> {
        let start = self.current().span;
        if self.at(&TokenKind::RepeatOp)
            || self.at(&TokenKind::InverseOp)
            || self.at(&TokenKind::ControlledOp)
        {
            return Err(self.retired_operation_syntax());
        }
        if self.at(&TokenKind::Adjoint)
            || (self.word("controlled")
                && self
                    .tokens
                    .get(self.pos + 1)
                    .is_some_and(|token| token.kind == TokenKind::LParen))
        {
            let adjoint = self.at(&TokenKind::Adjoint);
            self.bump();
            self.expect(&TokenKind::LParen)?;
            let child = Box::new(self.static_op()?);
            let end = self.expect(&TokenKind::RParen)?.span;
            return Ok(StaticOp {
                kind: if adjoint {
                    StaticOpKind::Inverse(child)
                } else {
                    StaticOpKind::Controlled(child)
                },
                span: start.cover(end),
            });
        }
        if self.word("power")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| t.kind == TokenKind::LParen)
        {
            self.bump();
            self.expect(&TokenKind::LParen)?;
            let operation = self.static_op()?;
            self.expect(&TokenKind::Comma)?;
            let count = self.repetition_count()?;
            let end = self.expect(&TokenKind::RParen)?.span;
            return Ok(StaticOp {
                kind: StaticOpKind::Repeat(count, Box::new(operation)),
                span: start.cover(end),
            });
        }
        // Type descriptions are contextual static arguments. An ordinary call
        // named `type` remains an ordinary call; no expression becomes a type.
        if self.word("type")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| t.kind == TokenKind::LParen)
        {
            self.bump();
            self.expect(&TokenKind::LParen)?;
            let ty = self.basis_type()?;
            let end = self.expect(&TokenKind::RParen)?.span;
            return Ok(StaticOp {
                kind: StaticOpKind::Type(ty),
                span: start.cover(end),
            });
        }
        if Self::natural_name(&self.current().kind).is_some()
            || matches!(
                self.current().kind,
                TokenKind::Zero | TokenKind::One | TokenKind::Natural(_) | TokenKind::LParen
            )
        {
            let natural = self.natural()?;
            let kind = if self.consume(&TokenKind::LBracket).is_some() {
                let NatKind::Name(text) = natural.kind else {
                    return Err(self.error("only a function can have static arguments"));
                };
                let name = Ident {
                    text,
                    span: natural.span,
                };
                StaticOpKind::Specialize {
                    name,
                    arguments: self.static_arguments()?,
                }
            } else if let NatKind::Name(text) = natural.kind {
                StaticOpKind::Name(Ident {
                    text,
                    span: natural.span,
                })
            } else {
                StaticOpKind::Natural(natural)
            };
            return Ok(StaticOp {
                span: start.cover(self.tokens[self.pos - 1].span),
                kind,
            });
        }
        if !matches!(
            self.current().kind,
            TokenKind::BindOp | TokenKind::ThenOp | TokenKind::TensorOp | TokenKind::ConjugateOp
        ) {
            return Err(self.error("expected a static operation description"));
        }
        let constructor = self.bump();
        self.expect(&TokenKind::LParen)?;
        let kind = match constructor.kind {
            TokenKind::BindOp => {
                let implementation = self.reference_name()?;
                self.expect(&TokenKind::Comma)?;
                StaticOpKind::Bind {
                    implementation,
                    meaning: self.reference_name()?,
                }
            }
            TokenKind::ThenOp | TokenKind::TensorOp | TokenKind::ConjugateOp => {
                let a = Box::new(self.static_op()?);
                self.expect(&TokenKind::Comma)?;
                let b = Box::new(self.static_op()?);
                match constructor.kind {
                    TokenKind::ThenOp => StaticOpKind::Then(a, b),
                    TokenKind::TensorOp => StaticOpKind::Tensor(a, b),
                    _ => StaticOpKind::Conjugate(a, b),
                }
            }
            _ => return Err(self.error("expected a static operation description")),
        };
        let end = self.expect(&TokenKind::RParen)?.span;
        Ok(StaticOp {
            kind,
            span: start.cover(end),
        })
    }

    fn word(&self, word: &str) -> bool {
        matches!(&self.current().kind, TokenKind::Ident(name) if name == word)
    }

    fn expect_word(&mut self, word: &str) -> Result<Ident, ParseError> {
        if self.word(word) {
            self.ident()
        } else {
            Err(self.error(&format!("expected `{word}`")))
        }
    }

    fn static_arguments(&mut self) -> Result<Vec<StaticOp>, ParseError> {
        let mut arguments = Vec::new();
        if self.at(&TokenKind::RBracket) {
            self.bump();
            return Ok(arguments);
        }
        loop {
            arguments.push(self.static_op()?);
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(&TokenKind::RBracket)?;
        Ok(arguments)
    }

    fn natural_node(kind: NatKind, span: Span) -> Result<Natural, ParseError> {
        let depth = match &kind {
            NatKind::Call { arguments, .. } => {
                1 + arguments.iter().map(|n| n.depth).max().unwrap_or(0)
            }
            NatKind::Number(_) | NatKind::Name(_) => 1,
            NatKind::Add(a, b) | NatKind::Sub(a, b) | NatKind::Mul(a, b) => {
                1 + a.depth.max(b.depth)
            }
        };
        if depth > 128 {
            return Err(ParseError {
                message: "natural expression depth exceeds 128 limit".into(),
                span,
            });
        }
        Ok(Natural { kind, span, depth })
    }

    fn natural(&mut self) -> Result<Natural, ParseError> {
        let mut left = self.natural_factor()?;
        while self.at(&TokenKind::Plus) || self.at(&TokenKind::Minus) {
            let sub = self.bump().kind == TokenKind::Minus;
            let right = self.natural_factor()?;
            let span = left.span.cover(right.span);
            left = Self::natural_node(
                if sub {
                    NatKind::Sub(Box::new(left), Box::new(right))
                } else {
                    NatKind::Add(Box::new(left), Box::new(right))
                },
                span,
            )?;
        }
        Ok(left)
    }

    fn natural_factor(&mut self) -> Result<Natural, ParseError> {
        let mut left = self.natural_atom()?;
        while self.consume(&TokenKind::Star).is_some() {
            let right = self.natural_atom()?;
            let span = left.span.cover(right.span);
            left = Self::natural_node(NatKind::Mul(Box::new(left), Box::new(right)), span)?;
        }
        Ok(left)
    }

    fn natural_atom(&mut self) -> Result<Natural, ParseError> {
        self.nested(|parser| {
            let token = parser.current().clone();
            if parser.consume(&TokenKind::LParen).is_some() {
                let mut natural = parser.natural()?;
                let close = parser.expect(&TokenKind::RParen)?;
                natural.span = token.span.cover(close.span);
                Ok(natural)
            } else {
                let kind = match &token.kind {
                    TokenKind::Zero => NatKind::Number(0),
                    TokenKind::One => NatKind::Number(1),
                    TokenKind::Natural(digits) => {
                        if digits.starts_with('0') {
                            return Err(parser.error("natural literal has a leading zero"));
                        }
                        NatKind::Number(
                            digits
                                .parse()
                                .map_err(|_| parser.error("natural literal exceeds i128 limit"))?,
                        )
                    }
                    kind => match Self::natural_name(kind) {
                        Some(name) => NatKind::Name(name.to_owned()),
                        None => return Err(parser.error("expected a static natural expression")),
                    },
                };
                parser.bump();
                let (kind, name_span) = if let NatKind::Name(name) = kind {
                    let reference = parser.reference_tail(Ident {
                        text: name,
                        span: token.span,
                    })?;
                    (NatKind::Name(reference.text), reference.span)
                } else {
                    (kind, token.span)
                };
                if let NatKind::Name(ref name) = kind {
                    // f[n] without () remains an operation specialization.
                    let call = if parser.at(&TokenKind::LBracket) {
                        let mut nesting = 0usize;
                        let mut close = None;
                        for (i, t) in parser.tokens.iter().enumerate().skip(parser.pos) {
                            match t.kind {
                                TokenKind::LBracket => nesting += 1,
                                TokenKind::RBracket => {
                                    nesting -= 1;
                                    if nesting == 0 {
                                        close = Some(i);
                                        break;
                                    }
                                }
                                _ => {}
                            }
                        }
                        close.is_some_and(|i| {
                            parser
                                .tokens
                                .get(i + 1)
                                .is_some_and(|t| t.kind == TokenKind::LParen)
                        })
                    } else {
                        parser.at(&TokenKind::LParen)
                    };
                    if call {
                        let callee = Ident {
                            text: name.clone(),
                            span: name_span,
                        };
                        let mut arguments = Vec::new();
                        if parser.consume(&TokenKind::LBracket).is_some() {
                            if !parser.at(&TokenKind::RBracket) {
                                loop {
                                    arguments.push(parser.natural()?);
                                    if parser.consume(&TokenKind::Comma).is_none() {
                                        break;
                                    }
                                }
                            }
                            parser.expect(&TokenKind::RBracket)?;
                        }
                        parser.expect(&TokenKind::LParen)?;
                        let end = parser.expect(&TokenKind::RParen)?.span;
                        return Self::natural_node(
                            NatKind::Call { callee, arguments },
                            token.span.cover(end),
                        );
                    }
                }
                Self::natural_node(kind, name_span)
            }
        })
    }

    fn predicate(&mut self) -> Result<Predicate, ParseError> {
        let left = self.natural()?;
        let comparison = match self.current().kind {
            TokenKind::EqualEqual => Compare::Eq,
            TokenKind::NotEqual => Compare::Ne,
            TokenKind::LAngle => Compare::Lt,
            TokenKind::LessEqual => Compare::Le,
            TokenKind::RAngle => Compare::Gt,
            TokenKind::GreaterEqual => Compare::Ge,
            _ => return Err(self.error("expected static comparison")),
        };
        self.bump();
        Ok(Predicate {
            left,
            comparison,
            right: self.natural()?,
        })
    }

    // Two-stage operation syntax is contextual. Single-stage ordinary calls
    // and declarations with these names retain normal name resolution.
    fn transformed_application(&self, name: &str) -> bool {
        (self.word(name) || name == "adjoint" && self.at(&TokenKind::Adjoint))
            && self.after_parenthesized_arguments() == Some(&TokenKind::LParen)
    }

    fn after_parenthesized_arguments(&self) -> Option<&TokenKind> {
        if self.tokens.get(self.pos + 1)?.kind != TokenKind::LParen {
            return None;
        }
        let mut depth = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(self.pos + 1) {
            match token.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return self.tokens.get(index + 1).map(|token| &token.kind);
                    }
                }
                TokenKind::Eof => break,
                _ => {}
            }
        }
        None
    }

    fn ty_inner(&mut self) -> Result<Type, ParseError> {
        if self.word("CBits") || self.current().kind == TokenKind::CBit {
            return Err(self.error("CBit/CBits types were removed; use Bit/Bits<n>"));
        }
        if self.word("Bits") {
            let token = self.bump();
            self.expect(&TokenKind::LAngle)?;
            let size = self.natural()?;
            let end = self.expect(&TokenKind::RAngle)?;
            return Ok(Type {
                kind: TypeKind::Bits(size),
                span: token.span.cover(end.span),
            });
        }

        if let Some(token) = self.consume(&TokenKind::Unit) {
            return Ok(Type {
                kind: TypeKind::Unit,
                span: token.span,
            });
        }
        if let Some(token) = self.consume(&TokenKind::Bit) {
            return Ok(Type {
                kind: TypeKind::Bit,
                span: token.span,
            });
        }
        if let Some(open) = self.consume(&TokenKind::Q) {
            self.expect(&TokenKind::LAngle)?;
            let inner = self.basis_type()?;
            let close = self.expect(&TokenKind::RAngle)?;
            return Ok(Type {
                kind: TypeKind::Q(Box::new(inner)),
                span: open.span.cover(close.span),
            });
        }
        if matches!(self.current().kind, TokenKind::Ident(_)) {
            let name = self.reference_name()?;
            return Ok(Type {
                span: name.span,
                kind: TypeKind::Named(name),
            });
        }
        self.tuple_type(false)
    }

    fn classical_signature_type(&mut self) -> Result<Type, ParseError> {
        fn first_owner(ty: &Type) -> Option<Span> {
            match &ty.kind {
                TypeKind::Q(_) => Some(ty.span),
                TypeKind::Tuple(fields) => fields.iter().find_map(first_owner),
                TypeKind::Unit | TypeKind::Bit | TypeKind::Bits(_) | TypeKind::Named(_) => None,
            }
        }

        // Parse a complete type first so the diagnostic can highlight the
        // entire quantum owner, including a type nested in a tuple.
        let ty = self.ty()?;
        if let Some(span) = first_owner(&ty) {
            return Err(ParseError {
                span,
                message: "a `classical fn` cannot take or return quantum owners. Use `unitary fn`, `isometry fn`, or `observe fn`."
                    .into(),
            });
        }
        Ok(ty)
    }

    fn basis_type(&mut self) -> Result<Type, ParseError> {
        let ty = self.nested(Self::basis_type_inner)?;
        Self::type_depth(&ty)?;
        Ok(ty)
    }

    fn basis_type_inner(&mut self) -> Result<Type, ParseError> {
        if self.word("CBits") || self.current().kind == TokenKind::CBit {
            return Err(self.error("CBit/CBits types were removed; use Bit/Bits<n>"));
        }
        if self.word("Bits") {
            let token = self.bump();
            self.expect(&TokenKind::LAngle)?;
            let size = self.natural()?;
            let end = self.expect(&TokenKind::RAngle)?;
            return Ok(Type {
                kind: TypeKind::Bits(size),
                span: token.span.cover(end.span),
            });
        }

        if let Some(token) = self.consume(&TokenKind::Unit) {
            return Ok(Type {
                kind: TypeKind::Unit,
                span: token.span,
            });
        }
        if let Some(token) = self.consume(&TokenKind::Bit) {
            return Ok(Type {
                kind: TypeKind::Bit,
                span: token.span,
            });
        }
        if matches!(self.current().kind, TokenKind::Ident(_)) {
            let name = self.reference_name()?;
            return Ok(Type {
                span: name.span,
                kind: TypeKind::Named(name),
            });
        }
        self.tuple_type(true)
    }

    fn tuple_type(&mut self, basis_only: bool) -> Result<Type, ParseError> {
        let open = self.expect(&TokenKind::LParen)?;
        if let Some(close) = self.consume(&TokenKind::RParen) {
            return Err(ParseError {
                span: open.span.cover(close.span),
                message: "empty tuple type spelling was removed; use Unit (the value remains ())"
                    .into(),
            });
        }
        let mut fields = vec![if basis_only {
            self.basis_type()?
        } else {
            self.ty()?
        }];
        self.expect(&TokenKind::Comma)?;
        loop {
            fields.push(if basis_only {
                self.basis_type()?
            } else {
                self.ty()?
            });
            self.tuple_arity(fields.len())?;
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let close = self.expect(&TokenKind::RParen)?;
        let ty = Type {
            kind: TypeKind::Tuple(fields),
            span: open.span.cover(close.span),
        };
        Self::type_depth(&ty)?;
        Ok(ty)
    }

    fn tuple_arity(&self, fields: usize) -> Result<(), ParseError> {
        if fields > MAX_TUPLE_FIELDS {
            return Err(self.error("tuple exceeds the initial 64-field limit"));
        }
        Ok(())
    }

    fn type_depth(ty: &Type) -> Result<(), ParseError> {
        let mut pending = vec![(ty, 1)];
        while let Some((node, depth)) = pending.pop() {
            if depth > MAX_NESTING {
                return Err(ParseError {
                    message: "type AST exceeds the initial 64-level limit".into(),
                    span: node.span,
                });
            }
            match &node.kind {
                TypeKind::Tuple(fields) => {
                    pending.extend(fields.iter().map(|field| (field, depth + 1)))
                }
                TypeKind::Q(inner) => pending.push((inner, depth + 1)),
                _ => {}
            }
        }
        Ok(())
    }

    fn basis_block(&mut self) -> Result<(BasisExpr, Span), ParseError> {
        let open = self.expect(&TokenKind::LBrace)?;
        let expr = self.basis_expr()?;
        let close = self.expect(&TokenKind::RBrace)?;
        Ok((expr, open.span.cover(close.span)))
    }

    fn block(&mut self) -> Result<Block, ParseError> {
        self.block_mode(false)
    }

    fn block_mode(&mut self, fold: bool) -> Result<Block, ParseError> {
        let open = self.expect(&TokenKind::LBrace)?;
        self.nested(|parser| parser.block_contents_inner(open.span.start, fold))
    }

    fn block_contents(&mut self, start: usize) -> Result<Block, ParseError> {
        self.nested(|parser| parser.block_contents_inner(start, false))
    }

    fn block_contents_inner(&mut self, start: usize, fold: bool) -> Result<Block, ParseError> {
        let mut statements = Vec::new();
        loop {
            if self.at(&TokenKind::RBrace) {
                if fold {
                    return Err(self.error("static fold requires yield"));
                }
                let close = self.bump();
                return Ok(Block {
                    implicit_result: true,
                    statements,
                    result: Box::new(Expr {
                        kind: ExprKind::Unit,
                        span: close.span,
                    }),
                    span: Span::new(start, close.span.end),
                });
            }
            if let Some(static_token) = self.consume(&TokenKind::Static) {
                self.expect(&TokenKind::Let)?;
                let name = self.ident()?;
                self.expect(&TokenKind::Equals)?;
                let value = self.natural()?;
                let end = self.expect(&TokenKind::Semicolon)?.span.end;
                statements.push(Stmt {
                    kind: StmtKind::StaticLet { name, value },
                    span: Span::new(static_token.span.start, end),
                });
                continue;
            }
            if let Some(let_token) = self.consume(&TokenKind::Let) {
                // Keep `let mut = ...` as an ordinary contextual name. The
                // marker is retained for typed rejection, not accepted mutation.
                let mutable = (self.word("mut")
                    && matches!(
                        self.tokens.get(self.pos + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ))
                .then(|| self.bump().span);
                let pattern = self.pattern()?;
                self.expect(&TokenKind::Equals)?;
                let value = self.expr()?;
                let end = self.expect(&TokenKind::Semicolon)?.span.end;
                statements.push(Stmt {
                    kind: match mutable {
                        Some(marker) => StmtKind::MutableLet {
                            marker,
                            pattern,
                            value,
                        },
                        None => StmtKind::Let { pattern, value },
                    },
                    span: Span::new(let_token.span.start, end),
                });
                continue;
            }
            let yield_token = (fold && self.word("yield")).then(|| self.bump());
            let yielded = yield_token.is_some();
            let empty_yield = yielded && self.at(&TokenKind::RBrace);
            let expr = if empty_yield {
                Expr {
                    kind: ExprKind::Unit,
                    span: self.current().span,
                }
            } else {
                self.expr()?
            };
            if let Some(error) = self.invented_quantum_statement(&expr) {
                return Err(error);
            }
            if !yielded && self.consume(&TokenKind::Equals).is_some() {
                let ExprKind::Name(target) = expr.kind else {
                    return Err(ParseError {
                        message:
                            "place assignment is unsupported; use explicit consuming let rebinding"
                                .into(),
                        span: expr.span,
                    });
                };
                let value = self.expr()?;
                let end = self.expect(&TokenKind::Semicolon)?.span.end;
                statements.push(Stmt {
                    span: Span::new(target.span.start, end),
                    kind: StmtKind::Assign { target, value },
                });
                continue;
            }
            if let Some(yield_token) = yield_token {
                self.consume(&TokenKind::Semicolon);
                let close = self
                    .expect(&TokenKind::RBrace)
                    .map_err(|_| misplaced_yield(yield_token.span))?;
                return Ok(Block {
                    implicit_result: empty_yield,
                    statements,
                    result: Box::new(expr),
                    span: Span::new(start, close.span.end),
                });
            }
            if let Some(semicolon) = self.consume(&TokenKind::Semicolon) {
                statements.push(Stmt {
                    span: expr.span.cover(semicolon.span),
                    kind: StmtKind::Expr(expr),
                });
                continue;
            }
            if fold {
                return Err(ParseError {
                    message: "static fold requires yield".into(),
                    span: expr.span,
                });
            }
            if !self.at(&TokenKind::RBrace)
                && matches!(&expr.kind, ExprKind::Name(name)
                    if name.text == "yield" && name.span == expr.span)
            {
                return Err(misplaced_yield(expr.span));
            }
            let close = self.expect(&TokenKind::RBrace)?;
            return Ok(Block {
                implicit_result: false,
                statements,
                result: Box::new(expr),
                span: Span::new(start, close.span.end),
            });
        }
    }

    fn invented_quantum_statement(&self, expression: &Expr) -> Option<ParseError> {
        // Adjacent bare names cannot complete a valid block expression. Keep
        // these spellings available as ordinary names, including call targets.
        let ExprKind::Name(name) = &expression.kind else {
            return None;
        };
        if expression.span != name.span || !matches!(self.current().kind, TokenKind::Ident(_)) {
            return None;
        }
        let guidance = match name.text.as_str() {
            "qlet" => {
                "Use an ordinary binding such as `let owner = value;`. A `Q<A>` value carries quantum ownership."
            }
            "qreturn" => {
                "Use the final expression of the block to return a value. The same syntax returns a `Q<A>` owner."
            }
            "qmove" => {
                "Use an ordinary expression such as `let next = owner;`. Ownership follows from the `Q<A>` type."
            }
            "qmut" => {
                "Use ordinary binding syntax for `Q<A>` values. A function argument can specify temporary exclusive access with `excl owner` where the function admits it."
            }
            _ => return None,
        };
        Some(ParseError {
            message: format!("Unexpected `{}` statement form. {guidance}", name.text),
            span: name.span,
        })
    }

    fn expect_form(&mut self, expected: &TokenKind, form: &str) -> Result<Token, ParseError> {
        self.expect(expected).map_err(|error| ParseError {
            message: format!("{}. Use the form `{form}`.", error.message),
            span: error.span,
        })
    }

    fn pattern(&mut self) -> Result<Pattern, ParseError> {
        let pattern = self.nested(Self::pattern_inner)?;
        Self::pattern_depth(&pattern)?;
        Ok(pattern)
    }

    fn pattern_inner(&mut self) -> Result<Pattern, ParseError> {
        if let TokenKind::Ident(name) = self.current().kind.clone() {
            let token = self.bump();
            if name == "_" {
                return Ok(Pattern {
                    kind: PatternKind::Wildcard,
                    span: token.span,
                });
            }
            return Ok(Pattern {
                kind: PatternKind::Name(Ident {
                    text: name,
                    span: token.span,
                }),
                span: token.span,
            });
        }
        let open = self.expect(&TokenKind::LParen)?;
        if let Some(close) = self.consume(&TokenKind::RParen) {
            return Ok(Pattern {
                kind: PatternKind::Tuple(vec![]),
                span: open.span.cover(close.span),
            });
        }
        let mut fields = vec![self.pattern()?];
        self.expect(&TokenKind::Comma)?;
        loop {
            fields.push(self.pattern()?);
            self.tuple_arity(fields.len())?;
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let close = self.expect(&TokenKind::RParen)?;
        Ok(Pattern {
            kind: PatternKind::Tuple(fields),
            span: open.span.cover(close.span),
        })
    }

    fn pattern_depth(pattern: &Pattern) -> Result<(), ParseError> {
        let mut pending = vec![(pattern, 1)];
        while let Some((node, depth)) = pending.pop() {
            if depth > MAX_NESTING {
                return Err(ParseError {
                    message: "pattern AST exceeds the initial 64-level limit".into(),
                    span: node.span,
                });
            }
            if let PatternKind::Tuple(fields) = &node.kind {
                pending.extend(fields.iter().map(|field| (field, depth + 1)));
            }
        }
        Ok(())
    }

    fn expr(&mut self) -> Result<Expr, ParseError> {
        self.expr_mode(true)
    }

    fn expr_mode(&mut self, allow_records: bool) -> Result<Expr, ParseError> {
        let previous = self.allow_record_literals;
        self.allow_record_literals = allow_records;
        let result = self.nested(Self::expr_inner);
        self.allow_record_literals = previous;
        result
    }

    fn expr_postfix(&mut self, mut value: Expr) -> Result<Expr, ParseError> {
        let mut depth = Self::expr_depth(&value)?;
        while self.consume(&TokenKind::Dot).is_some() {
            let field = self.ident()?;
            self.reject_method_call()?;
            depth += 1;
            if depth > MAX_NESTING {
                return Err(self.error("expression AST exceeds the initial 64-level limit"));
            }
            value = Expr {
                span: value.span.cover(field.span),
                kind: ExprKind::Field {
                    receiver: Box::new(value),
                    field,
                },
            };
        }
        Ok(value)
    }

    fn reject_method_call(&self) -> Result<(), ParseError> {
        if self.at(&TokenKind::LParen) {
            return Err(self.error("method receiver syntax is unsupported; use an ordinary function call. For quantum access, write explicit `excl ...` or `ctrl ...` arguments: receiver adjustment cannot infer or forward quantum access"));
        }
        Ok(())
    }

    fn expr_inner(&mut self) -> Result<Expr, ParseError> {
        // Use an iterative precedence stack so parenthesized expressions do
        // not add three recursive parser frames per nesting level. Operators
        // are left-associative, with `and` above `xor`.
        let mut values = Vec::new();
        let mut operators = Vec::new();
        loop {
            let mut negations = Vec::new();
            while let Some(token) = self.consume(&TokenKind::Not) {
                negations.push(token.span);
                if self.nesting + negations.len() > MAX_NESTING {
                    return Err(self.error("expression exceeds the initial 64-level limit"));
                }
            }
            self.nesting += negations.len();
            let parsed = self.expr_primary();
            self.nesting -= negations.len();
            let mut value = self.expr_postfix(parsed?)?;
            let depth = Self::expr_depth(&value)? + negations.len();
            if depth > MAX_NESTING {
                return Err(self.error("expression AST exceeds the initial 64-level limit"));
            }
            for span in negations.into_iter().rev() {
                value = Expr {
                    span: span.cover(value.span),
                    kind: ExprKind::Not(Box::new(value)),
                };
            }
            values.push((value, depth));
            let priority = match self.current().kind {
                TokenKind::And => 2,
                TokenKind::Xor => 1,
                _ => break,
            };
            while operators
                .last()
                .is_some_and(|(previous, _)| *previous >= priority)
            {
                Self::reduce_boolean(&mut values, operators.pop().unwrap().1)?;
            }
            operators.push((priority, self.bump()));
        }
        while let Some((_, operator)) = operators.pop() {
            Self::reduce_boolean(&mut values, operator)?;
        }
        if matches!(
            self.current().kind,
            TokenKind::EqualEqual
                | TokenKind::NotEqual
                | TokenKind::LAngle
                | TokenKind::LessEqual
                | TokenKind::RAngle
                | TokenKind::GreaterEqual
        ) {
            // This is a conditional explanation of unsupported syntax, not a
            // type judgment about the operands. Static predicates and type
            // delimiters are parsed separately and retain their existing rules.
            return Err(self.error(&format!(
                "ordinary runtime comparison {} is unsupported; compare ordinary Bits with an explicit classical function or Boolean expression. Static Nat comparisons remain available. If an operand contains live Q<T>, it has no ordinary Eq/Ord/Hash, including nested and zero-width owners. Owner/provenance identity and wire identity are not quantum-state equality. Coherent basis comparison needs an explicit reversible operation; quantum-state testing or tomography needs its own protocol with declared effects",
                self.current().kind.description()
            )));
        }
        Ok(values.pop().unwrap().0)
    }

    fn reduce_boolean(values: &mut Vec<(Expr, usize)>, operator: Token) -> Result<(), ParseError> {
        let (right, right_depth) = values.pop().unwrap();
        let (left, left_depth) = values.pop().unwrap();
        let depth = 1 + left_depth.max(right_depth);
        if depth > MAX_NESTING {
            return Err(ParseError {
                message: "expression AST exceeds the initial 64-level limit".to_owned(),
                span: operator.span,
            });
        }
        let span = left.span.cover(right.span);
        let kind = match operator.kind {
            TokenKind::And => ExprKind::And(Box::new(left), Box::new(right)),
            TokenKind::Xor => ExprKind::Xor(Box::new(left), Box::new(right)),
            _ => unreachable!("Boolean operator stack"),
        };
        values.push((Expr { kind, span }, depth));
        Ok(())
    }

    fn expr_depth(expr: &Expr) -> Result<usize, ParseError> {
        fn push_arms<'a>(
            pending: &mut Vec<(&'a Expr, usize)>,
            arms: impl IntoIterator<Item = &'a CoherentArm>,
            depth: usize,
        ) {
            for arm in arms {
                let CoherentArm::Block(block) = arm else {
                    continue;
                };
                pending.push((&block.result, depth));
                pending.extend(block.statements.iter().filter_map(|statement| {
                    let value = match &statement.kind {
                        StmtKind::StaticLet { .. } => return None,
                        StmtKind::Let { value, .. }
                        | StmtKind::MutableLet { value, .. }
                        | StmtKind::Assign { value, .. }
                        | StmtKind::Expr(value) => value,
                    };
                    Some((value, depth))
                }));
            }
        }

        // Keep this iterative walk outside the recursive parsing frames.
        // Binary chains can deepen the AST without deepening the parse stack.
        let mut maximum = 1;
        let mut pending = vec![(expr, 1)];
        while let Some((node, depth)) = pending.pop() {
            if depth > MAX_NESTING {
                return Err(ParseError {
                    message: "expression AST exceeds the initial 64-level limit".to_owned(),
                    span: node.span,
                });
            }
            maximum = maximum.max(depth);
            match &node.kind {
                ExprKind::QuantumMatch(selection) => {
                    pending.push((&selection.selector, depth + 1));
                    pending.push((&selection.target, depth + 1));
                    push_arms(
                        &mut pending,
                        selection.arms.iter().map(|arm| &arm.body),
                        depth + 1,
                    );
                }
                ExprKind::Match(selection) => {
                    pending.push((&selection.scrutinee, depth + 1));
                    for arm in &selection.arms {
                        pending.push((&arm.body.result, depth + 1));
                        pending.extend(arm.body.statements.iter().filter_map(|statement| {
                            let value = match &statement.kind {
                                StmtKind::StaticLet { .. } => return None,
                                StmtKind::Let { value, .. }
                                | StmtKind::MutableLet { value, .. }
                                | StmtKind::Assign { value, .. }
                                | StmtKind::Expr(value) => value,
                            };
                            Some((value, depth + 1))
                        }));
                    }
                }
                ExprKind::Record(record) => {
                    pending.extend(record.fields.iter().map(|field| (&field.value, depth + 1)))
                }
                ExprKind::Field { receiver, .. } => pending.push((receiver, depth + 1)),
                ExprKind::UnsupportedClosure(closure) => {
                    pending.push((&closure.body.result, depth + 1));
                    pending.extend(closure.body.statements.iter().filter_map(|statement| {
                        let value = match &statement.kind {
                            StmtKind::StaticLet { .. } => return None,
                            StmtKind::Let { value, .. }
                            | StmtKind::MutableLet { value, .. }
                            | StmtKind::Assign { value, .. }
                            | StmtKind::Expr(value) => value,
                        };
                        Some((value, depth + 1))
                    }));
                }
                ExprKind::Not(inner)
                | ExprKind::ApplyContract { input: inner, .. }
                | ExprKind::ApplyStatic { input: inner, .. }
                | ExprKind::Adjoint { input: inner, .. }
                | ExprKind::RepeatStatic { input: inner, .. }
                | ExprKind::CoherentLift { input: inner, .. } => {
                    pending.push((inner, depth + 1));
                }
                ExprKind::Tuple(fields) => {
                    pending.extend(fields.iter().map(|field| (field, depth + 1)))
                }
                ExprKind::Xor(a, b) | ExprKind::And(a, b) => {
                    pending.extend([(a.as_ref(), depth + 1), (b.as_ref(), depth + 1)]);
                }
                ExprKind::QuantumIf {
                    control,
                    target,
                    zero,
                    one,
                } => {
                    pending.extend([(control.as_ref(), depth + 1), (target.as_ref(), depth + 1)]);
                    push_arms(&mut pending, [zero, one], depth + 1);
                }
                ExprKind::Call { args, .. } | ExprKind::Controlled { args, .. } => {
                    pending.extend(args.iter().map(|arg| (arg, depth + 1)));
                }
                ExprKind::AccessCall { args, .. } => {
                    pending.extend(args.iter().map(|arg| (&arg.value, depth + 1)));
                }
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    pending.push((condition, depth + 1));
                    for block in [then_branch, else_branch] {
                        pending.push((&block.result, depth + 1));
                        pending.extend(block.statements.iter().filter_map(|statement| {
                            let value = match &statement.kind {
                                StmtKind::StaticLet { .. } => return None,
                                StmtKind::Let { value, .. }
                                | StmtKind::MutableLet { value, .. }
                                | StmtKind::Assign { value, .. }
                                | StmtKind::Expr(value) => value,
                            };
                            Some((value, depth + 1))
                        }));
                    }
                }
                ExprKind::StaticIf {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    for block in [then_branch, else_branch] {
                        pending.push((&block.result, depth + 1));
                        pending.extend(block.statements.iter().filter_map(|s| {
                            Some((
                                match &s.kind {
                                    StmtKind::StaticLet { .. } => return None,
                                    StmtKind::Let { value, .. }
                                    | StmtKind::MutableLet { value, .. }
                                    | StmtKind::Assign { value, .. }
                                    | StmtKind::Expr(value) => value,
                                },
                                depth + 1,
                            ))
                        }));
                    }
                }
                ExprKind::Workspace(workspace) => {
                    pending.push((&workspace.data, depth + 1));
                    if let Some(dirty) = &workspace.dirty {
                        pending.push((dirty, depth + 1));
                    }
                    Self::pending_block(&workspace.body, depth + 1, &mut pending);
                }
                ExprKind::StaticFold {
                    initial: source,
                    body,
                    ..
                }
                | ExprKind::WithComputed { source, body, .. }
                | ExprKind::CertifiedComputed { source, body, .. } => {
                    pending.push((source, depth + 1));
                    Self::pending_block(body, depth + 1, &mut pending);
                }
                ExprKind::Name(_) | ExprKind::Bit(_) | ExprKind::Unit | ExprKind::Variant(_) => {}
            }
        }
        Ok(maximum)
    }

    fn pending_block<'a>(body: &'a Block, depth: usize, pending: &mut Vec<(&'a Expr, usize)>) {
        pending.push((&body.result, depth));
        pending.extend(body.statements.iter().filter_map(|statement| {
            let value = match &statement.kind {
                StmtKind::StaticLet { .. } => return None,
                StmtKind::Let { value, .. }
                | StmtKind::MutableLet { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::Expr(value) => value,
            };
            Some((value, depth))
        }));
    }

    fn expr_primary(&mut self) -> Result<Expr, ParseError> {
        // Diagnose the unsupported resource form without reserving the name:
        // ordinary borrow(q) calls and bindings still use normal resolution.
        if self.word("borrow")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| matches!(t.kind, TokenKind::Ident(_)))
        {
            return Err(self.error(
                "Qleisli has no builtin `borrow` resource form; for quantum access, use explicit `excl` or `ctrl` arguments. Clean/dirty are independent workspace restoration contracts, not access modes; their general source forms remain unsupported",
            ));
        }
        if self.at(&TokenKind::Pipe)
            || (self.word("move")
                && self
                    .tokens
                    .get(self.pos + 1)
                    .is_some_and(|t| t.kind == TokenKind::Pipe))
        {
            return self.unsupported_closure();
        }
        let quantum_fold = self.at(&TokenKind::Qfor);
        if quantum_fold
            || (self.word("for")
                && self
                    .tokens
                    .get(self.pos + 1)
                    .is_some_and(|t| t.kind == TokenKind::Static))
        {
            return self.static_fold(quantum_fold);
        }
        if self.transformed_application("power") {
            return self.power_application();
        }
        if self.transformed_application("inverse") {
            return Err(self.error("`inverse(U)(q)` is retired; use `adjoint(U)(q)`"));
        }
        if self.transformed_application("adjoint") {
            let start = self.bump();
            self.expect(&TokenKind::LParen)?;
            let operation = self.static_op()?;
            self.expect(&TokenKind::RParen)?;
            self.expect(&TokenKind::LParen)?;
            let input = Box::new(self.expr()?);
            let end = self.expect(&TokenKind::RParen)?;
            return Ok(Expr {
                kind: ExprKind::Adjoint { operation, input },
                span: start.span.cover(end.span),
            });
        }
        if self.transformed_application("controlled") {
            let start = self.bump();
            self.expect(&TokenKind::LParen)?;
            let operation = self.static_op()?;
            self.expect(&TokenKind::RParen)?;
            self.expect(&TokenKind::LParen)?;
            let args = self.expr_args()?;
            let end = self.expect(&TokenKind::RParen)?;
            return Ok(Expr {
                kind: ExprKind::Controlled { operation, args },
                span: start.span.cover(end.span),
            });
        }

        if let Some(start) = self.consume(&TokenKind::ApplyContract) {
            return self.apply_contract(start.span);
        }
        if self.at(&TokenKind::Adjoint) || self.at(&TokenKind::RepeatStatic) {
            return Err(self.retired_operation_syntax());
        }
        if let Some(start) = self.consume(&TokenKind::Qmatch) {
            return self.quantum_match(start);
        }
        if let Some(start) = self.consume(&TokenKind::Qif) {
            return self.quantum_if(start);
        }
        if let Some(if_token) = self.consume(&TokenKind::If) {
            return self.classical_if(if_token);
        }
        if let Some(start) = self.consume(&TokenKind::Match) {
            return self.ordinary_match(start);
        }
        if self.at(&TokenKind::Do) || self.at(&TokenKind::Pure) {
            return Err(self.retired_coherent_syntax());
        }
        if let Some(basis_token) = self.consume(&TokenKind::Basis) {
            return self.coherent_lift(basis_token);
        }
        if let Some(with_token) = self.consume(&TokenKind::WithComputed) {
            return self.with_computed(with_token);
        }
        let dirty = self.word("dirty");
        if (dirty || self.word("clean"))
            && self.after_parenthesized_arguments() == Some(&TokenKind::LBrace)
        {
            return self.workspace_scope(dirty);
        }
        self.expr_atom()
    }

    fn unsupported_closure(&mut self) -> Result<Expr, ParseError> {
        let start = self.current().span;
        if self.word("move") {
            self.bump();
        }
        self.expect(&TokenKind::Pipe)?;
        let mut parameters = Vec::new();
        if !self.at(&TokenKind::Pipe) {
            loop {
                parameters.push(self.pattern()?);
                if self.consume(&TokenKind::Colon).is_some() {
                    // Bounded syntax only: rejected closures acquire no type
                    // facts from their own parameter or return annotations.
                    self.ty()?;
                }
                self.tuple_arity(parameters.len())?;
                if self.consume(&TokenKind::Comma).is_none() || self.at(&TokenKind::Pipe) {
                    break;
                }
            }
        }
        self.expect(&TokenKind::Pipe)?;
        if self.consume(&TokenKind::Arrow).is_some() {
            self.ty()?;
            if !self.at(&TokenKind::LBrace) {
                return Err(self.error("a closure return annotation requires a block"));
            }
        }
        let body = if self.at(&TokenKind::LBrace) {
            self.block()?
        } else {
            let result = self.expr()?;
            Block {
                span: result.span,
                implicit_result: false,
                statements: vec![],
                result: Box::new(result),
            }
        };
        Ok(Expr {
            span: start.cover(body.span),
            kind: ExprKind::UnsupportedClosure(Box::new(UnsupportedClosure { parameters, body })),
        })
    }

    #[inline(never)]
    fn ordinary_match(&mut self, start: Token) -> Result<Expr, ParseError> {
        let scrutinee = Box::new(self.expr_mode(false)?);
        let arms = self.match_arms(|parser| {
            let body = if parser.at(&TokenKind::LBrace) {
                parser.block()?
            } else {
                let result = parser.expr()?;
                Block {
                    span: result.span,
                    implicit_result: false,
                    statements: Vec::new(),
                    result: Box::new(result),
                }
            };
            let span = body.span;
            Ok((body, span))
        })?;
        Ok(Expr {
            span: start.span.cover(self.tokens[self.pos - 1].span),
            kind: ExprKind::Match(Box::new(MatchExpr { scrutinee, arms })),
        })
    }

    fn match_arms<A>(
        &mut self,
        mut read_body: impl FnMut(&mut Self) -> Result<(A, Span), ParseError>,
    ) -> Result<Vec<MatchArm<A>>, ParseError> {
        self.expect(&TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            // Refuse before allocating or parsing an additional branch body.
            if arms.len() >= MAX_TUPLE_FIELDS {
                return Err(self.error("ordinary match exceeds 64 arms"));
            }
            let name = self.reference_name()?;
            if !name.text.contains("::") {
                return Err(ParseError {
                    message: "ordinary match requires an exact qualified enum label, such as `Tri::A`; wildcard and payload patterns are unsupported".into(),
                    span: name.span,
                });
            }
            let start = name.span;
            let label = self.variant_value(name, self.pos);
            self.expect(&TokenKind::FatArrow)?;
            let (body, end) = read_body(self)?;
            arms.push(MatchArm {
                label,
                body,
                span: start.cover(end),
            });
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(arms)
    }

    fn retired_operation_syntax(&self) -> ParseError {
        let message = match self.current().kind {
            TokenKind::Adjoint => "`adjoint(U, q)` is retired; use `adjoint(U)(q)`",
            TokenKind::InverseOp => "`inverse_op(U)` is retired; use `adjoint(U)`",
            TokenKind::ControlledOp => "`controlled_op(U)` is retired; use `controlled(U)`",
            TokenKind::RepeatOp => "`repeat_op(k, U)` is retired; use `power(U, k)`",
            TokenKind::RepeatStatic => "`repeat_static(k, U, q)` is retired; use `power(U, k)(q)`",
            _ => unreachable!("only retired operation tokens call this diagnostic"),
        };
        self.error(message)
    }

    // Keep operation-construction temporaries out of every recursive dispatch
    // frame, including ordinary parentheses that never use this syntax.
    #[inline(never)]
    fn power_application(&mut self) -> Result<Expr, ParseError> {
        let operation = self.static_op()?;
        self.expect(&TokenKind::LParen)?;
        let input = Box::new(self.expr()?);
        let end = self.expect(&TokenKind::RParen)?;
        let span = operation.span.cover(end.span);
        Ok(Expr {
            kind: ExprKind::ApplyStatic { operation, input },
            span,
        })
    }

    // Keep fold temporaries out of every recursive expression dispatch frame.
    #[inline(never)]
    fn static_fold(&mut self, quantum_fold: bool) -> Result<Expr, ParseError> {
        let open = self.bump();
        if quantum_fold {
            self.expect_form(&TokenKind::Static, QFOR_FORM)?;
        } else {
            self.expect(&TokenKind::Static)?;
        }
        let index = self.natural_ident()?;
        self.expect_word("in")?;
        let start = self.natural()?;
        self.expect(&TokenKind::DotDot)?;
        let end = self.natural()?;
        self.expect_word("carry")?;
        let carry = self.pattern()?;
        self.expect(&TokenKind::Equals)?;
        let initial = Box::new(self.expr_mode(false)?);
        let body = self.block_mode(true)?;
        Ok(Expr {
            span: open.span.cover(body.span),
            kind: ExprKind::StaticFold {
                quantum: quantum_fold,
                index,
                start,
                end,
                carry,
                initial,
                body,
            },
        })
    }

    #[inline(never)]
    fn quantum_match(&mut self, start: Token) -> Result<Expr, ParseError> {
        self.expect_form(&TokenKind::LParen, QMATCH_FORM)?;
        let selector = Box::new(self.expr()?);
        self.expect(&TokenKind::Comma)?;
        let target = Box::new(self.expr()?);
        self.expect(&TokenKind::RParen)?;
        self.expect(&TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            if arms.len() >= MAX_TUPLE_FIELDS {
                return Err(self.error("qmatch exceeds 64 exact-label arms"));
            }
            let label_start = self.current().span;
            let label = match &self.current().kind {
                TokenKind::Zero | TokenKind::One | TokenKind::Natural(_) => {
                    let token = self.bump();
                    let ordinal = match token.kind {
                        TokenKind::Zero => 0,
                        TokenKind::One => 1,
                        TokenKind::Natural(text) => {
                            if text.starts_with('0') {
                                return Err(ParseError {
                                    message: "qmatch labels require canonical decimal numerals"
                                        .into(),
                                    span: token.span,
                                });
                            }
                            text.parse::<u32>().map_err(|_| ParseError {
                                message: "qmatch label is outside the u32 range".into(),
                                span: token.span,
                            })?
                        }
                        _ => unreachable!("checked numeral token"),
                    };
                    QuantumLabel::Ordinal(ordinal)
                }
                _ => {
                    let name = self.reference_name()?;
                    if !name.text.contains("::") {
                        return Err(ParseError {
                            message: "qmatch requires an exact ordinal or qualified enum label; wildcard and payload patterns are unsupported".into(),
                            span: name.span,
                        });
                    }
                    QuantumLabel::Variant(self.variant_value(name, self.pos))
                }
            };
            self.expect_form(&TokenKind::FatArrow, QMATCH_FORM)?;
            let body = self.coherent_arm(false)?;
            let span = label_start.cover(body.span());
            arms.push(QuantumMatchArm { label, body, span });
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace)?;
        Ok(Expr {
            kind: ExprKind::QuantumMatch(Box::new(QuantumMatch {
                keyword: start.span,
                selector,
                target,
                arms,
            })),
            span: start.span.cover(end.span),
        })
    }

    fn coherent_arm(&mut self, named_only: bool) -> Result<CoherentArm, ParseError> {
        if self.at(&TokenKind::LBrace) {
            return Ok(CoherentArm::Block(Box::new(self.block()?)));
        }
        let operation = if named_only {
            let name = self.reference_name()?;
            StaticOp {
                span: name.span,
                kind: StaticOpKind::Name(name),
            }
        } else {
            self.static_op()?
        };
        Ok(CoherentArm::Operation(operation))
    }

    fn quantum_if(&mut self, start: Token) -> Result<Expr, ParseError> {
        self.expect_form(&TokenKind::LParen, QIF_FORM)?;
        let control = Box::new(self.expr()?);
        self.expect(&TokenKind::Comma)?;
        let target = Box::new(self.expr()?);
        self.expect(&TokenKind::RParen)?;
        self.expect(&TokenKind::LBrace)?;
        self.expect_form(&TokenKind::Zero, QIF_FORM)?;
        self.expect(&TokenKind::FatArrow)?;
        let zero = self.coherent_arm(true)?;
        self.expect(&TokenKind::Comma)?;
        self.expect_form(&TokenKind::One, QIF_FORM)?;
        self.expect(&TokenKind::FatArrow)?;
        let one = self.coherent_arm(true)?;
        let end = self.expect(&TokenKind::RBrace)?;
        Ok(Expr {
            kind: ExprKind::QuantumIf {
                control,
                target,
                zero,
                one,
            },
            span: start.span.cover(end.span),
        })
    }

    fn classical_if(&mut self, if_token: Token) -> Result<Expr, ParseError> {
        if self.consume(&TokenKind::Static).is_some() {
            let predicate = self.predicate()?;
            let then_branch = self.block()?;
            self.required_else(if_token.span)?;
            let else_branch = self.block()?;
            return Ok(Expr {
                span: Span::new(if_token.span.start, else_branch.span.end),
                kind: ExprKind::StaticIf {
                    predicate,
                    then_branch,
                    else_branch,
                },
            });
        }
        let condition = self.expr_mode(false)?;
        let then_branch = self.block()?;
        self.required_else(if_token.span)?;
        let else_branch = self.block()?;
        let span = Span::new(if_token.span.start, else_branch.span.end);
        Ok(Expr {
            kind: ExprKind::If {
                condition: Box::new(condition),
                then_branch,
                else_branch,
            },
            span,
        })
    }

    fn required_else(&mut self, if_span: Span) -> Result<(), ParseError> {
        if self.consume(&TokenKind::Else).is_none() {
            return Err(ParseError {
                message: "`if` without `else` is unsupported; add an explicit `else` branch (for a Unit result, use `else { () }`)".into(),
                span: if_span,
            });
        }
        Ok(())
    }

    fn coherent_lift(&mut self, basis_token: Token) -> Result<Expr, ParseError> {
        let input = self.expr()?;
        self.expect_word("as")?;
        let binder = self.pattern()?;
        let (basis, body_span) = self.basis_block()?;
        let span = basis_token.span.cover(body_span);
        Ok(Expr {
            kind: ExprKind::CoherentLift {
                binder,
                input: Box::new(input),
                basis,
            },
            span,
        })
    }

    fn retired_coherent_syntax(&self) -> ParseError {
        self.error(
            "Haskell-style coherent `do ... pure ...` was removed in Qleisli 0.3.0. Write `basis q as p { e }`. This is a coherent basis map, not monadic bind or measurement; `pure` does not prepare a state.",
        )
    }

    fn with_computed(&mut self, with_token: Token) -> Result<Expr, ParseError> {
        self.expect(&TokenKind::LParen)?;
        let source = self.expr()?;
        self.expect(&TokenKind::Comma)?;
        let function = self.reference_name()?;
        let static_args = if self.consume(&TokenKind::LBracket).is_some() {
            self.static_arguments()?
        } else {
            Vec::new()
        };
        let logical = if self.consume(&TokenKind::Comma).is_some() {
            Some(self.reference_name()?)
        } else {
            None
        };
        self.expect(&TokenKind::RParen)?;
        let open = self.expect(&TokenKind::LBrace)?;
        self.expect(&TokenKind::Pipe)?;
        let binder = self.ident()?;
        let ancilla_binder = if logical.is_some() {
            self.expect(&TokenKind::Comma)?;
            Some(self.ident()?)
        } else {
            None
        };
        self.expect(&TokenKind::Pipe)?;
        let body = self.block_contents(open.span.start)?;
        let span = Span::new(with_token.span.start, body.span.end);
        let kind = if let Some(logical) = logical {
            ExprKind::CertifiedComputed {
                source: Box::new(source),
                function,
                static_args,
                logical: Box::new(logical),
                data_binder: Box::new(binder),
                ancilla_binder: Box::new(ancilla_binder.expect("certified binder")),
                body,
            }
        } else {
            ExprKind::WithComputed {
                source: Box::new(source),
                function,
                static_args,
                binder,
                body,
            }
        };
        Ok(Expr { kind, span })
    }

    fn workspace_scope(&mut self, dirty: bool) -> Result<Expr, ParseError> {
        let start = self.bump().span;
        self.expect(&TokenKind::LParen)?;
        let data = self.expr()?;
        self.expect(&TokenKind::Comma)?;
        let dirty = if dirty {
            let scratch = self.expr()?;
            self.expect(&TokenKind::Comma)?;
            Some(scratch)
        } else {
            None
        };
        let logical = self.reference_name()?;
        self.expect(&TokenKind::RParen)?;
        let open = self.expect(&TokenKind::LBrace)?;
        self.expect(&TokenKind::Pipe)?;
        let data_binder = self.ident()?;
        self.expect(&TokenKind::Comma)?;
        let scratch_binder = self.ident()?;
        if data_binder.text == scratch_binder.text {
            return Err(ParseError {
                message: "workspace data and scratch binders must be distinct".into(),
                span: scratch_binder.span,
            });
        }
        self.expect(&TokenKind::Pipe)?;
        let body = self.block_contents(open.span.start)?;
        Ok(Expr {
            span: start.cover(body.span),
            kind: ExprKind::Workspace(Box::new(WorkspaceScope {
                data,
                dirty,
                logical,
                data_binder,
                scratch_binder,
                body,
            })),
        })
    }

    fn apply_contract(&mut self, start: Span) -> Result<Expr, ParseError> {
        self.expect(&TokenKind::LParen)?;
        let implementation = self.reference_name()?;
        self.expect(&TokenKind::Comma)?;
        let specification = self.reference_name()?;
        self.expect(&TokenKind::Comma)?;
        let input = Box::new(self.expr()?);
        let end = self.expect(&TokenKind::RParen)?;
        Ok(Expr {
            kind: ExprKind::ApplyContract {
                implementation,
                specification,
                input,
            },
            span: start.cover(end.span),
        })
    }

    /// One literal classification for ordinary and basis Bit expressions.
    /// Explicit natural positions use their own bounded Nat parser.
    fn bit_literal(&mut self) -> Result<Option<(bool, Span)>, ParseError> {
        let value = match self.current().kind {
            TokenKind::Zero => false,
            TokenKind::One => true,
            TokenKind::True | TokenKind::False => {
                return Err(self.error("true/false literals were removed; use 1/0 for Bit"));
            }
            TokenKind::Natural(_) => return Err(self.error("Bit literals must be 0 or 1")),
            _ => return Ok(None),
        };
        Ok(Some((value, self.bump().span)))
    }

    fn expr_atom(&mut self) -> Result<Expr, ParseError> {
        if let Some((value, span)) = self.bit_literal()? {
            return Ok(Expr {
                kind: ExprKind::Bit(value),
                span,
            });
        }
        if let TokenKind::Ident(_) = self.current().kind {
            return self.named_expr();
        }
        self.parenthesized_expr()
    }

    // Do not keep tuple temporaries live while recursing through record fields.
    #[inline(never)]
    fn parenthesized_expr(&mut self) -> Result<Expr, ParseError> {
        let open = self.expect(&TokenKind::LParen)?;
        if let Some(close) = self.consume(&TokenKind::RParen) {
            return Ok(Expr {
                kind: ExprKind::Unit,
                span: open.span.cover(close.span),
            });
        }
        let mut left = self.expr()?;
        if self.consume(&TokenKind::Comma).is_some() {
            let mut fields = vec![left];
            loop {
                fields.push(self.expr()?);
                self.tuple_arity(fields.len())?;
                if self.consume(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let close = self.expect(&TokenKind::RParen)?;
            let result = Expr {
                kind: ExprKind::Tuple(fields),
                span: open.span.cover(close.span),
            };
            Self::expr_depth(&result)?;
            return Ok(result);
        }
        let close = self.expect(&TokenKind::RParen)?;
        left.span = open.span.cover(close.span);
        Ok(left)
    }

    fn named_expr(&mut self) -> Result<Expr, ParseError> {
        let ident = self.reference_name()?;
        let name_end = self.pos;
        if self.allow_record_literals && self.at(&TokenKind::LBrace) {
            let start = ident.span;
            let record = self.record_value(ident, |parser| {
                let value = parser.expr()?;
                let span = value.span;
                Ok((value, span))
            })?;
            return Ok(Expr {
                span: start.cover(self.tokens[self.pos - 1].span),
                kind: ExprKind::Record(Box::new(record)),
            });
        }
        self.named_runtime_expr(ident, name_end)
    }

    // Record recursion must not retain this much larger call/access frame.
    #[inline(never)]
    fn named_runtime_expr(&mut self, ident: Ident, name_end: usize) -> Result<Expr, ParseError> {
        // Explain already-invalid early-return syntax without reserving the
        // ordinary identifier or turning an ordinary return(q) call into exit.
        if ident.text == "return"
            && matches!(
                self.current().kind,
                TokenKind::Ident(_)
                    | TokenKind::Zero
                    | TokenKind::One
                    | TokenKind::True
                    | TokenKind::False
                    | TokenKind::Natural(_)
                    | TokenKind::If
                    | TokenKind::Qif
                    | TokenKind::Qmatch
                    | TokenKind::Qfor
                    | TokenKind::Basis
                    | TokenKind::WithComputed
                    | TokenKind::Not
            )
        {
            return Err(ParseError {
                message: "early `return` is unsupported in the verified quantum core; use a final expression and explicit branches that preserve every quantum owner".into(),
                span: ident.span,
            });
        }
        let mut static_args = Vec::new();
        let mut end = ident.span;
        let has_static_arguments = self.consume(&TokenKind::LBracket).is_some();
        if has_static_arguments {
            static_args = self.static_arguments()?;
            end = self.tokens[self.pos - 1].span;
            if !static_args.is_empty() && !self.at(&TokenKind::LParen) {
                return Err(self.error("static arguments require a call"));
            }
        }
        if self.consume(&TokenKind::LParen).is_some() {
            let start = ident.span.start;
            let args = self.runtime_call_args()?;
            let close = self.expect(&TokenKind::RParen)?;
            let kind = match args {
                ParsedRuntimeArguments::Access(args) => ExprKind::AccessCall {
                    callee: ident,
                    static_args,
                    args,
                },
                ParsedRuntimeArguments::Ordinary(args) => ExprKind::Call {
                    callee: ident,
                    static_args,
                    args,
                },
            };
            return Ok(Expr {
                span: Span::new(start, close.span.end),
                kind,
            });
        }
        if ident.text.contains("::") {
            if has_static_arguments {
                return Err(self.error("static arguments require a call"));
            }
            let span = ident.span;
            return Ok(Expr {
                span,
                kind: ExprKind::Variant(Box::new(self.variant_value(ident, name_end))),
            });
        }
        Ok(Expr {
            span: ident.span.cover(end),
            kind: ExprKind::Name(ident),
        })
    }

    fn runtime_call_args(&mut self) -> Result<ParsedRuntimeArguments, ParseError> {
        let mut ordinary = Vec::new();
        if self.at(&TokenKind::RParen) {
            return Ok(ParsedRuntimeArguments::Ordinary(ordinary));
        }
        loop {
            if let Some(mode) = self.peek_access_marker() {
                if ordinary.len() >= 64 {
                    return Err(self.error("quantum access call exceeds 64 arguments"));
                }
                return self
                    .access_call_args(ordinary, mode)
                    .map(ParsedRuntimeArguments::Access);
            }
            ordinary.push(self.expr()?);
            if self.consume(&TokenKind::Comma).is_none() {
                return Ok(ParsedRuntimeArguments::Ordinary(ordinary));
            }
        }
    }

    fn access_call_args(
        &mut self,
        prefix: Vec<Expr>,
        mode: QuantumAccess,
    ) -> Result<Vec<AccessArgument>, ParseError> {
        let mut args = prefix
            .into_iter()
            .map(|value| AccessArgument {
                value,
                kind: CallArgumentKind::Ordinary,
            })
            .collect::<Vec<_>>();
        args.push(self.marked_call_arg(mode)?);
        loop {
            if args.len() > 64 {
                return Err(self.error("quantum access call exceeds 64 arguments"));
            }
            if self.consume(&TokenKind::Comma).is_none() {
                return Ok(args);
            }
            let argument = if let Some(mode) = self.peek_access_marker() {
                self.marked_call_arg(mode)?
            } else {
                AccessArgument {
                    value: self.expr()?,
                    kind: CallArgumentKind::Ordinary,
                }
            };
            args.push(argument);
        }
    }

    fn peek_access_marker(&self) -> Option<QuantumAccess> {
        match (
            &self.current().kind,
            self.tokens.get(self.pos + 1).map(|token| &token.kind),
        ) {
            (TokenKind::Ident(marker), Some(TokenKind::Ident(_))) if marker == "excl" => {
                Some(QuantumAccess::Excl)
            }
            (TokenKind::Ident(marker), Some(TokenKind::Ident(_))) if marker == "ctrl" => {
                Some(QuantumAccess::Ctrl)
            }
            _ => None,
        }
    }

    fn marked_call_arg(&mut self, mode: QuantumAccess) -> Result<AccessArgument, ParseError> {
        let marker = self.ident()?;
        let name = self.ident()?;
        let selection = if self.consume(&TokenKind::LBracket).is_some() {
            let start = self.natural()?;
            let selected = if self.consume(&TokenKind::DotDot).is_some() {
                AxisSelection::Range {
                    start,
                    end: self.natural()?,
                }
            } else {
                AxisSelection::Index(start)
            };
            self.expect(&TokenKind::RBracket)?;
            Some(selected)
        } else {
            None
        };
        Ok(AccessArgument {
            value: Expr {
                kind: ExprKind::Name(name),
                span: marker.span.cover(self.tokens[self.pos - 1].span),
            },
            kind: CallArgumentKind::Access { mode, selection },
        })
    }

    fn expr_args(&mut self) -> Result<Vec<Expr>, ParseError> {
        let mut args = Vec::new();
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.expr()?);
                if self.consume(&TokenKind::Comma).is_none() {
                    break;
                }
            }
        }
        Ok(args)
    }

    fn variant_value(&self, name: Ident, end: usize) -> VariantValue {
        let (type_name, variant) = name.text.rsplit_once("::").expect("qualified variant");
        VariantValue {
            type_name: Ident {
                text: type_name.into(),
                span: Span::new(name.span.start, self.tokens[end - 3].span.end),
            },
            variant: Ident {
                text: variant.into(),
                span: self.tokens[end - 1].span,
            },
        }
    }

    fn record_value<E>(
        &mut self,
        type_name: Ident,
        mut read: impl FnMut(&mut Self) -> Result<(E, Span), ParseError>,
    ) -> Result<RecordValue<E>, ParseError> {
        self.expect(&TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            let name = self.ident()?;
            self.expect(&TokenKind::Colon)?;
            let (value, span) = read(self)?;
            fields.push(ValueField {
                span: name.span.cover(span),
                name,
                value,
            });
            self.tuple_arity(fields.len())?;
            if self.consume(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(RecordValue { type_name, fields })
    }

    fn basis_expr(&mut self) -> Result<BasisExpr, ParseError> {
        self.basis_expr_mode(true)
    }

    fn basis_expr_mode(&mut self, allow_records: bool) -> Result<BasisExpr, ParseError> {
        let previous = self.allow_record_literals;
        self.allow_record_literals = allow_records;
        let result = self.basis_xor().and_then(|expr| {
            Self::basis_depth(&expr)?;
            Ok(expr)
        });
        self.allow_record_literals = previous;
        result
    }

    fn basis_depth(expr: &BasisExpr) -> Result<(), ParseError> {
        // A left-associated chain can grow the AST without growing the parse
        // stack. Nested chains must also share the AST depth budget.
        let mut pending = vec![(expr, 1)];
        while let Some((node, depth)) = pending.pop() {
            if depth > MAX_NESTING {
                return Err(ParseError {
                    message: "basis AST exceeds the initial 64-level limit".to_owned(),
                    span: node.span,
                });
            }
            match &node.kind {
                BasisExprKind::Match(selection) => {
                    pending.push((&selection.scrutinee, depth + 1));
                    pending.extend(selection.arms.iter().map(|arm| (&arm.body, depth + 1)));
                }
                BasisExprKind::Record(record) => {
                    pending.extend(record.fields.iter().map(|field| (&field.value, depth + 1)))
                }
                BasisExprKind::Field { receiver, .. }
                | BasisExprKind::BitIndex { receiver, .. } => pending.push((receiver, depth + 1)),
                BasisExprKind::Not(inner) => pending.push((inner, depth + 1)),
                BasisExprKind::Tuple(fields) => {
                    pending.extend(fields.iter().map(|field| (field, depth + 1)))
                }
                BasisExprKind::Xor(a, b) | BasisExprKind::And(a, b) => {
                    pending.extend([(a.as_ref(), depth + 1), (b.as_ref(), depth + 1)])
                }
                BasisExprKind::Call { args, .. } => {
                    pending.extend(args.iter().map(|arg| (arg, depth + 1)))
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn basis_xor(&mut self) -> Result<BasisExpr, ParseError> {
        let mut left = self.basis_and()?;
        let mut chain = 0;
        while self.consume(&TokenKind::Xor).is_some() {
            chain += 1;
            if self.nesting + chain > MAX_NESTING {
                return Err(self.error("basis expression exceeds the initial 64-level limit"));
            }
            let right = self.basis_and()?;
            let span = left.span.cover(right.span);
            left = BasisExpr {
                kind: BasisExprKind::Xor(Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn basis_and(&mut self) -> Result<BasisExpr, ParseError> {
        let mut left = self.basis_unary()?;
        let mut chain = 0;
        while self.consume(&TokenKind::And).is_some() {
            chain += 1;
            if self.nesting + chain > MAX_NESTING {
                return Err(self.error("basis expression exceeds the initial 64-level limit"));
            }
            let right = self.basis_unary()?;
            let span = left.span.cover(right.span);
            left = BasisExpr {
                kind: BasisExprKind::And(Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn basis_unary(&mut self) -> Result<BasisExpr, ParseError> {
        self.nested(Self::basis_unary_inner)
    }

    fn basis_unary_inner(&mut self) -> Result<BasisExpr, ParseError> {
        if let Some(not) = self.consume(&TokenKind::Not) {
            let inner = self.basis_unary()?;
            let span = not.span.cover(inner.span);
            return Ok(BasisExpr {
                kind: BasisExprKind::Not(Box::new(inner)),
                span,
            });
        }
        let mut value = self.basis_atom()?;
        loop {
            value = if self.consume(&TokenKind::Dot).is_some() {
                let field = self.ident()?;
                self.reject_method_call()?;
                BasisExpr {
                    span: value.span.cover(field.span),
                    kind: BasisExprKind::Field {
                        receiver: Box::new(value),
                        field,
                    },
                }
            } else if self.consume(&TokenKind::LBracket).is_some() {
                let index_span = self.current().span;
                let index = match &self.current().kind {
                    TokenKind::Zero => Ok(0),
                    TokenKind::One => Ok(1),
                    TokenKind::Natural(digits) => digits.parse::<u32>(),
                    _ => return Err(self.error("expected an ordinary bit index literal")),
                }
                .map_err(|_| self.error("ordinary bit index exceeds u32"))?;
                self.pos += 1;
                let close = self.expect(&TokenKind::RBracket)?;
                BasisExpr {
                    span: value.span.cover(close.span),
                    kind: BasisExprKind::BitIndex {
                        receiver: Box::new(value),
                        index,
                        index_span,
                    },
                }
            } else {
                break;
            };
            Self::basis_depth(&value)?;
        }
        Ok(value)
    }

    fn basis_atom(&mut self) -> Result<BasisExpr, ParseError> {
        self.nested(Self::basis_atom_inner)
    }

    fn basis_atom_inner(&mut self) -> Result<BasisExpr, ParseError> {
        if self.at(&TokenKind::If) {
            return Err(self.error(
                "finite classical expressions do not support `if`. Use Boolean operators or put the conditional in an ordinary `fn`",
            ));
        }
        if let Some(start) = self.consume(&TokenKind::Match) {
            return self.basis_match(start);
        }
        if self.at(&TokenKind::Do) || self.at(&TokenKind::Pure) {
            return Err(self.retired_coherent_syntax());
        }
        if matches!(self.current().kind, TokenKind::Natural(_)) {
            return Err(self.error("Bit literal must be 0 or 1"));
        }
        if let TokenKind::Ident(_) = self.current().kind {
            let ident = self.reference_name()?;
            let name_end = self.pos;
            if self.allow_record_literals && self.at(&TokenKind::LBrace) {
                let start = ident.span;
                let record = self.record_value(ident, |parser| {
                    let value = parser.basis_expr()?;
                    let span = value.span;
                    Ok((value, span))
                })?;
                return Ok(BasisExpr {
                    span: start.cover(self.tokens[self.pos - 1].span),
                    kind: BasisExprKind::Record(Box::new(record)),
                });
            }
            if self.consume(&TokenKind::LParen).is_some() {
                let mut args = Vec::new();
                if !self.at(&TokenKind::RParen) {
                    loop {
                        args.push(self.basis_expr()?);
                        if self.consume(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                }
                let close = self.expect(&TokenKind::RParen)?;
                return Ok(BasisExpr {
                    span: ident.span.cover(close.span),
                    kind: BasisExprKind::Call {
                        callee: ident,
                        args,
                    },
                });
            }
            if ident.text.contains("::") {
                let span = ident.span;
                return Ok(BasisExpr {
                    span,
                    kind: BasisExprKind::Variant(Box::new(self.variant_value(ident, name_end))),
                });
            }
            return Ok(BasisExpr {
                span: ident.span,
                kind: BasisExprKind::Name(ident),
            });
        }
        if let Some((value, span)) = self.bit_literal()? {
            return Ok(BasisExpr {
                kind: BasisExprKind::Bit(value),
                span,
            });
        }
        let open = self.expect(&TokenKind::LParen)?;
        if let Some(close) = self.consume(&TokenKind::RParen) {
            return Ok(BasisExpr {
                kind: BasisExprKind::Unit,
                span: open.span.cover(close.span),
            });
        }
        let mut left = self.basis_expr()?;
        if self.consume(&TokenKind::Comma).is_some() {
            let mut fields = vec![left];
            loop {
                fields.push(self.basis_expr()?);
                self.tuple_arity(fields.len())?;
                if self.consume(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let close = self.expect(&TokenKind::RParen)?;
            let result = BasisExpr {
                kind: BasisExprKind::Tuple(fields),
                span: open.span.cover(close.span),
            };
            Self::basis_depth(&result)?;
            return Ok(result);
        }
        let close = self.expect(&TokenKind::RParen)?;
        left.span = open.span.cover(close.span);
        Ok(left)
    }

    #[inline(never)]
    fn basis_match(&mut self, start: Token) -> Result<BasisExpr, ParseError> {
        let scrutinee = Box::new(self.basis_expr_mode(false)?);
        let arms = self.match_arms(|parser| {
            let body = parser.basis_expr()?;
            let span = body.span;
            Ok((body, span))
        })?;
        Ok(BasisExpr {
            span: start.span.cover(self.tokens[self.pos - 1].span),
            kind: BasisExprKind::Match(Box::new(MatchExpr { scrutinee, arms })),
        })
    }

    // Type words retain their lexer classification and meaning in type/runtime
    // syntax. Only a static-natural grammar position treats them as names.
    fn natural_name(kind: &TokenKind) -> Option<&str> {
        match kind {
            TokenKind::Ident(name) => Some(name),
            TokenKind::Q => Some("Q"),
            TokenKind::Op => Some("Op"),
            TokenKind::Unit => Some("Unit"),
            TokenKind::Bit => Some("Bit"),
            TokenKind::CBit => Some("CBit"),
            _ => None,
        }
    }

    fn natural_ident(&mut self) -> Result<Ident, ParseError> {
        match Self::natural_name(&self.current().kind) {
            Some(name) if name != "_" => {
                let text = name.to_owned();
                let span = self.bump().span;
                Ok(Ident { text, span })
            }
            _ => Err(self.error("expected an identifier")),
        }
    }

    fn reference_name(&mut self) -> Result<Ident, ParseError> {
        let name = self.ident()?;
        self.reference_tail(name)
    }

    fn reference_tail(&mut self, mut name: Ident) -> Result<Ident, ParseError> {
        while let Some(separator) = self.consume(&TokenKind::DoubleColon) {
            let segment = if name.text == "std"
                && matches!(
                    self.current().kind,
                    TokenKind::Basis | TokenKind::Observe | TokenKind::Classical
                ) {
                let token = self.bump();
                Ident {
                    text: match token.kind {
                        TokenKind::Basis => "basis",
                        TokenKind::Observe => "observe",
                        TokenKind::Classical => "classical",
                        _ => unreachable!("matched std module keyword"),
                    }
                    .into(),
                    span: token.span,
                }
            } else {
                self.ident().map_err(|_| ParseError {
                    message: "qualified reference must end with a declaration name; complete the `module::item` path".into(),
                    span: name.span.cover(separator.span),
                })?
            };
            name.text.push_str("::");
            name.text.push_str(&segment.text);
            name.span = name.span.cover(segment.span);
        }
        Ok(name)
    }

    fn ident(&mut self) -> Result<Ident, ParseError> {
        match &self.current().kind {
            TokenKind::Ident(name) if name != "_" => {
                let text = name.clone();
                let span = self.bump().span;
                Ok(Ident { text, span })
            }
            _ => Err(self.error("expected an identifier")),
        }
    }

    fn at(&self, expected: &TokenKind) -> bool {
        discriminant(&self.current().kind) == discriminant(expected)
    }

    fn consume(&mut self, expected: &TokenKind) -> Option<Token> {
        self.at(expected).then(|| self.bump())
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Token, ParseError> {
        self.consume(expected).ok_or_else(|| {
            self.error(&format!(
                "expected {}, found {}",
                expected.description(),
                self.current().kind.description()
            ))
        })
    }

    fn bump(&mut self) -> Token {
        let token = self.current().clone();
        // Keep the EOF sentinel available for diagnostics after truncated input.
        if token.kind != TokenKind::Eof {
            self.pos += 1;
        }
        token
    }

    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn error(&self, message: &str) -> ParseError {
        ParseError {
            message: message.to_owned(),
            span: self.current().span,
        }
    }
}

#[cfg(test)]
mod tests;
