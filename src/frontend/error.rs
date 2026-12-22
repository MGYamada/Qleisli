//! Shared preparation diagnostics; profile-specific conversions stay in adapters.
use super::{ast::Span, diagnostic::SourceLocation};
use std::fmt;

pub(super) type Result<T> = std::result::Result<T, Error>;

/// A preparation failure, with a half-open byte span in the retained module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub(super) code: &'static str,
    pub(super) module: Option<String>,
    pub(super) span: Span,
    pub(super) message: String,
    pub(super) boundary: Option<super::diagnostic::DiagnosticBoundary>,
    pub(super) location: Option<Box<SourceLocation>>,
    pub(super) first_move: Option<Box<(Span, Option<SourceLocation>)>>,
}
impl Error {
    pub(in crate::frontend) fn new(
        code: &'static str,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        Self {
            code,
            module: None,
            span,
            message: message.into(),
            boundary: None,
            location: None,
            first_move: None,
        }
    }
    pub(super) fn in_module(mut self, module: &str) -> Self {
        if self.module.is_none() {
            self.module = Some(module.into());
        }
        self
    }
    pub(super) fn with_location(mut self, location: Option<SourceLocation>) -> Self {
        self.location = location.map(Box::new);
        self
    }

    /// Location validated against the retained original bytes.
    pub fn location(&self) -> Option<&SourceLocation> {
        self.location.as_deref()
    }

    /// The earlier move in the same retained module, including in-memory source.
    pub fn move_span(&self) -> Option<Span> {
        self.first_move.as_ref().map(|site| site.0)
    }

    /// The earlier move with coordinates when the module has a source path.
    pub fn move_location(&self) -> Option<&SourceLocation> {
        self.first_move.as_ref()?.1.as_ref()
    }

    pub fn code(&self) -> &str {
        self.code
    }
    pub fn module(&self) -> Option<&str> {
        self.module.as_deref()
    }
    pub fn span(&self) -> Span {
        self.span
    }
    pub fn message(&self) -> &str {
        &self.message
    }
    pub fn boundary(&self) -> Option<super::diagnostic::DiagnosticBoundary> {
        self.boundary
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let module = self.module.as_deref().unwrap_or("<source>");
        write!(
            f,
            "{module}:{}..{}: {}: {}",
            self.span.start, self.span.end, self.code, self.message
        )?;
        if let Some(first) = self.move_span() {
            write!(
                f,
                " ({module}:{}..{}: classical value moved here)",
                first.start, first.end
            )?;
        }
        Ok(())
    }
}
impl std::error::Error for Error {}
