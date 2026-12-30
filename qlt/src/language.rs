//! Isolated, bounded parsing of QLT files and documentation blocks.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{commands::Failure, measurement::Mode, target::Model};
use crate::{
    digest::sha256,
    frontend::{compile::ParsedProgram, project::Project, work},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    rc::Rc,
};

#[path = "documentation.rs"]
mod documentation;

const MAX_ASSERTIONS: usize = 256;
const MAX_EXPANDED: usize = 1024 * 1024;

pub(super) struct TestSource {
    file: String,
    source: String,
    digest: Rc<str>,
    // Zero for a standalone file, otherwise the original opening fence line.
    offset: usize,
}

pub(super) fn discover(
    files: BTreeMap<String, String>,
    project: &Project,
    root: &Path,
    doc: bool,
) -> Result<Vec<TestSource>, Failure> {
    if doc {
        return documentation::examples(project, root);
    }
    Ok(files
        .into_iter()
        .map(|(file, source)| TestSource {
            file,
            digest: Rc::from(sha256(source.as_bytes())),
            source,
            offset: 0,
        })
        .collect())
}

#[derive(Clone)]
pub(super) enum Reference {
    Permutation(Rc<[u16]>),
    Dft(u32),
    Identity(u32),
    DftProduct(u32, u32, u32),
    Distribution(Rc<[u16]>, u32),
    Cost(Cost),
}

#[derive(Clone)]
pub(super) struct Cost {
    pub mode: Mode,
    pub metric: String,
    pub comparison: &'static str,
    pub expected: u64,
}

impl Cost {
    pub(super) fn holds(&self, actual: u64) -> bool {
        match self.comparison {
            "==" => actual == self.expected,
            "<=" => actual <= self.expected,
            ">=" => actual >= self.expected,
            "<" => actual < self.expected,
            ">" => actual > self.expected,
            _ => unreachable!(),
        }
    }
}

pub(super) struct Case<'a> {
    pub file: &'a str,
    pub digest: Rc<str>,
    pub name: &'a str,
    pub line: usize,
    pub column: usize,
    pub fence: usize,
    pub parameter: Option<(&'a str, u32)>,
    pub ordinal: usize,
    pub entry: Rc<str>,
    pub arguments: Vec<u32>,
    pub reference: Reference,
}

struct Parser<'a> {
    document: &'a TestSource,
    rest: &'a str,
    parameter: Option<(&'a str, u32)>,
    functions: BTreeMap<&'a str, Rc<str>>,
    imports: BTreeSet<String>,
}

fn ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

impl<'a> Parser<'a> {
    fn skip(&mut self) {
        loop {
            self.rest = self.rest.trim_start();
            if !self.rest.starts_with("//") {
                break;
            }
            self.rest = self.rest.split_once('\n').map_or("", |(_, tail)| tail);
        }
    }

    fn eat(&mut self, word: &str) -> bool {
        self.skip();
        if let Some(rest) = self.rest.strip_prefix(word) {
            if word.bytes().last().is_some_and(ident_byte)
                && rest.bytes().next().is_some_and(ident_byte)
            {
                return false;
            }
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn position(&self) -> (usize, usize) {
        let prefix = &self.document.source[..self.document.source.len() - self.rest.len()];
        let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1 + self.document.offset;
        let column = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
        (line, column)
    }

    fn error(&self, message: impl std::fmt::Display) -> Failure {
        let (line, col) = self.position();
        Failure(
            "malformed_test",
            format!("{}:{line}:{col}: {message}", self.document.file),
        )
    }

    fn need(&mut self, word: &str) -> Result<(), Failure> {
        if self.eat(word) {
            Ok(())
        } else {
            Err(self.error(format!("expected '{word}'")))
        }
    }

    fn ident(&mut self) -> Result<&'a str, Failure> {
        self.skip();
        let len = self.rest.bytes().take_while(|&b| ident_byte(b)).count();
        if len == 0 || self.rest.as_bytes()[0].is_ascii_digit() {
            return Err(self.error("expected identifier"));
        }
        let (name, tail) = self.rest.split_at(len);
        self.rest = tail;
        Ok(name)
    }

    fn import_name(&mut self) -> Result<&'a str, Failure> {
        self.skip();
        if self.rest.starts_with('{') {
            return Err(self.error("QLT requires one import per `use` statement"));
        }
        self.ident()
    }

    fn literal(&mut self) -> Result<u64, Failure> {
        self.skip();
        let len = self.rest.bytes().take_while(u8::is_ascii_digit).count();
        let value = self.rest[..len]
            .parse()
            .map_err(|_| self.error("expected in-range decimal integer"))?;
        self.rest = &self.rest[len..];
        Ok(value)
    }

    fn number(&mut self) -> Result<u64, Failure> {
        if let Some((key, value)) = self.parameter {
            if self.eat(key) {
                return Ok(value.into());
            }
        }
        let n = self.literal()?;
        if n == 1 && self.eat("<<") {
            let parameter = self.parameter;
            let shift = match parameter {
                Some((key, value)) if self.eat(key) => value,
                _ => return Err(self.error("expected shift by the test parameter")),
            };
            return 1u64
                .checked_shl(shift)
                .ok_or_else(|| self.error("shift out of range"));
        }
        Ok(n)
    }

    fn natural(&mut self) -> Result<u32, Failure> {
        self.number()?
            .try_into()
            .map_err(|_| self.error("expected a Nat in u32 range"))
    }

    fn numbers<T: TryFrom<u64>>(&mut self) -> Result<Vec<T>, Failure> {
        self.need("[")?;
        let mut values = Vec::new();
        while !self.eat("]") {
            let n = self
                .number()?
                .try_into()
                .map_err(|_| self.error("expected in-range decimal integer"))?;
            values.push(n);
            if !self.eat(",") {
                self.need("]")?;
                break;
            }
        }
        Ok(values)
    }

    fn reference(&mut self, bindings: &BTreeMap<&str, Reference>) -> Result<Reference, Failure> {
        let name = self.ident()?;
        if !self.eat("(") {
            return bindings
                .get(name)
                .cloned()
                .ok_or_else(|| self.error("unknown reference binding"));
        }
        let reference = match name {
            "dft" if self.imports.contains("math::dft") => Reference::Dft(self.natural()?),
            "identity" if self.imports.contains("math::identity") => {
                Reference::Identity(self.natural()?)
            }
            "permutation" if self.imports.contains("math::permutation") => {
                Reference::Permutation(self.numbers()?.into())
            }
            "distribution" if self.imports.contains("sim::distribution") => {
                let weights = self.numbers()?;
                self.need(",")?;
                Reference::Distribution(weights.into(), self.natural()?)
            }
            _ => return Err(self.error("unknown or missing reference import")),
        };
        self.need(")")?;
        Ok(reference)
    }

    fn imports(&mut self, program: &ParsedProgram) -> Result<(), Failure> {
        while self.eat("use") {
            let origin = self.ident()?;
            self.need("::")?;
            let mut name = self.import_name()?;
            let mut path = name.to_owned();
            while self.eat("::") {
                name = self.import_name()?;
                path.push_str("::");
                path.push_str(name);
            }
            self.need(";")?;
            match origin {
                "qlt"
                    if matches!(
                        path.as_str(),
                        "math::dft"
                            | "math::adjoint"
                            | "math::identity"
                            | "math::permutation"
                            | "sim::distribution"
                    ) && self.imports.insert(path.clone()) => {}
                "qli" if path.contains("::") => {
                    if program.public_declaration(&path).is_none() {
                        return Err(self.error(format!("unknown or private function {path}")));
                    }
                    if self.functions.insert(name, Rc::<str>::from(path)).is_some() {
                        return Err(self.error("duplicate function import"));
                    }
                }
                _ => return Err(self.error("unknown or duplicate import")),
            }
        }
        if self.functions.is_empty() && !self.imports.contains("math::adjoint") {
            return Err(self.error("expected function and reference imports"));
        }
        Ok(())
    }

    fn parameters(&mut self) -> Result<Vec<Option<(&'a str, u32)>>, Failure> {
        if !self.eat("(") {
            return Ok(vec![None]);
        }
        let key = self.ident()?;
        self.need("in")?;
        let start = u64::from(self.natural()?);
        let inclusive = self.eat("..=");
        if !inclusive {
            self.need("..")?;
        }
        let end = u64::from(self.natural()?) + u64::from(inclusive);
        self.need(")")?;
        if end <= start {
            return Err(self.error("empty parameter range"));
        }
        if end - start > MAX_ASSERTIONS as u64 {
            return Err(Failure(
                "work_limit",
                "parameter range exceeds 256 cases".into(),
            ));
        }
        Ok((start..end).map(|n| Some((key, n as u32))).collect())
    }

    fn cost(&mut self, predicate: bool) -> Result<Reference, Failure> {
        let mode = if self.eat(",") {
            match self.ident()? {
                "logical" => Mode::Logical,
                "lifetimes" => Mode::Lifetimes,
                "clifford_t" => Mode::Target(Model::Full),
                "clifford_t_line" => Mode::Target(Model::Line),
                _ => return Err(self.error("unknown QCP profile")),
            }
        } else {
            Mode::Logical
        };
        self.need(")")?;
        self.need(".")?;
        let metric = self.ident()?.to_owned();
        let comparison = if predicate {
            ["==", "<=", ">=", "<", ">"]
                .into_iter()
                .find(|op| self.eat(op))
                .ok_or_else(|| self.error("expected a cost comparison"))?
        } else {
            self.need(",")?;
            "=="
        };
        Ok(Reference::Cost(Cost {
            mode,
            metric,
            comparison,
            expected: self.number()?,
        }))
    }

    fn product(&mut self, bindings: &BTreeMap<&str, Reference>) -> Result<Reference, Failure> {
        if !self.imports.contains("math::adjoint") {
            return Err(self.error("missing adjoint import"));
        }
        self.need("(")?;
        self.need("&")?;
        let left = self.ident()?;
        self.need(")")?;
        self.need("*")?;
        self.need("&")?;
        let right = self.ident()?;
        self.need(",")?;
        match (
            bindings.get(left),
            bindings.get(right),
            self.reference(bindings)?,
        ) {
            (Some(Reference::Dft(a)), Some(Reference::Dft(b)), Reference::Identity(n)) => {
                Ok(Reference::DftProduct(*a, *b, n))
            }
            _ => Err(self.error("expected an adjoint DFT product and identity")),
        }
    }

    fn assertion(
        &mut self,
        name: &'a str,
        ordinal: usize,
        bindings: &BTreeMap<&str, Reference>,
    ) -> Result<Case<'a>, Failure> {
        let (line, column) = self.position();
        let numerical = self.eat("assert_close");
        let predicate = !numerical && self.eat("assert");
        if !numerical && !predicate {
            self.need("assert_eq")?;
        }
        self.need("!")?;
        self.need("(")?;
        let (entry, arguments, reference) = if !predicate && !numerical && self.eat("adjoint") {
            (
                Rc::from("qlt::math::dft"),
                Vec::new(),
                self.product(bindings)?,
            )
        } else {
            let cost = !numerical && self.eat("cost");
            if !cost {
                if predicate {
                    return Err(self.error("assert! requires cost"));
                }
                self.need(if numerical { "probabilities" } else { "denote" })?;
            }
            self.need("(")?;
            let function = self.ident()?;
            let entry = self
                .functions
                .get(function)
                .cloned()
                .ok_or_else(|| self.error("function was not imported"))?;
            self.skip();
            let arguments = if self.rest.starts_with('[') {
                let args = self.numbers()?;
                if args.is_empty() {
                    return Err(self.error("empty Nat argument list"));
                }
                args
            } else {
                Vec::new()
            };
            let reference = if cost {
                self.cost(predicate)?
            } else {
                self.need(")")?;
                self.need(",")?;
                let reference = self.reference(bindings)?;
                if numerical != matches!(reference, Reference::Distribution(..)) {
                    return Err(self.error("assertion and reference profiles differ"));
                }
                reference
            };
            (entry, arguments, reference)
        };
        self.need(")")?;
        self.need(";")?;
        Ok(Case {
            file: &self.document.file,
            digest: self.document.digest.clone(),
            name,
            line,
            column,
            fence: self.document.offset,
            parameter: self.parameter,
            ordinal,
            entry,
            arguments,
            reference,
        })
    }

    fn parse(
        &mut self,
        program: &ParsedProgram,
        cases: &mut Vec<Case<'a>>,
        expanded: &mut usize,
    ) -> Result<(), Failure> {
        self.imports(program)?;
        let mut names = BTreeSet::new();
        while self.eat("#") {
            self.need("[")?;
            self.need("test")?;
            let parameters = self.parameters()?;
            self.need("]")?;
            self.need("fn")?;
            let name = self.ident()?;
            if !names.insert(name) {
                return Err(self.error("duplicate test name"));
            }
            self.need("(")?;
            if let Some((key, _)) = parameters[0] {
                self.need(key)?;
                self.need(":")?;
                self.need("usize")?;
            }
            self.need(")")?;
            self.need("{")?;
            let body = self.rest;
            for parameter in parameters {
                self.parameter = parameter;
                self.rest = body;
                let mut bindings = BTreeMap::new();
                let mut ordinal = 0;
                while !self.eat("}") {
                    if self.eat("let") {
                        let binding = self.ident()?;
                        self.need("=")?;
                        let rows = self.reference(&bindings)?;
                        self.need(";")?;
                        if parameter.is_some_and(|(key, _)| binding == key)
                            || bindings.insert(binding, rows).is_some()
                        {
                            return Err(self.error("duplicate binding"));
                        }
                        continue;
                    }
                    work::shared(
                        "suite_assertions",
                        "assertions",
                        MAX_ASSERTIONS,
                        cases.len(),
                        1,
                    );
                    if cases.len() >= MAX_ASSERTIONS {
                        return Err(Failure("work_limit", "suite exceeds 256 assertions".into()));
                    }
                    ordinal += 1;
                    cases.push(self.assertion(name, ordinal, &bindings)?);
                }
                if ordinal == 0 {
                    return Err(self.error("test has no assertions"));
                }
                let size = body.len() - self.rest.len();
                work::shared("suite_expansion", "bytes", MAX_EXPANDED, *expanded, size);
                *expanded += size;
                if *expanded > MAX_EXPANDED {
                    return Err(Failure(
                        "work_limit",
                        "expanded test bodies exceed 1 MiB".into(),
                    ));
                }
            }
            self.parameter = None;
        }
        if !self.rest.is_empty() {
            return Err(self.error("expected #[test] declaration"));
        }
        if self.document.offset > 0 && names.is_empty() {
            return Err(self.error("no tests in qlt documentation block"));
        }
        Ok(())
    }
}

pub(super) fn parse<'a>(
    files: &'a [TestSource],
    program: &ParsedProgram,
) -> Result<Vec<Case<'a>>, Failure> {
    let mut cases = Vec::new();
    let mut expanded = 0;
    for document in files {
        Parser {
            document,
            rest: &document.source,
            parameter: None,
            functions: BTreeMap::new(),
            imports: BTreeSet::new(),
        }
        .parse(program, &mut cases, &mut expanded)?;
    }
    Ok(cases)
}
