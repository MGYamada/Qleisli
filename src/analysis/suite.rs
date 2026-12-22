//! The test language has no access to the host or mutable Qleisli bindings.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    CheckedSubject, Error, Identity,
    commands::{Failure, Report, identity, string},
    qlt, simulation,
};
use crate::{
    digest::sha256,
    frontend::{ast::StaticParamKind, compile::ParsedProgram},
    interchange::{
        json::Value,
        native::{CoefficientParadigm, Kernel},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    path::Path,
    rc::Rc,
};

const MAX_ASSERTIONS: usize = 256;

#[derive(Clone)]
enum Reference {
    Permutation(Rc<[u16]>),
    Dft(u32),
    Distribution(Rc<[u16]>, u32),
}

struct Case<'a> {
    file: &'a str,
    digest: Rc<str>,
    name: &'a str,
    line: usize,
    ordinal: usize,
    entry: Rc<str>,
    arguments: Vec<u32>,
    reference: Reference,
}

struct Parser<'a> {
    file: &'a str,
    source: &'a str,
    rest: &'a str,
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
        let prefix = &self.source[..self.source.len() - self.rest.len()];
        let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
        let column = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
        (line, column)
    }

    fn error(&self, message: impl std::fmt::Display) -> Failure {
        let (line, col) = self.position();
        Failure(
            "malformed_test",
            format!("{}:{line}:{col}: {message}", self.file),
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

    fn numbers<T: std::str::FromStr>(&mut self) -> Result<Vec<T>, Failure> {
        self.need("[")?;
        let mut values = Vec::new();
        while !self.eat("]") {
            let len = self.rest.bytes().take_while(u8::is_ascii_digit).count();
            let (n, tail) = self.rest.split_at(len);
            values.push(
                n.parse()
                    .map_err(|_| self.error("expected in-range decimal integer"))?,
            );
            self.rest = tail;
            if !self.eat(",") {
                self.need("]")?;
                break;
            }
        }
        Ok(values)
    }

    fn reference(
        &mut self,
        bindings: &BTreeMap<&str, Reference>,
        permutation: bool,
        distribution: bool,
        dft: bool,
    ) -> Result<Reference, Failure> {
        let name = self.ident()?;
        if !self.eat("(") {
            return bindings
                .get(name)
                .cloned()
                .ok_or_else(|| self.error("unknown reference binding"));
        }
        if name == "dft" && dft {
            self.skip();
            let len = self.rest.bytes().take_while(u8::is_ascii_digit).count();
            let dimension = self.rest[..len]
                .parse()
                .map_err(|_| self.error("expected decimal DFT dimension"))?;
            self.rest = &self.rest[len..];
            self.need(")")?;
            return Ok(Reference::Dft(dimension));
        }
        let values = self.numbers()?.into();
        let reference = match name {
            "permutation" if permutation => Reference::Permutation(values),
            "distribution" if distribution => {
                self.need(",")?;
                self.skip();
                let len = self.rest.bytes().take_while(u8::is_ascii_digit).count();
                let denominator = self.rest[..len]
                    .parse()
                    .map_err(|_| self.error("expected decimal denominator"))?;
                self.rest = &self.rest[len..];
                Reference::Distribution(values, denominator)
            }
            _ => return Err(self.error("unknown or missing reference import")),
        };
        self.need(")")?;
        Ok(reference)
    }

    fn parse(&mut self, program: &ParsedProgram, cases: &mut Vec<Case<'a>>) -> Result<(), Failure> {
        let mut imports = BTreeMap::new();
        let mut permutation = false;
        let mut dft = false;
        let mut distribution = false;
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
                "qlt" if path == "math::dft" && !dft => dft = true,
                "qlt" if path == "math::permutation" && !permutation => permutation = true,
                "qlt" if path == "sim::distribution" && !distribution => distribution = true,
                "qli" if path.contains("::") => {
                    if program.public_declaration(&path).is_none() {
                        return Err(self.error(format!("unknown or private function {path}")));
                    }
                    if imports.insert(name, Rc::<str>::from(path)).is_some() {
                        return Err(self.error("duplicate function import"));
                    }
                }
                _ => return Err(self.error("unknown or duplicate import")),
            }
        }
        if (!permutation && !distribution && !dft) || imports.is_empty() {
            return Err(self.error("expected function and reference imports"));
        }
        let digest = Rc::<str>::from(sha256(self.source.as_bytes()));
        let mut names = BTreeSet::new();
        while self.eat("#") {
            for word in ["[", "test", "]", "fn"] {
                self.need(word)?;
            }
            let name = self.ident()?;
            if !names.insert(name) {
                return Err(self.error("duplicate test name"));
            }
            for word in ["(", ")", "{"] {
                self.need(word)?;
            }
            let mut bindings = BTreeMap::new();
            let mut ordinal = 0;
            while !self.eat("}") {
                if self.eat("let") {
                    let binding = self.ident()?;
                    self.need("=")?;
                    let rows = self.reference(&bindings, permutation, distribution, dft)?;
                    self.need(";")?;
                    if bindings.insert(binding, rows).is_some() {
                        return Err(self.error("duplicate binding"));
                    }
                    continue;
                }
                crate::frontend::work::shared(
                    "suite_assertions",
                    "assertions",
                    MAX_ASSERTIONS,
                    cases.len(),
                    1,
                );
                if cases.len() >= MAX_ASSERTIONS {
                    return Err(Failure("work_limit", "suite exceeds 256 assertions".into()));
                }
                let line = self.position().0;
                let numerical = self.eat("assert_close");
                if !numerical {
                    self.need("assert_eq")?;
                }
                for word in [
                    "!",
                    "(",
                    if numerical { "probabilities" } else { "denote" },
                    "(",
                ] {
                    self.need(word)?;
                }
                let function = self.ident()?;
                let entry = imports
                    .get(function)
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
                self.need(")")?;
                self.need(",")?;
                let reference = self.reference(&bindings, permutation, distribution, dft)?;
                if numerical != matches!(reference, Reference::Distribution(..)) {
                    return Err(self.error("assertion and reference profiles differ"));
                }
                self.need(")")?;
                self.need(";")?;
                ordinal += 1;
                cases.push(Case {
                    file: self.file,
                    digest: digest.clone(),
                    name,
                    line,
                    ordinal,
                    entry: entry.clone(),
                    arguments,
                    reference,
                });
            }
            if ordinal == 0 {
                return Err(self.error("test has no assertions"));
            }
        }
        if !self.rest.is_empty() {
            return Err(self.error("expected #[test] declaration"));
        }
        Ok(())
    }
}

impl Case<'_> {
    fn compile(
        &self,
        program: &ParsedProgram,
        kernel: &Kernel,
        root: &Path,
    ) -> Result<CheckedSubject, Failure> {
        let decl = program
            .public_declaration(&self.entry)
            .expect("resolved test import");
        if decl
            .static_params
            .iter()
            .any(|p| p.kind != StaticParamKind::Natural)
        {
            return Err(Error::Unsupported("expected only Nat parameters").into());
        }
        if decl.static_params.len() != self.arguments.len() {
            return Err(Failure(
                "source_error",
                format!(
                    "{} expects {} Nat arguments",
                    self.entry,
                    decl.static_params.len()
                ),
            ));
        }
        let naturals = decl
            .static_params
            .iter()
            .zip(&self.arguments)
            .map(|(p, n)| (p.name.text.clone(), *n))
            .collect();
        if matches!(self.reference, Reference::Distribution(..)) {
            if !decl.params.is_empty() {
                return Err(Error::Unsupported("probabilities requires a closed function").into());
            }
            let selection = program.instantiate_ordinary_with_types(
                &self.entry,
                BTreeMap::new(),
                naturals,
                BTreeMap::new(),
            )?;
            let compiled =
                selection
                    .compile_ordinary_for_analysis(kernel)
                    .map_err(|mut error| {
                        let primary = error.primary.take();
                        Failure::from(error).located(root, primary.as_ref())
                    })?;
            let checked = compiled.program();
            let identity = super::identify(
                &selection,
                selection.entry(),
                checked.artifact(),
                checked.request(),
                checked.coefficient_paradigm(),
            )?;
            return Ok(CheckedSubject {
                identity,
                program: checked.clone(),
            });
        }
        let selection = program.instantiate(&self.entry, naturals, BTreeMap::new())?;
        CheckedSubject::compile(&selection, kernel).map_err(|error| match error {
            Error::Source(e) => Failure::source(*e, program, root),
            other => other.into(),
        })
    }

    fn evaluate(
        &self,
        program: &ParsedProgram,
        kernel: &Kernel,
        root: &Path,
        summary: &mut String,
        remaining: &mut usize,
    ) -> (bool, Value) {
        let (profile, assurance, limit) = match self.reference {
            Reference::Dft(_) => (qlt::DFT_PROFILE, "exact_comparison", qlt::MAX_WORK),
            Reference::Permutation(_) => (qlt::PROFILE, "exact_comparison", qlt::MAX_WORK),
            Reference::Distribution(..) => (
                simulation::PROFILE,
                "numerical_observation",
                simulation::LIMITS.max_execution_steps,
            ),
        };
        crate::frontend::work::begin("qlt", &self.entry, profile, "entry");
        crate::frontend::work::assertion(self.file, self.name, self.ordinal);
        let mut probabilities = Value::Null;
        let previous = *remaining;
        let mut key = Identity::new("qleisli.qlt.case.v1");
        for s in [self.file, &self.digest, self.name, profile] {
            key.add(s.as_bytes());
        }
        key.add(&(self.ordinal as u64).to_be_bytes());
        let mut subject = Value::Null;
        let mut reference = Value::Null;
        let mut used = Value::Null;
        let mut difference = Value::Null;
        let mut handoff = Value::Null;
        let result = self.compile(program, kernel, root).and_then(|checked| {
            let id = checked.identity();
            subject = identity(id);
            for field in [&id.instance_sha256, &id.artifact_sha256] {
                key.add(field.as_bytes());
            }
            key.add(
                id.native_request_sha256
                    .as_deref()
                    .unwrap_or_default()
                    .as_bytes(),
            );
            if let Reference::Distribution(weights, denominator) = &self.reference {
                reference = string(simulation::reference(weights, *denominator));
                let observation = simulation::compare(
                    &checked.program,
                    weights,
                    *denominator,
                    remaining,
                    &mut probabilities,
                )?;
                if observation.is_some() {
                    handoff = simulation::handoff(&checked.program, weights, *denominator);
                }
                return Ok(observation);
            }
            let io = checked
                .program
                .root_interface()
                .ok_or(Error::Unsupported("expected a unary unitary"))?;
            if io.input != io.output {
                return Err(Error::Unsupported("input and output basis must match").into());
            }
            let observation = match &self.reference {
                Reference::Permutation(rows) => {
                    qlt::compare_permutation(&checked, id, &io.input, rows, qlt::MAX_WORK)?
                }
                Reference::Dft(n) => qlt::compare_dft(&checked, id, &io.input, *n, qlt::MAX_WORK)?,
                Reference::Distribution(..) => unreachable!("handled by the simulation profile"),
            };
            used = Value::Number(observation.work_used as u64);
            reference = observation.reference_sha256.map_or(Value::Null, string);
            match observation.result {
                qlt::Assertion::Passed => Ok(None),
                qlt::Assertion::Failed(d) => Ok(Some((
                    d.to_string(),
                    Value::object([
                        ("input_column", Value::Number(d.input_column as u64)),
                        ("output_row", Value::Number(d.output_row as u64)),
                        ("input_basis", string(&d.input_basis)),
                        ("output_basis", string(&d.output_basis)),
                        ("actual", string(d.actual.diagnostic())),
                        ("expected", string(d.expected.diagnostic())),
                    ]),
                ))),
            }
        });
        crate::frontend::work::finish(result.is_ok());
        let (outcome, message) = match result {
            Ok(None) => ("passed", String::new()),
            Ok(Some((message, witness))) => {
                difference = witness;
                ("mismatch", message)
            }
            Err(Failure(reason, msg)) => (reason, msg),
        };
        let case_id = key.finish();
        let _ = writeln!(
            summary,
            "{}:{} {}#{} [{:.12}] {profile} {outcome}{}",
            self.file,
            self.line,
            self.name,
            self.ordinal,
            case_id,
            if message.is_empty() {
                String::new()
            } else {
                format!(": {message}")
            }
        );
        (
            outcome == "passed",
            Value::object([
                ("case_id", string(case_id)),
                ("file", string(self.file)),
                ("line", Value::Number(self.line as u64)),
                ("test", string(self.name)),
                ("assertion", Value::Number(self.ordinal as u64)),
                ("entry", string(self.entry.as_ref())),
                ("outcome", string(outcome)),
                ("message", string(message)),
                ("difference", difference),
                ("profile", string(profile)),
                ("assurance", string(assurance)),
                ("work_used", used),
                ("work_limit", Value::Number(limit as u64)),
                (
                    "simulation_steps_reserved",
                    Value::Number((previous - *remaining) as u64),
                ),
                ("probabilities", probabilities),
                ("qdb_handoff", handoff),
                (
                    "simulation",
                    if matches!(self.reference, Reference::Distribution(..)) {
                        simulation::settings()
                    } else {
                        Value::Null
                    },
                ),
                ("subject", subject),
                ("reference_sha256", reference),
            ]),
        )
    }
}

pub(super) fn run(
    files: &BTreeMap<String, String>,
    program: &ParsedProgram,
    root: &Path,
    checker: Option<&Path>,
) -> Result<Report, Failure> {
    let mut cases = Vec::new();
    for (file, source) in files {
        Parser {
            file,
            source,
            rest: source,
        }
        .parse(program, &mut cases)?;
    }
    if cases.is_empty() {
        return Err(Failure(
            "no_tests",
            "no assertions in the selected .qlt suite".into(),
        ));
    }
    let kernel = Kernel::new(Kernel::select_executable(checker)?, program.edition())
        .with_coefficient_paradigm(CoefficientParadigm::R3);
    let mut summary = String::new();
    let mut passed = 0;
    let mut results = Vec::new();
    let mut remaining = simulation::SUITE_STEPS;
    for case in &cases {
        let (ok, result) = case.evaluate(program, &kernel, root, &mut summary, &mut remaining);
        passed += usize::from(ok);
        results.push(result);
    }
    let _ = writeln!(summary, "{passed}/{} assertions passed", cases.len());
    Ok(Report {
        ok: passed == cases.len(),
        summary,
        data: Value::object([
            (
                "simulation_step_limit",
                Value::Number(simulation::SUITE_STEPS as u64),
            ),
            ("cases", Value::Array(results)),
            ("passed", Value::Number(passed as u64)),
        ]),
    })
}
