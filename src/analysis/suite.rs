//! The test language has no access to the host or mutable Qleisli bindings.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    CheckedSubject, Error, Identity, SubjectIdentity,
    commands::{Failure, Report, identity, profile_entry, string},
    measurement::Mode,
    qcp, qlt, simulation,
    test_language::{self, Case, Cost, Reference, TestSource},
};
use crate::{
    contract::exact::Budget,
    frontend::{ast::StaticParamKind, compile::ParsedProgram, project::Project, work},
    interchange::{
        json::Value,
        native::{CoefficientParadigm, Kernel},
    },
};
use std::{collections::BTreeMap, fmt::Write, path::Path};

const EXACT_WORK: usize = 10 * qlt::MAX_WORK;
const COST_WORK: usize = 128 * qcp::MAX_WORK;
type Outcome = Result<Option<(String, Value)>, Failure>;

struct Suite<'a> {
    program: &'a ParsedProgram,
    project: &'a Project,
    root: &'a Path,
    path: &'a Path,
    kernel: Kernel,
    exact_used: usize,
    cost_reserved: usize,
    simulation_left: usize,
}

struct Evidence {
    key: Identity,
    subject: Value,
    reference: Value,
    used: Value,
    cost: Value,
    probabilities: Value,
    handoff: Value,
}

impl Evidence {
    fn bind(&mut self, id: &SubjectIdentity) {
        self.subject = identity(id);
        for field in [&id.instance_sha256, &id.artifact_sha256] {
            self.key.add(field.as_bytes());
        }
        self.key.add(
            id.native_request_sha256
                .as_deref()
                .unwrap_or_default()
                .as_bytes(),
        );
    }

    fn exact(&mut self, assertion: qlt::Assertion, reference: Option<String>) -> Outcome {
        self.reference = reference.map_or(Value::Null, string);
        match assertion {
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
    }
}

impl Case<'_> {
    fn naturals(&self, program: &ParsedProgram) -> Result<BTreeMap<String, u32>, Failure> {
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
        Ok(naturals)
    }

    fn compile(&self, suite: &Suite<'_>) -> Result<CheckedSubject, Failure> {
        let program = suite.program;
        let root = suite.root;
        let kernel = &suite.kernel;
        let naturals = self.naturals(program)?;
        if matches!(self.reference, Reference::Distribution(..)) {
            let decl = program
                .public_declaration(&self.entry)
                .expect("resolved test import");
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

    fn measure(&self, cost: &Cost, suite: &mut Suite<'_>, evidence: &mut Evidence) -> Outcome {
        // Reserve the full per-call allowance before native selection, even on failure.
        let amount = if matches!(cost.mode, Mode::Target(_)) {
            2 * qcp::MAX_WORK
        } else {
            qcp::MAX_WORK
        };
        work::shared(
            "suite_cost",
            "reserved_units",
            COST_WORK,
            suite.cost_reserved,
            amount,
        );
        if suite.cost_reserved + amount > COST_WORK {
            return Err(Failure(
                "work_limit",
                "suite QCP evaluation budget exhausted".into(),
            ));
        }
        suite.cost_reserved += amount;
        let measurement = profile_entry(
            suite.program,
            suite.project,
            &self.entry,
            self.naturals(suite.program)?,
            suite.path,
            CoefficientParadigm::R3,
            cost.mode,
        )?;
        evidence.bind(&measurement.subject);
        let mut fields = BTreeMap::from([
            ("mode".into(), string(cost.mode.name())),
            ("profile".into(), string(measurement.profile)),
            ("metric".into(), string(&cost.metric)),
            ("comparison".into(), string(cost.comparison)),
            ("expected".into(), Value::Number(cost.expected)),
        ]);
        let mut used = measurement.work_used;
        let values = match measurement.target {
            Some((model, mapped)) => {
                fields.insert("model".into(), string(model.id()));
                let mapped = match mapped {
                    Ok(m) => m,
                    Err(failure) => {
                        evidence.cost = Value::Object(fields);
                        return Err(failure);
                    }
                };
                evidence.key.add(mapped.binding.as_bytes());
                fields.insert("artifact_sha256".into(), string(mapped.digest));
                fields.insert("binding_sha256".into(), string(mapped.binding));
                used += mapped.counts["gate_count"] as usize;
                mapped.counts
            }
            None => measurement.counts,
        };
        evidence.used = Value::Number(used as u64);
        let Some(&value) = values.get(cost.metric.as_str()) else {
            evidence.cost = Value::Object(fields);
            return Err(Failure(
                "unsupported",
                format!(
                    "metric {} is unavailable for {}",
                    cost.metric,
                    cost.mode.name()
                ),
            ));
        };
        fields.insert("actual".into(), Value::Number(value));
        evidence.cost = Value::Object(fields);
        if cost.holds(value) {
            return Ok(None);
        }
        Ok(Some((
            format!(
                "{} is {value}, expected {} {}",
                cost.metric, cost.comparison, cost.expected
            ),
            evidence.cost.clone(),
        )))
    }

    fn compare(
        &self,
        suite: &mut Suite<'_>,
        evidence: &mut Evidence,
        budget: &mut Budget,
    ) -> Outcome {
        if let Reference::DftProduct(a, b, n) = self.reference {
            let (assertion, digest) = qlt::dft_product(a, b, n, budget)?;
            return evidence.exact(assertion, Some(digest));
        }
        let checked = self.compile(suite)?;
        let id = checked.identity();
        evidence.bind(id);
        if let Reference::Distribution(weights, denominator) = &self.reference {
            evidence.reference = string(simulation::reference(weights, *denominator));
            let observation = simulation::compare(
                &checked.program,
                weights,
                *denominator,
                &mut suite.simulation_left,
                &mut evidence.probabilities,
            )?;
            if observation.is_some() {
                evidence.handoff = simulation::handoff(&checked.program, weights, *denominator);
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
        let rows;
        let expected = match &self.reference {
            Reference::Permutation(rows) => qlt::Reference::Permutation(rows),
            Reference::Identity(n) => {
                if *n > 1 << qlt::MAX_BITS {
                    return Err(Error::Unsupported("identity exceeds six bits").into());
                }
                rows = (0..*n as u16).collect::<Vec<_>>();
                qlt::Reference::Permutation(&rows)
            }
            Reference::Dft(n) => qlt::Reference::Dft(*n),
            _ => unreachable!("handled by another profile"),
        };
        let observation = qlt::compare(&checked, id, &io.input, expected, budget)?;
        evidence.exact(observation.result, observation.reference_sha256)
    }

    fn evaluate(&self, suite: &mut Suite<'_>, summary: &mut String) -> (bool, Value) {
        let (profile, assurance, limit) = match &self.reference {
            Reference::Dft(_) => (qlt::DFT_PROFILE, "exact_comparison", qlt::MAX_WORK),
            Reference::DftProduct(..) => ("dft-product-r3-v1", "reference_only", qlt::MAX_WORK),
            Reference::Permutation(_) | Reference::Identity(_) => {
                (qlt::PROFILE, "exact_comparison", qlt::MAX_WORK)
            }
            Reference::Cost(cost) => (
                "qcp-cost-v1",
                "structural_measurement",
                if matches!(cost.mode, Mode::Target(_)) {
                    2 * qcp::MAX_WORK
                } else {
                    qcp::MAX_WORK
                },
            ),
            Reference::Distribution(..) => (
                simulation::PROFILE,
                "numerical_observation",
                simulation::LIMITS.max_execution_steps,
            ),
        };
        let name = match self.parameter {
            Some((key, value)) => format!("{}[{key}={value}]", self.name),
            None => self.name.to_owned(),
        };
        work::begin("qlt", &self.entry, profile, "entry");
        work::assertion(self.file, &name, self.ordinal);
        let previous = suite.simulation_left;
        let mut key = Identity::new("qleisli.qlt.case.v1");
        for s in [self.file, &self.digest, self.name, profile] {
            key.add(s.as_bytes());
        }
        key.add(&(self.ordinal as u64).to_be_bytes());
        if self.fence != 0 {
            key.add(b"doc");
            key.add(&(self.fence as u64).to_be_bytes());
        }
        let parameter = if let Some((name, value)) = self.parameter {
            key.add(b"parameter");
            key.add(name.as_bytes());
            key.add(&value.to_be_bytes());
            Value::object([
                ("name", string(name)),
                ("value", Value::Number(value.into())),
            ])
        } else {
            Value::Null
        };
        let mut evidence = Evidence {
            key,
            subject: Value::Null,
            reference: Value::Null,
            used: Value::Null,
            cost: Value::Null,
            probabilities: Value::Null,
            handoff: Value::Null,
        };
        let exact_limit = qlt::MAX_WORK.min(EXACT_WORK - suite.exact_used);
        let result = match &self.reference {
            Reference::Cost(cost) => self.measure(cost, suite, &mut evidence),
            Reference::Distribution(..) => self.compare(suite, &mut evidence, &mut Budget::new(0)),
            _ if exact_limit == 0 => Err(Failure(
                "work_limit",
                "suite exact evaluation budget exhausted".into(),
            )),
            _ => {
                let mut budget = Budget::new(exact_limit).observed("qlt_comparison");
                let result = self.compare(suite, &mut evidence, &mut budget);
                let spent = exact_limit - budget.remaining();
                work::shared("suite_exact", "units", EXACT_WORK, suite.exact_used, spent);
                suite.exact_used += spent;
                evidence.used = Value::Number(spent as u64);
                result
            }
        };
        work::finish(result.is_ok());
        let mut difference = Value::Null;
        let (outcome, message) = match result {
            Ok(None) => ("passed", String::new()),
            Ok(Some((message, witness))) => {
                difference = witness;
                ("mismatch", message)
            }
            Err(Failure(reason, msg)) => (reason, msg),
        };
        let case_id = evidence.key.finish();
        let column = if self.fence > 0 {
            format!(":{}", self.column)
        } else {
            String::new()
        };
        let _ = writeln!(
            summary,
            "{}:{}{column} {name}#{} [{:.12}] {profile} {outcome}{}",
            self.file,
            self.line,
            self.ordinal,
            case_id,
            if message.is_empty() {
                String::new()
            } else {
                format!(": {message}")
            }
        );
        // QDB compares complete numerical cases. Keep the original shape
        // for an ordinary assertion and add fields only for new syntax.
        let mut fields = vec![
            ("case_id", string(case_id)),
            ("file", string(self.file)),
            ("line", Value::Number(self.line as u64)),
            ("test", string(self.name)),
            ("assertion", Value::Number(self.ordinal as u64)),
            (
                "entry",
                if matches!(self.reference, Reference::DftProduct(..)) {
                    Value::Null
                } else {
                    string(self.entry.as_ref())
                },
            ),
            ("outcome", string(outcome)),
            ("message", string(message)),
            ("difference", difference),
            ("profile", string(profile)),
            ("assurance", string(assurance)),
            ("work_used", evidence.used),
            ("work_limit", Value::Number(limit as u64)),
            (
                "simulation_steps_reserved",
                Value::Number((previous - suite.simulation_left) as u64),
            ),
            ("probabilities", evidence.probabilities),
            ("qdb_handoff", evidence.handoff),
            (
                "simulation",
                if matches!(self.reference, Reference::Distribution(..)) {
                    simulation::settings()
                } else {
                    Value::Null
                },
            ),
            ("subject", evidence.subject),
            ("reference_sha256", evidence.reference),
        ];
        if self.fence > 0 {
            fields.push(("column", Value::Number(self.column as u64)));
            fields.push(("doc_fence_line", Value::Number(self.fence as u64)));
        }
        if self.parameter.is_some() {
            fields.push(("parameter", parameter));
        }
        if matches!(self.reference, Reference::Cost(_)) {
            fields.push(("cost", evidence.cost));
        }
        (outcome == "passed", Value::object(fields))
    }
}

pub(super) fn run(
    files: &[TestSource],
    program: &ParsedProgram,
    project: &Project,
    root: &Path,
    checker: Option<&Path>,
) -> Result<Report, Failure> {
    let cases = test_language::parse(files, program)?;
    if cases.is_empty() {
        return Err(Failure(
            "no_tests",
            "no assertions in the selected .qlt suite".into(),
        ));
    }
    let path = Kernel::select_executable(checker)?;
    let mut suite = Suite {
        program,
        project,
        root,
        path: &path,
        kernel: Kernel::new(&path, program.edition())
            .with_coefficient_paradigm(CoefficientParadigm::R3),
        exact_used: 0,
        cost_reserved: 0,
        simulation_left: simulation::SUITE_STEPS,
    };
    let mut summary = String::new();
    let mut passed = 0;
    let mut results = Vec::new();
    for case in &cases {
        let (ok, result) = case.evaluate(&mut suite, &mut summary);
        passed += usize::from(ok);
        results.push(result);
    }
    let _ = writeln!(summary, "{passed}/{} assertions passed", cases.len());
    Ok(Report {
        ok: passed == cases.len(),
        summary,
        data: Value::object([
            ("exact_work_limit", Value::Number(EXACT_WORK as u64)),
            ("exact_work_used", Value::Number(suite.exact_used as u64)),
            ("cost_work_limit", Value::Number(COST_WORK as u64)),
            (
                "cost_work_reserved",
                Value::Number(suite.cost_reserved as u64),
            ),
            (
                "simulation_step_limit",
                Value::Number(simulation::SUITE_STEPS as u64),
            ),
            ("cases", Value::Array(results)),
            ("passed", Value::Number(passed as u64)),
        ]),
    })
}
