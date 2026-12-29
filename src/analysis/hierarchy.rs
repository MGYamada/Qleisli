//! Structural measurements from the compact implementation table, excluding proof nodes.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{
    Error,
    commands::{Failure, Report, identity, string},
    identify, qcp,
};
use crate::{
    contract::{DEFAULT_EXACT_WORK, exact::Budget},
    frontend::compile::{ElaboratedProgram, Instantiation},
    interchange::{
        hierarchical,
        json::{self, Value},
        native::{CoefficientParadigm, Kernel},
    },
};
use std::{collections::BTreeMap, path::Path};

const PROFILE: &str = "hierarchy-logical-v1";

#[derive(Default, Clone, Copy, Debug)]
struct Counts {
    primitives: u64,
    controls: u64,
    calls: u64,
    repeats: u64,
    iterations: u64,
}

impl Counts {
    // Charge and summarize one stored edge, even when its multiplicity is zero.
    fn edge(
        &mut self,
        table: &[Counts],
        child: &Value,
        n: u64,
        budget: &mut Budget,
    ) -> Result<(), Failure> {
        charge(budget, 1)?;
        let child = table
            .get(index(child)?)
            .ok_or_else(|| Failure("artifact_error", "expected a preceding definition".into()))?;
        let add = |total: u64, delta: u64| {
            delta
                .checked_mul(n)
                .and_then(|d| total.checked_add(d))
                .ok_or_else(overflow)
        };
        self.primitives = add(self.primitives, child.primitives)?;
        self.controls = add(self.controls, child.controls)?;
        self.calls = add(self.calls, child.calls)?
            .checked_add(n)
            .ok_or_else(overflow)?;
        self.repeats = add(self.repeats, child.repeats)?;
        self.iterations = add(self.iterations, child.iterations)?;
        Ok(())
    }
}

fn charge(budget: &mut Budget, amount: usize) -> Result<(), Failure> {
    budget.charge(amount).map_err(|_| Error::WorkLimit.into())
}

fn overflow() -> Failure {
    Failure("overflow", "logical count exceeds u64".into())
}

fn index(v: &Value) -> Result<usize, Failure> {
    usize::try_from(v.number()?).map_err(|_| overflow())
}

fn leaf(
    body: &Value,
    definition: usize,
    stored: &mut Vec<Value>,
    budget: &mut Budget,
) -> Result<Counts, Failure> {
    let raw = json::parse(body.field("program")?.text()?.as_bytes())?;
    let programs = raw.field("programs")?.array()?;
    let root = programs
        .get(index(raw.field("root")?)?)
        .ok_or_else(|| Failure("artifact_error", "missing Raw root".into()))?;
    let operations = root.field("operations")?.array()?;
    charge(budget, operations.len())?;
    let mut counts = Counts::default();
    for (position, op) in operations.iter().enumerate() {
        let gate = match op.field("tag")?.text()? {
            "gate" => op.field("gate")?.text()?,
            "cnot" => {
                counts.controls += 1;
                "cnot"
            }
            "toffoli" => {
                counts.controls += 2;
                "toffoli"
            }
            "split" | "join" | "pack_unit" | "unpack_unit" => continue,
            "apply_unitary" => {
                // The checked scalar leaf acts on no axes. A controlled
                // wrapper must preserve its relative phase as well.
                if let [step] = op.field("steps")?.array()? {
                    let action = step.field("action")?;
                    if step.field("controls")?.array()?.is_empty()
                        && action.field("tag")?.text()? == "monomial"
                        && action.field("indices")?.array()?.is_empty()
                    {
                        return Err(Error::Unsupported(qcp::SCALAR_ACTION).into());
                    }
                }
                return Err(Error::Unsupported("unsupported logical leaf operation").into());
            }
            _ => return Err(Error::Unsupported("unsupported logical leaf operation").into()),
        };
        counts.primitives += 1;
        stored.push(Value::object([
            ("definition", Value::Number(definition as u64)),
            ("operation", Value::Number(position as u64)),
            ("gate", string(gate)),
        ]));
    }
    Ok(counts)
}

struct Metrics {
    total: Counts,
    definitions: usize,
    stored_primitives: Vec<Value>,
    definition_counts: BTreeMap<String, u64>,
    width: usize,
}

fn measure(checked: &hierarchical::NativeChecked, budget: &mut Budget) -> Result<Metrics, Failure> {
    let graph = json::parse(checked.payload())?;
    let definitions = graph.field("definitions")?.array()?;
    charge(budget, definitions.len())?;
    let mut table = Vec::with_capacity(definitions.len());
    // Record one row per stored primitive during the budgeted walk. A
    // reference or a repeat never copies the rows for its children.
    let mut stored_primitives = Vec::new();
    let mut definition_counts = BTreeMap::new();
    for (definition, node) in definitions.iter().enumerate() {
        let body = node.field("body")?;
        let tag = body.field("tag")?.text()?;
        let mut counts = Counts::default();
        match tag {
            "structural" | "rewire" => {}
            "leaf" => {
                counts = leaf(body, definition, &mut stored_primitives, budget)?;
            }
            "dyadic_phase" => {
                counts.primitives = 1;
                stored_primitives.push(Value::object([
                    ("definition", Value::Number(definition as u64)),
                    ("gate", string(tag)),
                    ("j", Value::Number(body.field("j")?.number()?)),
                    ("k", Value::Number(body.field("k")?.number()?)),
                ]));
            }
            "sequence" => {
                for child in body.field("children")?.array()? {
                    counts.edge(&table, child, 1, budget)?;
                }
            }
            "tensor" => {
                for side in ["left", "right"] {
                    counts.edge(&table, body.field(side)?, 1, budget)?;
                }
            }
            "inverse" | "control" | "repeat" => {
                counts.controls = u64::from(tag == "control");
                let times = if tag == "repeat" {
                    counts.repeats = 1;
                    counts.iterations = body.field("count")?.number()?;
                    counts.iterations
                } else {
                    1
                };
                counts.edge(&table, body.field("definition")?, times, budget)?;
            }
            _ => return Err(Error::Unsupported("unsupported hierarchy node").into()),
        }
        *definition_counts.entry(tag.to_owned()).or_default() += 1;
        table.push(counts);
    }
    let root = index(graph.field("entry")?.field("implementation")?)?;
    let total = *table
        .get(root)
        .ok_or_else(|| Failure("artifact_error", "missing implementation".into()))?;
    let ports = definitions[root]
        .field("interface")?
        .field("inputs")?
        .field("quantum")?
        .array()?;
    charge(budget, ports.len())?;
    let mut width = 0;
    for port in ports {
        let bits = port.field("axes")?.array()?.len();
        charge(budget, bits)?;
        width += bits;
    }
    Ok(Metrics {
        total,
        definitions: definitions.len(),
        stored_primitives,
        definition_counts,
        width,
    })
}

type Checked = (
    hierarchical::NativeChecked,
    super::SubjectIdentity,
    usize,
    usize,
);

pub(super) fn checked_source(
    selection: &Instantiation,
    path: &Path,
    root_dir: &Path,
    paradigm: CoefficientParadigm,
) -> Result<Checked, Failure> {
    let source = selection
        .elaborate_with_sparse_phases()
        .map_err(|e| Failure::source(e, selection.program(), root_dir))?;
    check_elaborated(&source, path, root_dir, paradigm)
}

fn check_elaborated(
    source: &ElaboratedProgram,
    path: &Path,
    root_dir: &Path,
    paradigm: CoefficientParadigm,
) -> Result<Checked, Failure> {
    let selection = source.instantiation();
    let kernel =
        Kernel::new(path, selection.program().edition()).with_coefficient_paradigm(paradigm);
    let diagnostic = |e| Failure::source(e, selection.program(), root_dir);
    let mut source_budget =
        Budget::new(DEFAULT_EXACT_WORK).for_entry_checks(selection.entry_only());
    let contracted = source
        .has_function_contracts()
        .then(|| source.check_function_contracts(&kernel, &mut source_budget))
        .transpose()
        .map_err(diagnostic)?;
    let source = contracted.as_ref().unwrap_or(source);
    let root = &source.definitions()[source.root()];
    if root.effect() != "unitary" {
        return Err(Error::Unsupported("expected a pure unitary hierarchy").into());
    }
    let proposal = if source.has_operation_meanings() {
        source
            .check_operation_meanings(&kernel, &mut source_budget)
            .map_err(diagnostic)?
            .lower_composition_hierarchy()
    } else {
        source.lower_composition_hierarchy(source.has_control_obligations())
    }
    .map_err(diagnostic)?;
    if proposal.is_instrument() {
        return Err(Error::Unsupported("instrument profiling is unavailable").into());
    }
    let checked = proposal
        .check_pure_in_paradigm_with_native(
            &hierarchical::Kernel::new(path, source.edition()),
            proposal.comparison_request(),
            paradigm,
        )
        .map_err(diagnostic)?;
    let id = identify(
        selection,
        root.path(),
        checked.payload(),
        checked.request(),
        checked.coefficient_paradigm(),
    )?;
    let call_sites = root
        .steps()
        .iter()
        .filter(|s| s.called_definition().is_some())
        .count();
    Ok((checked, id, root.steps().len(), call_sites))
}

pub(super) fn profile(
    source: &ElaboratedProgram,
    path: &Path,
    root_dir: &Path,
    paradigm: CoefficientParadigm,
    target: bool,
) -> Result<Report, Failure> {
    let (checked, id, steps, call_sites) = check_elaborated(source, path, root_dir, paradigm)?;
    let mut budget = Budget::new(qcp::MAX_WORK).observed("qcp_logical");
    let m = measure(&checked, &mut budget).map_err(|failure| {
        failure.locate_scalar(root_dir, || {
            let step = source
                .definitions()
                .iter()
                .flat_map(|d| d.steps())
                .find(|s| {
                    s.primitive_identity()
                        == Some(crate::frontend::core::PrimitiveId::GlobalPhaseEighth)
                })?;
            source
                .instantiation()
                .program()
                .source_location(step.module(), step.span())
        })
    })?;
    charge(&mut budget, steps)?;

    let used = qcp::MAX_WORK - budget.remaining();
    let c = m.total;
    let summary = format!(
        "{} ({PROFILE})\ncoefficient paradigm: {}\nlogical width: {}\nprimitive operations: {} ({} stored)\ncontrols: {}\ndefinition calls: {} ({} direct source calls in entry)\nrepetitions: {} ({} iterations)\ncompact definitions: {}\nanalysis work: {used}/{}\ntarget T count: unavailable without decomposition\n",
        id.entry,
        paradigm.as_str(),
        m.width,
        c.primitives,
        m.stored_primitives.len(),
        c.controls,
        c.calls,
        call_sites,
        c.repeats,
        c.iterations,
        m.definitions,
        qcp::MAX_WORK
    );
    let data = Value::object([
        ("profile", string(PROFILE)),
        ("assurance", string("structural_measurement")),
        ("subject", identity(&id)),
        ("logical_width", Value::Number(m.width as u64)),
        ("primitive_operations", Value::Number(c.primitives)),
        (
            "stored_primitive_operations",
            Value::Number(m.stored_primitives.len() as u64),
        ),
        ("stored_primitives", Value::Array(m.stored_primitives)),
        (
            "stored_definition_counts",
            Value::object(
                m.definition_counts
                    .into_iter()
                    .map(|(tag, count)| (tag, Value::Number(count))),
            ),
        ),
        ("controls", Value::Number(c.controls)),
        ("definition_calls", Value::Number(c.calls)),
        ("entry_source_call_sites", Value::Number(call_sites as u64)),
        ("repetitions", Value::Number(c.repeats)),
        ("iterations", Value::Number(c.iterations)),
        ("compact_definitions", Value::Number(m.definitions as u64)),
        ("work_used", Value::Number(used as u64)),
        ("work_limit", Value::Number(qcp::MAX_WORK as u64)),
        ("target_t_count", Value::Null),
        ("target_t_count_reason", string("no target decomposition")),
    ]);
    let mut report = Report {
        ok: true,
        summary,
        data,
    };
    if target {
        super::target::attach(&mut report, &checked)?;
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_edges_charge_once_and_overflow_is_a_refusal() {
        let table = [Counts {
            primitives: u64::MAX,
            ..Counts::default()
        }];
        let child = Value::Number(0);
        let mut budget = Budget::new(2);
        let mut counts = Counts::default();
        assert!(counts.edge(&table, &child, 0, &mut budget).is_ok());
        assert_eq!((counts.calls, counts.primitives), (0, 0));
        assert!(matches!(
            counts.edge(&table, &child, 2, &mut budget),
            Err(Failure("overflow", _))
        ));
        assert!(matches!(
            counts.edge(&table, &child, 1, &mut budget),
            Err(Failure("work_limit", _))
        ));
    }
}
