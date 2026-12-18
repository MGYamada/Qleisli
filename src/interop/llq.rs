//! LLQ 1 source for the LLVQM Lean DSL. Only fixed identifiers, named
//! gates and bounded indices from the terminal profile enter the source.

use super::{InteropError, profile};
use crate::AcceptedProgram;
use std::collections::BTreeSet;
use std::fmt::Write;

// Bound the nesting of Lean's monadic binds in both helpers and the entry
// point. At the profile limit of 4096 gates this gives 64 helper calls.
const GATES_PER_BLOCK: usize = 64;

fn wire_names<'a>(wires: impl IntoIterator<Item = &'a usize>, separator: &str) -> String {
    wires
        .into_iter()
        .map(|wire| format!("q{wire}"))
        .collect::<Vec<_>>()
        .join(separator)
}

fn emit_gates(text: &mut String, gates: &[profile::GateOp]) {
    for op in gates {
        let args = wire_names(&op.wires, ", ");
        writeln!(text, "  applyGate .{} [{args}]", op.gate.name()).unwrap();
    }
}

/// Export a portable, closed finite program as LLQ 1 Lean source.
///
/// This experimental adapter preserves the order of visible result bits.
/// The file selects `#run circuit` with a `Vector Bool` result of that width.
/// It requires the bounded terminal profile, additionally admitting the
/// basis isometry |x⟩ ↦ |xx⟩ for a single bit. It issues no evidence about
/// the emitted bytes or any subsequent target lowering.
pub fn export_llq(program: &AcceptedProgram) -> Result<String, InteropError> {
    program
        .portable_artifact()
        .map_err(|error| InteropError::unsupported(error.to_string()))?;
    let circuit = profile::extract_llq(program)?;
    let mut text = String::from("llq 1\n\n");
    let mut body = format!(
        "def circuit : Circuit (Vector Bool {}) := do\n",
        circuit.measurements.len()
    );
    // Allocation order fixes the physical axes. Each starts in |0⟩.
    for wire in 0..circuit.qubits {
        writeln!(body, "  let q{wire} ← qubit").unwrap();
    }
    if circuit.gates.len() <= GATES_PER_BLOCK {
        emit_gates(&mut body, &circuit.gates);
    } else {
        for (index, gates) in circuit.gates.chunks(GATES_PER_BLOCK).enumerate() {
            let wires: BTreeSet<_> = gates.iter().flat_map(|op| &op.wires).collect();
            let args = wire_names(wires, " ");
            writeln!(
                text,
                "private def gates{index} ({args} : Qubit) : Circuit Unit := do"
            )
            .unwrap();
            emit_gates(&mut text, gates);
            text.push('\n');
            writeln!(body, "  gates{index} {args}").unwrap();
        }
    }
    // Leave measureAll in tail position so LLVQM emits terminal slots
    // directly, in visible result order, without enumerating outcomes.
    let outputs = wire_names(&circuit.measurements, ", ");
    text.push_str(&body);
    writeln!(text, "  measureAll #v[{outputs}]\n\n#run circuit").unwrap();
    Ok(text)
}
