//! Direct LLVQM IR 1 assembly. The consumer infers the coefficient theory
//! from the named gates and uses its default Hadamard binding.

use super::{InteropError, profile};
use crate::AcceptedProgram;
use std::fmt::Write;

/// Export a portable, closed finite program as positional LLVQM IR 1.
///
/// This experimental adapter preserves the order of visible result bits.
/// It requires the bounded terminal profile, additionally admitting the
/// basis isometry |x⟩ ↦ |xx⟩ for a single bit. It issues no evidence about
/// the emitted bytes or any subsequent target lowering.
pub fn export_llq(program: &AcceptedProgram) -> Result<String, InteropError> {
    program
        .portable_artifact()
        .map_err(|error| InteropError::unsupported(error.to_string()))?;
    let circuit = profile::extract_llq(program)?;
    let mut text = String::from("llq 1\n");
    // Declaration order fixes the physical axes. Each starts in |0⟩.
    for wire in 0..circuit.qubits {
        writeln!(text, "qubit q{wire}").unwrap();
    }
    for op in circuit.gates {
        write!(text, "gate {}", op.gate.name()).unwrap();
        for wire in op.wires {
            write!(text, " q{wire}").unwrap();
        }
        text.push('\n');
    }
    // IR 1 exposes each measurement in file order, including non-monotone axes.
    for wire in circuit.measurements {
        writeln!(text, "measure q{wire}").unwrap();
    }
    Ok(text)
}
