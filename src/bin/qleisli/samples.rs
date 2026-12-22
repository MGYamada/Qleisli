use qleisli::AcceptedProgram;
use qleisli::frontend::diagnostic::Diagnostic;
use qleisli::sim::{Sample, SampleError, SampleLimits, SimulationError, SplitMix64, sample_closed};

const MAX_AGGREGATE_STEPS: u64 = 10_000_000;

pub(super) fn collect(
    program: &AcceptedProgram,
    shots: u64,
    seed: u64,
) -> Result<(Vec<Sample>, u64), Diagnostic> {
    collect_with_budget(
        program,
        shots,
        seed,
        MAX_AGGREGATE_STEPS,
        SampleLimits::default(),
    )
}

fn collect_with_budget(
    program: &AcceptedProgram,
    shots: u64,
    seed: u64,
    max_steps: u64,
    per_shot: SampleLimits,
) -> Result<(Vec<Sample>, u64), Diagnostic> {
    let mut random = SplitMix64::new(seed);
    let mut result = Vec::new();
    let mut total = 0;
    for completed in 0..shots {
        let remaining = max_steps - total;
        let per_shot_steps = per_shot.max_execution_steps as u64;
        let limits = SampleLimits {
            max_execution_steps: remaining.min(per_shot_steps) as usize,
            ..per_shot
        };
        let _shot = qleisli::frontend::work::shot(
            max_steps as usize,
            total as usize,
            Some(per_shot.max_execution_steps),
        );
        let sample = sample_closed(program, &mut random, limits).map_err(|error| {
            let code = match &error {
                SampleError::Limit(_) => "limit",
                SampleError::RandomSource(_) => "random_source",
                SampleError::Numerical(_) => "numerical",
                _ => "simulation",
            };
            let message = match &error {
                SampleError::Limit(SimulationError::ExecutionLimit { .. })
                    if remaining <= per_shot_steps =>
                {
                    format!(
                        "sampling exceeds the aggregate execution budget of {max_steps} steps after completing {completed} of {shots} requested shots"
                    )
                }
                SampleError::Limit(SimulationError::ExecutionLimit { .. }) => {
                    format!("{error} on shot {} of {shots}", completed + 1)
                }
                _ => error.to_string(),
            };
            super::source_commands::failure(code, message)
        })?;
        total += sample.execution_steps;
        result.push(sample);
    }
    Ok((result, total))
}

#[cfg(test)]
mod tests {
    use super::*;
    use qleisli::ir::*;
    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn aggregate_failure_does_not_return_earlier_shots() {
        let p = qleisli::interchange::native::Kernel::selected(qleisli::edition::Edition::E2026)
            .unwrap()
            .accept_raw(RawProgram {
                quantum_inputs: vec![],
                classical_inputs: vec![],
                operations: vec![RawOp::ClassicalConst {
                    value: true,
                    output: ClassicalId(0),
                }],
                quantum_outputs: vec![],
                classical_outputs: vec![ClassicalId(0)],
                declared_effect: Effect::Observe,
            })
            .unwrap();
        let per_shot = SampleLimits::default();
        assert_eq!(collect_with_budget(&p, 2, 0, 2, per_shot).unwrap().1, 2);
        let error = collect_with_budget(&p, 3, 0, 2, per_shot).unwrap_err();
        assert_eq!(error.code, "limit");
        assert_eq!(
            error.message,
            "sampling exceeds the aggregate execution budget of 2 steps after completing 2 of 3 requested shots"
        );

        let capped_shot = SampleLimits {
            max_execution_steps: 0,
            ..per_shot
        };
        let error = collect_with_budget(&p, 2, 0, 2, capped_shot).unwrap_err();
        assert_eq!(error.code, "limit");
        assert_eq!(
            error.message,
            "simulation exceeds the 0-step execution limit on shot 1 of 2"
        );
    }
}
