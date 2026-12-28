//! Native completion checks and actual simulator events, independent of the outcome histogram.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;
use crate::{
    ir::{RawOp, WireId},
    sim::trace::{EVENTS, Event},
};

const PHASE: &str = "tests/fixtures/authoring_sessions/qraii-746/phase";
const GROVER: &str = "tests/fixtures/authoring_sessions/qraii-746/grover";

fn inputs(path: &str) -> (capture::Capture, Kernel) {
    let project = Project::load(Path::new(path)).unwrap();
    let kernel = Kernel::selected(project.edition()).unwrap();
    (capture::capture(project, &kernel).unwrap(), kernel)
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn actual_steps_and_release_follow_the_checked_occurrences() {
    for (path, recorded) in [
        (
            PHASE,
            r#"{"action":"inverse","occurrence":0,"operation":{"axes":[0,1],"gate":"cnot"}}"#,
        ),
        (
            GROVER,
            r#"{"action":"inverse","occurrence":0,"operation":{"axes":[0,1,2],"gate":"toffoli"}}"#,
        ),
    ] {
        let (c, k) = inputs(path);
        let candidate = json::parse(recorded.as_bytes()).unwrap();
        assert_eq!(
            search::baseline(c.problem.field("goal").unwrap()).unwrap(),
            candidate
        );
        let (program, evidence) = verify::prepare(&c, &k)
            .unwrap()
            .check(&c, &k, &candidate)
            .unwrap();
        let site = evidence.field("site").unwrap().number().unwrap() as usize;
        let RawOp::CertifiedCompute {
            function,
            use_steps,
            ancilla_wires,
            ..
        } = &program.raw().operations[site]
        else {
            panic!("erased workspace")
        };
        assert_eq!(function, &vec![0; 1 << c.n]);
        assert_eq!(ancilla_wires.len(), 1);
        assert_eq!(use_steps.len(), 16);
        assert_eq!(use_steps[..6], use_steps[10..]);
        assert!(use_steps[..6].iter().all(|s| s.controls.len() == c.n));
        assert!(use_steps[6..10].iter().all(|s| s.controls.is_empty()));
        EVENTS.set(Some(vec![]));
        let probabilities = run_closed(&program, SimulationLimits::default()).unwrap();
        let events = EVENTS.take().unwrap();
        let axes: Vec<_> = (0..=c.n).collect();
        let mut wanted: Vec<_> = use_steps
            .iter()
            .map(|s| Event::Step(axes.clone(), s.clone()))
            .collect();
        wanted.push(Event::Release(ancilla_wires[0]));
        assert_eq!(
            events
                .windows(wanted.len())
                .filter(|w| *w == wanted)
                .count(),
            1,
            "{events:?}"
        );
        assert_eq!(
            events
                .iter()
                .filter(|e| **e == Event::Release(ancilla_wires[0]))
                .count(),
            1
        );
        assert!((probabilities[&vec![true; c.n]] - 1.).abs() < 1e-12);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn native_root_rejects_missing_cleanup_erased_phase_or_reused_wire() {
    let (c, k) = inputs(PHASE);
    let candidate = search::baseline(c.problem.field("goal").unwrap()).unwrap();
    let (program, evidence) = verify::prepare(&c, &k)
        .unwrap()
        .check(&c, &k, &candidate)
        .unwrap();
    let site = evidence.field("site").unwrap().number().unwrap() as usize;
    for defect in 0..4 {
        let mut raw = program.raw().clone();
        let RawOp::CertifiedCompute {
            use_steps,
            ancilla_wires,
            ..
        } = &mut raw.operations[site]
        else {
            unreachable!()
        };
        match defect {
            0 => use_steps.truncate(10),
            1 => use_steps
                .splice(10..10, use_steps[6..10].to_vec())
                .for_each(drop),
            2 => ancilla_wires[0] = WireId(0),
            _ => raw.operations.insert(site, raw.operations[site].clone()),
        }
        assert!(k.accept_raw(raw).is_err(), "defect {defect}");
    }
}
