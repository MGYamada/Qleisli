//! Exact sparse-state regressions on the accepted round. No patch matrix.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{Edition, Kernel, METER, Step, TABLE, open_round, sites};
use std::collections::BTreeMap;

// All amplitudes in a run share the same denominator. Each H multiplies it
// by sqrt(2), including on branches with zero amplitude. Keep the integer
// numerators, with no renormalization when a meter is read.
type Ket = BTreeMap<usize, i64>;
const ANCILLA: usize = 1 << METER;
const EXTERNAL: usize = 1 << (METER + 1);
// Each of the four X checks has two H gates on its meter.
const ROUND_WEIGHT_FACTOR: i64 = 1 << 8;

fn mask(word: &str) -> usize {
    sites(word).into_iter().fold(0, |acc, q| acc | (1 << q))
}

fn act(state: &Ket, flips: usize, phases: usize) -> Ket {
    state
        .iter()
        .map(|(&word, &amplitude)| {
            let sign = if (word & phases).count_ones() % 2 == 0 {
                1
            } else {
                -1
            };
            (word ^ flips, sign * amplitude)
        })
        .collect()
}

fn dot(a: &Ket, b: &Ket) -> i64 {
    a.iter()
        .map(|(word, v)| v * b.get(word).copied().unwrap_or(0))
        .sum()
}

fn weight(branches: &[Ket]) -> i64 {
    branches.iter().map(|branch| dot(branch, branch)).sum()
}

fn expectation(branches: &[Ket], flips: usize, phases: usize) -> i64 {
    branches
        .iter()
        .map(|branch| dot(branch, &act(branch, flips, phases)))
        .sum()
}

// The output density is the pure input iff the complete weight agrees
// and its fidelity with that input is one. Compare by cross multiplication.
fn preserves(input: &Ket, branches: &[Ket], expected_weight: i64) -> bool {
    weight(branches) == expected_weight
        && branches
            .iter()
            .map(|branch| dot(input, branch).pow(2))
            .sum::<i64>()
            == dot(input, input) * expected_weight
}

fn hadamard(state: &Ket) -> Ket {
    let mut out = Ket::new();
    for (&word, &a) in state {
        *out.entry(word & !ANCILLA).or_default() += a;
        *out.entry(word | ANCILLA).or_default() += if word & ANCILLA == 0 { a } else { -a };
    }
    out.retain(|_, v| *v != 0);
    out
}

fn couple(state: &Ket, control: usize, target: usize) -> Ket {
    state
        .iter()
        .map(|(&word, &a)| (word ^ (((word >> control) & 1) << target), a))
        .collect()
}

fn read(state: &Ket, one: bool) -> Ket {
    state
        .iter()
        .filter_map(|(&word, &a)| ((word & ANCILLA != 0) == one).then_some((word & !ANCILLA, a)))
        .collect()
}

fn round(steps: &[Step], input: &Ket) -> BTreeMap<usize, Ket> {
    let mut histories = BTreeMap::from([(0, input.clone())]);
    for step in steps {
        let mut next = BTreeMap::new();
        for (syndrome, state) in histories {
            let output = match *step {
                Step::Prepare => {
                    assert!(state.keys().all(|word| word & ANCILLA == 0));
                    state
                }
                Step::H => hadamard(&state),
                Step::Cnot(control, target) => couple(&state, control, target),
                Step::Read(bit) => {
                    for one in [false, true] {
                        let branch = read(&state, one);
                        if !branch.is_empty() {
                            let label = syndrome | (usize::from(one) << bit);
                            assert!(next.insert(label, branch).is_none());
                        }
                    }
                    continue;
                }
            };
            next.insert(syndrome, output);
        }
        histories = next;
    }
    histories
}

fn encoded_zero() -> Ket {
    let mut zero = Ket::from([(0, 1)]);
    for word in &TABLE[..4] {
        let translated = act(&zero, mask(word), 0);
        zero.extend(translated);
    }
    assert_eq!(zero.len(), 16);
    zero
}

fn forget_logical_z(state: &Ket) -> Vec<Ket> {
    let mut joint = state.clone();
    for q in sites(TABLE[9]) {
        joint = couple(&joint, q, METER);
    }
    vec![read(&joint, false), read(&joint, true)]
}

fn assert_maximally_mixed(branches: &[Ket]) {
    // The code-space checks below justify the logical two-dimensional
    // marginal. X, Z and XZ (Y up to its phase) each have zero expectation.
    let x = mask(TABLE[8]);
    let z = mask(TABLE[9]);
    for (flips, phases) in [(x, 0), (0, z), (x, z)] {
        assert_eq!(expectation(branches, flips, phases), 0);
    }
}

// A syndrome eigenstate must have a single nonzero branch, with its full
// unnormalized density and references unchanged.
fn repeated(steps: &[Step], input: &Ket, label: usize) -> Ket {
    let mut outcomes = round(steps, input);
    assert_eq!(outcomes.len(), 1);
    let ideal = outcomes.remove(&label).expect("wrong measured syndrome");
    assert!(preserves(
        input,
        std::slice::from_ref(&ideal),
        dot(input, input) * ROUND_WEIGHT_FACTOR
    ));
    ideal
}

fn syndrome_regressions(steps: &[Step], zero: &Ket) {
    // Single-site X and Z errors anticommute with the opposite Pauli rows
    // at that site. This exercises all eight output positions.
    for q in 0..9 {
        for (x, z, opposite) in [(1 << q, 0, b'Z'), (0, 1 << q, b'X')] {
            let mut label = 0;
            for (i, word) in TABLE[..8].iter().enumerate() {
                if word.as_bytes()[q] == opposite {
                    label |= 1 << i;
                }
            }
            assert_ne!(label, 0);
            let noisy = act(zero, x, z);
            let first = repeated(steps, &noisy, label);
            repeated(steps, &first, label);
        }
    }
    // Unencoded |0...0> has sixteen equiprobable first X syndromes.
    // A second round preserves each projection with its original weight.
    let outcomes = round(steps, &Ket::from([(0, 1)]));
    assert_eq!(outcomes.len(), 16);
    for label in 0..16 {
        let branch = &outcomes[&label];
        assert_eq!(16 * dot(branch, branch), ROUND_WEIGHT_FACTOR);
        repeated(steps, branch, label);
    }
}

fn reject(steps: &[Step], ideal: &Ket, changed: &[Ket], witness: (usize, usize), after: i64) {
    let norm = dot(ideal, ideal);
    let (flips, phases) = witness;
    assert_eq!(
        expectation(std::slice::from_ref(ideal), flips, phases),
        norm
    );
    assert_eq!(weight(changed), norm);
    assert!(!preserves(ideal, changed, norm));
    assert_eq!(expectation(changed, flips, phases), after * norm);
    // Each mutation preserves every public syndrome. Check that even
    // measuring all eight generators again would miss the logical error.
    for branch in changed {
        repeated(steps, branch, 0);
    }
}

#[cfg_attr(
    not(qleisli_native_tests),
    ignore = "native-kernel gate: requires QLEISLI_KERNEL"
)]
#[test]
fn exact_round_rejects_logical_x_z_and_forgotten_z_despite_unchanged_syndromes() {
    let kernel = Kernel::selected(Edition::E2026).unwrap();
    let steps = open_round(&kernel);
    let x = mask(TABLE[8]);
    let z = mask(TABLE[9]);
    let zero = encoded_zero();
    syndrome_regressions(&steps, &zero);

    // X_L on encoded zero flips the Z_L measurement.
    let ideal = repeated(&steps, &zero, 0);
    reject(&steps, &ideal, &[act(&ideal, x, 0)], (0, z), -1);

    // Z_L on encoded plus flips the X_L measurement.
    let mut plus = zero.clone();
    plus.extend(act(&zero, x, 0));
    let ideal = repeated(&steps, &plus, 0);
    reject(&steps, &ideal, &[act(&ideal, 0, z)], (x, 0), -1);

    // (|0_L 0_E> + |1_L 1_E>)/sqrt(2). Forgetting the Z_L result
    // kills X_L tensor X_E while leaving the logical marginal unchanged.
    let mut bell = zero.clone();
    bell.extend(act(&zero, x | EXTERNAL, 0));
    let ideal = repeated(&steps, &bell, 0);
    let hidden = forget_logical_z(&ideal);
    assert_maximally_mixed(std::slice::from_ref(&ideal));
    assert_maximally_mixed(&hidden);
    for branch in &hidden {
        assert_eq!(2 * dot(branch, branch), dot(&ideal, &ideal));
    }
    reject(&steps, &ideal, &hidden, (x | EXTERNAL, 0), 0);
}
