// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
#[path = "../../../src/bin/qleisli/digest.rs"]
mod digest;

use qleisli::exact_scalar::SparseScalar as WordScalar;
use qleisli_rinf_gmp_pilot::{SparseScalar, gmp_counts, reset_gmp_counts};
use std::{env, fs, hint::black_box, time::Instant};

fn run(label: &str, rounds: usize, mut operation: impl FnMut() -> Vec<u8>) {
    let output = operation();
    reset_gmp_counts();
    let start = Instant::now();
    for _ in 0..rounds {
        black_box(operation());
    }
    let nanos = start.elapsed().as_nanos() / rounds as u128;
    let (owners, comparisons) = gmp_counts();
    println!(
        "{label} {nanos} ns/op; {owners} owned GMP integers; {comparisons} comparison temporaries; {} output bytes; {} sha256",
        output.len(),
        digest::sha256(&output)
    );
    if label.starts_with("small/") {
        assert_eq!((owners, comparisons), (0, 0), "{label}");
    }
}

fn word_input(start: u32, end: u32) -> Vec<u8> {
    let mut wire = format!("rinfty-sparse-v1\n{}\n", end - start);
    for i in start..end {
        use std::fmt::Write as _;
        let sign = if i % 3 == 0 { -1 } else { 1 };
        writeln!(wire, "{} 8 {} {}", 2 * i + 1, sign, i % 4).unwrap();
    }
    wire.into_bytes()
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [left_file, right_file, rounds] = args.as_slice() else {
        panic!("pass the two mixed wire files and the number of repetitions");
    };
    let rounds = rounds.to_str().unwrap().parse::<usize>().unwrap();
    assert!(rounds > 0);
    println!("{rounds} repetitions per workload");

    let left = word_input(0, 24);
    let right = word_input(16, 40);
    let (old_left, old_right) = (
        WordScalar::decode_bytes(&left).unwrap(),
        WordScalar::decode_bytes(&right).unwrap(),
    );
    let (new_left, new_right) = (
        SparseScalar::decode_bytes(&left).unwrap(),
        SparseScalar::decode_bytes(&right).unwrap(),
    );
    let old_add = || {
        black_box(&old_left)
            .checked_add(black_box(&old_right))
            .unwrap()
            .encode_bytes()
    };
    let new_add = || {
        black_box(&new_left)
            .checked_add(black_box(&new_right))
            .unwrap()
            .encode_bytes()
            .unwrap()
    };
    let old_mul = || {
        black_box(&old_left)
            .checked_mul(black_box(&old_right))
            .unwrap()
            .encode_bytes()
    };
    let new_mul = || {
        black_box(&new_left)
            .checked_mul(black_box(&new_right))
            .unwrap()
            .encode_bytes()
            .unwrap()
    };
    assert_eq!(old_add(), new_add());
    assert_eq!(old_mul(), new_mul());
    run("small/add/word", rounds, old_add);
    run("small/add/hybrid", rounds, new_add);
    run("small/multiply/word", rounds, old_mul);
    run("small/multiply/hybrid", rounds, new_mul);
    run("small/codec/word", rounds, || {
        WordScalar::decode_bytes(black_box(&left))
            .unwrap()
            .encode_bytes()
    });
    run("small/codec/hybrid", rounds, || {
        SparseScalar::decode_bytes(black_box(&left))
            .unwrap()
            .encode_bytes()
            .unwrap()
    });

    let left_wire = fs::read(left_file).unwrap();
    let right_wire = fs::read(right_file).unwrap();
    let left = SparseScalar::decode_bytes(&left_wire).unwrap();
    let right = SparseScalar::decode_bytes(&right_wire).unwrap();
    run("mixed/add/hybrid", rounds, || {
        black_box(&left)
            .checked_add(black_box(&right))
            .unwrap()
            .encode_bytes()
            .unwrap()
    });
    run("mixed/multiply/hybrid", rounds, || {
        black_box(&left)
            .checked_mul(black_box(&right))
            .unwrap()
            .encode_bytes()
            .unwrap()
    });
    run("mixed/codec/hybrid", rounds, || {
        SparseScalar::decode_bytes(black_box(&left_wire))
            .unwrap()
            .encode_bytes()
            .unwrap()
    });
    for exponent in [66, 2048] {
        let input = format!("rinfty-sparse-v1\n1\n1 {exponent} 1 0\n");
        let key = SparseScalar::decode_bytes(input.as_bytes()).unwrap();
        run(&format!("{exponent}/conjugate/hybrid"), rounds, || {
            black_box(&key)
                .checked_conj()
                .unwrap()
                .encode_bytes()
                .unwrap()
        });
    }
}
