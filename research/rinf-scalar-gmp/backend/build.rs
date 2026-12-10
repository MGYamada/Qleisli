// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use std::env;
use std::path::PathBuf;
use std::process::Command;

fn run(command: &mut Command) {
    let status = command.status().expect("start native compiler or archiver");
    assert!(status.success(), "native build failed: {command:?}");
}

fn main() {
    println!("cargo:rerun-if-changed=mpz.c");
    for variable in ["QLEISLI_GMP_PILOT_PREFIX", "CC", "AR"] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    assert_eq!(
        env::var_os("HOST"),
        env::var_os("TARGET"),
        "build the GMP backend on its target host"
    );
    let prefix =
        PathBuf::from(env::var_os("QLEISLI_GMP_PILOT_PREFIX").expect("set the pinned GMP prefix"));
    let header = prefix.join("include/gmp.h");
    let library = prefix.join("lib/libgmp.a");
    assert!(
        prefix.is_absolute() && header.is_file() && library.is_file(),
        "expected gmp.h and libgmp.a in an explicit GMP 6.3.0 prefix"
    );
    for input in [&header, &library] {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    let object = out.join("mpz.o");
    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| "cc".into()));
    compiler
        .args([
            "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", "mpz.c", "-I",
        ])
        .arg(prefix.join("include"))
        .arg("-o")
        .arg(&object);
    if env::var_os("CARGO_FEATURE_ALLOCATION_COUNTS").is_some() {
        compiler.arg("-DQL_GMP_ALLOCATION_COUNTS");
    }
    run(&mut compiler);
    run(
        Command::new(env::var_os("AR").unwrap_or_else(|| "ar".into()))
            .arg("crs")
            .arg(out.join("libqleisli_gmp_shim.a"))
            .arg(object),
    );
    println!("cargo:rustc-link-search=native={}", out.display());
    println!(
        "cargo:rustc-link-search=native={}",
        prefix.join("lib").display()
    );
    println!("cargo:rustc-link-lib=static=qleisli_gmp_shim");
    // Keep GMP out of this crate's rlib so the executable's own link reads the
    // pinned archive, and its link map can name it.
    println!("cargo:rustc-link-lib=static:-bundle=gmp");
}
