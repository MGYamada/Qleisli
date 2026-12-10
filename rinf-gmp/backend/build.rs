// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn run(command: &mut Command) {
    let status = command.status().expect("start native compiler or archiver");
    assert!(status.success(), "native build failed: {command:?}");
}

fn required_path(variable: &str) -> PathBuf {
    let path = PathBuf::from(env::var_os(variable).unwrap_or_else(|| panic!("set {variable}")));
    assert!(path.is_absolute(), "{variable} must be an absolute path");
    path
}

fn main() {
    println!("cargo:rerun-if-changed=mpz.c");
    for variable in [
        "QLEISLI_GMP_PREFIX",
        "QLEISLI_GMP_RECEIPT",
        "MACOSX_DEPLOYMENT_TARGET",
        "CC",
        "AR",
    ] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    assert_eq!(
        env::var_os("HOST"),
        env::var_os("TARGET"),
        "build the GMP backend on its target host"
    );
    // Only the pinned build from scripts/build_pinned_gmp.py: its receipt names the
    // archive's size. scripts/build_paired_native.py binds the receipt's digests.
    let prefix = required_path("QLEISLI_GMP_PREFIX");
    let receipt = required_path("QLEISLI_GMP_RECEIPT");
    let header = prefix.join("include/gmp.h");
    let library = prefix.join("lib/libgmp.a");
    assert!(
        header.is_file() && library.is_file(),
        "expected gmp.h and libgmp.a in the pinned GMP 6.3.0 prefix"
    );
    let size = fs::metadata(&library).expect("read libgmp.a").len();
    let text = fs::read_to_string(&receipt).expect("read the pinned GMP receipt");
    assert!(
        text.contains("\"format\": \"qleisli.gmp-build\"")
            && text.contains(&format!("\"size\": {size}")),
        "the GMP receipt does not describe this prefix's libgmp.a"
    );
    for input in [&header, &library, &receipt] {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    let object = out.join("mpz.o");
    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| "cc".into()));
    compiler
        .args([
            "-std=c11", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-c", "mpz.c", "-I",
        ])
        .arg(prefix.join("include"))
        .arg("-o")
        .arg(&object);
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        let floor = env::var("MACOSX_DEPLOYMENT_TARGET")
            .expect("set MACOSX_DEPLOYMENT_TARGET to the macOS floor");
        compiler.arg(format!("-mmacosx-version-min={floor}"));
    }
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
