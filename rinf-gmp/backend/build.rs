// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use std::env;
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
    // Use the source build's Python standard library. Keep this crate free of
    // Rust dependencies and pass paths as arguments, never as program text.
    let prefix = required_path("QLEISLI_GMP_PREFIX");
    let receipt = required_path("QLEISLI_GMP_RECEIPT");
    let header = prefix.join("include/gmp.h");
    let library = prefix.join("lib/libgmp.a");
    assert!(
        header.is_file() && library.is_file(),
        "expected gmp.h and libgmp.a in the pinned GMP 6.3.0 prefix"
    );
    let verified = Command::new("python3")
        .args(["-I", "-S", "-c", VERIFY_LIBRARY])
        .arg(&receipt)
        .arg(&library)
        .status()
        .expect("start Python 3 to verify the pinned GMP receipt");
    assert!(
        verified.success(),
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

// The receipt is a local consistency check. Authenticating the source and
// checking the header, target and final link remain separate build steps.
const VERIFY_LIBRARY: &str = r#"
import hashlib, json, os, sys

def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate GMP receipt key")
    return obj

with open(sys.argv[1], encoding="utf-8") as stream:
    receipt = json.load(stream, object_pairs_hook=unique)
library = receipt["library"]
with open(sys.argv[2], "rb") as stream:
    valid = (receipt["format"] == "qleisli.gmp-build"
             and type(receipt["version"]) is int and receipt["version"] == 1
             and type(library["size"]) is int
             and library["size"] == os.fstat(stream.fileno()).st_size
             and library["sha256"] == hashlib.file_digest(stream, "sha256").hexdigest())
sys.exit(0 if valid else 1)
"#;
