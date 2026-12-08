// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
fn main() {
    println!("cargo:rustc-check-cfg=cfg(qleisli_native_tests)");
    println!("cargo:rustc-check-cfg=cfg(qleisli_wide_rinf_gmp)");
    if std::env::var_os("CARGO_FEATURE_WIDE_RINF_GMP").is_some() {
        println!("cargo:rustc-cfg=qleisli_wide_rinf_gmp");
    }
    println!("cargo:rerun-if-env-changed=QLEISLI_KERNEL");
    if std::env::var_os("QLEISLI_KERNEL").is_some_and(|path| !path.is_empty()) {
        println!("cargo:rustc-cfg=qleisli_native_tests");
    }
    println!("cargo:rerun-if-env-changed=QLEISLI_PACKAGED_KERNEL_SHA256");
    println!("cargo:rerun-if-env-changed=QLEISLI_PACKAGED_KERNEL_BYTES");
    let (digest, size) = if std::env::var_os("CARGO_FEATURE_PACKAGED_KERNEL").is_some() {
        assert!(
            matches!(
                std::env::var("CARGO_CFG_TARGET_OS").as_deref(),
                Ok("macos" | "linux")
            ),
            "packaged-kernel requires a macOS or Linux target"
        );
        let digest = std::env::var("QLEISLI_PACKAGED_KERNEL_SHA256")
            .expect("packaged-kernel requires QLEISLI_PACKAGED_KERNEL_SHA256");
        assert!(
            digest.len() == 64
                && digest
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
            "QLEISLI_PACKAGED_KERNEL_SHA256 must be 64 lowercase hexadecimal digits"
        );
        let size = std::env::var("QLEISLI_PACKAGED_KERNEL_BYTES")
            .expect("packaged-kernel requires QLEISLI_PACKAGED_KERNEL_BYTES")
            .parse::<u64>()
            .expect("QLEISLI_PACKAGED_KERNEL_BYTES must be a positive decimal byte count");
        assert!(
            (1..=u64::MAX / 8).contains(&size),
            "invalid packaged kernel byte count"
        );
        (digest, size.to_string())
    } else {
        (String::new(), String::new())
    };
    println!("cargo:rustc-env=QLEISLI_BUILTIN_KERNEL_SHA256={digest}");
    println!("cargo:rustc-env=QLEISLI_BUILTIN_KERNEL_BYTES={size}");
}
