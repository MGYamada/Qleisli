// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use qleisli::edition::Edition;
use qleisli::interchange::native::{CoefficientParadigm, Kernel};
use qleisli_rinf_gmp_pilot::MAX_WIRE_BYTES;
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use super::Request;

const TIMEOUT: Duration = Duration::from_secs(30);

fn successful_exit(child: &mut Child) -> bool {
    let deadline = Instant::now() + TIMEOUT;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return status.success(),
            Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return false;
            }
        }
    }
}

fn exchange(checker: &Path, arguments: &[&str], input: &[u8], expected: &[u8]) -> bool {
    let Ok(mut child) = Command::new(checker)
        .args(arguments)
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return false;
    };
    let mut sender = child.stdin.take().expect("piped stdin");
    let receiver = child.stdout.take().expect("piped stdout");
    let mut diagnostics = child.stderr.take().expect("piped stderr");
    thread::scope(|threads| {
        let sent = threads.spawn(move || sender.write_all(input));
        let received = threads.spawn(move || {
            let mut actual = Vec::new();
            receiver
                .take(expected.len() as u64 + 1)
                .read_to_end(&mut actual)?;
            Ok::<_, std::io::Error>(actual)
        });
        let diagnostic = threads.spawn(move || diagnostics.read(&mut [0]));
        let success = successful_exit(&mut child);
        let sent = sent.join();
        let received = received.join();
        let diagnostic = diagnostic.join();
        success
            && matches!(sent, Ok(Ok(())))
            && matches!(diagnostic, Ok(Ok(0)))
            && matches!(received, Ok(Ok(actual)) if actual == expected)
    })
}

fn verify_checker_identity(checker: &Path, checksum: &str) -> Result<(), &'static str> {
    if !fs::metadata(checker).is_ok_and(|metadata| metadata.is_file()) {
        return Err("NativeCheckerUnavailable");
    }
    let bytes = fs::read(checker).map_err(|_| "NativeCheckerUnavailable")?;
    if super::digest::sha256(&bytes) != checksum {
        return Err("NativeCheckerIdentityMismatch");
    }
    Ok(())
}

pub(super) fn verify(
    request: &Request,
    checker: &str,
    checksum: &str,
    product: &str,
) -> Result<Vec<u8>, &'static str> {
    let checker = fs::canonicalize(checker).map_err(|_| "NativeCheckerUnavailable")?;
    if product.len() > 64 || product.contains('\n') {
        return Err("UnsupportedNativeProfile");
    }
    verify_checker_identity(&checker, checksum)?;
    let profile = format!("{product}\nwide\n");
    if !exchange(&checker, &["wire-profile"], b"", profile.as_bytes()) {
        return Err("UnsupportedNativeProfile");
    }
    let proposed = request.compute().map_err(super::error_name)?;
    if proposed.len() > MAX_WIRE_BYTES {
        return Err("Capacity");
    }
    let frame = request.frame(&proposed);
    verify_checker_identity(&checker, checksum)?;
    if !exchange(&checker, &["verify-frame", product], &frame, &frame) {
        return Err("NativeVerificationRefused");
    }
    verify_checker_identity(&checker, checksum)?;
    Kernel::new(&checker, Edition::E2026)
        .check_coefficient(CoefficientParadigm::RInfinity, &proposed)
        .map_err(|error| match error.code {
            "limit" => "NativeCoefficientCapacity",
            _ => "NativeCoefficientRefused",
        })?;
    verify_checker_identity(&checker, checksum)?;
    Ok(proposed)
}
