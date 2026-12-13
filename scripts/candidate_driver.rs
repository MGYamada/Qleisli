// Candidate-only front end for the pinned qlirgo library. Never ship this as a registry binary.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
use qlirgo_tools::qlirgo::qualification::{
    AcquiredAssets, Acquisition, Installed, PairRecords, Route, run_qualified,
    verify_acquired_assets,
};
use std::{
    env, fs,
    io::{self, Read},
    path::Path,
    process::ExitCode,
    time::{SystemTime, UNIX_EPOCH},
};

fn main() -> ExitCode {
    // The trusted qualification harness supplies the verified inputs on stdin, outside the qrate.
    let mut input = String::new();
    io::stdin().take(4096).read_to_string(&mut input).unwrap();
    let fields: Vec<&str> = input.lines().collect();
    let [target, abi, snapshot_hash, revocations_hash, acquired] = fields.as_slice() else {
        panic!("missing authenticated candidate input")
    };
    let anchor = Acquisition {
        route: Route::Candidate,
        target,
        companion_target: target,
        os_abi: abi,
        snapshot_sha256: snapshot_hash,
        revocations_sha256: revocations_hash,
        acquired_at: acquired.parse().unwrap(),
        max_offline_seconds: 604800,
        verification_time: SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs(),
    };
    let args: Vec<_> = env::args_os().collect();
    let root = Path::new(&args[2]);
    let records = PairRecords {
        snapshot: &fs::read(root.join("snapshot.json")).unwrap(),
        revocations: &fs::read(root.join("revocations.json")).unwrap(),
        compatibility: &fs::read(root.join("compatibility.json")).unwrap(),
    };
    if args[1] == "assets" && args.len() == 6 {
        let files = AcquiredAssets {
            upstream_package: Path::new(&args[3]),
            companion_payload: Path::new(&args[4]),
            support_crate: Path::new(&args[5]),
        };
        verify_acquired_assets(&anchor, records, files).expect("acquired bytes");
        return ExitCode::SUCCESS;
    }
    assert!(args.len() == 4 && (args[1] == "doctor" || args[1] == "check"));
    let exe = env::current_exe().unwrap();
    let installed = Installed {
        upstream_prefix: Path::new(&args[3]),
        companion_bin: exe.parent().unwrap(),
    };
    let cmd = [args[1].clone(), "--format=json".into()];
    qlirgo_tools::report::emit(run_qualified(&cmd, &anchor, records, installed), true)
}
