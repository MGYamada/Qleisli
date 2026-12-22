//! Bounded native process transport and strict response framing.
//! A decoded response proposes reconstruction obligations; it is not evidence.
use std::path::{Path, PathBuf};

use super::{Error, Result};
use crate::interchange::native::CoefficientParadigm;
use crate::interchange::native_context::Mode as ContextMode;
use crate::interchange::native_packet::{self, Scope, View};
use crate::interchange::process::{Rejection, Reply as ProcessReply, TransportLimits};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Inspect,
    Request,
    ControlRequest,
    Fourier,
    Instrument,
    QpeInstrument,
}
impl Mode {
    fn description(self) -> &'static str {
        match self {
            Self::Inspect => "artifact inspection",
            Self::Request => "composition-request checking",
            Self::ControlRequest => "source control and composition-request checking",
            Self::Fourier => "independent Fourier-request checking",
            Self::Instrument => "composition-instrument checking",
            Self::QpeInstrument => "named-QPE instrument checking",
        }
    }
    pub(super) fn argument(self) -> &'static str {
        match self {
            Self::Inspect => "--hierarchy-pending",
            Self::Request => "--hierarchy-request-pending",
            Self::ControlRequest => "--hierarchy-control-pending",
            Self::Fourier => "--hierarchy-fourier-pending",
            Self::Instrument => "--instrument-pending",
            Self::QpeInstrument => "--qpe-instrument-pending",
        }
    }
    fn context(self) -> crate::interchange::native_context::Mode {
        match self {
            Self::Inspect => ContextMode::Hierarchy,
            Self::Request => ContextMode::HierarchyRequest,
            Self::ControlRequest => ContextMode::HierarchyControl,
            Self::Fourier => ContextMode::HierarchyFourier,
            Self::Instrument => ContextMode::Instrument,
            Self::QpeInstrument => ContextMode::QpeInstrument,
        }
    }
    fn coefficient_code(self) -> Option<u8> {
        match self {
            Self::Request => Some(0),
            Self::ControlRequest => Some(1),
            Self::Fourier => Some(2),
            Self::Instrument => Some(3),
            Self::Inspect | Self::QpeInstrument => None,
        }
    }
    #[cfg(test)]
    fn header(self) -> &'static str {
        "qleisli.native-result 3"
    }
    fn transport_limits(self) -> TransportLimits {
        match self {
            Self::Inspect => TransportLimits::HIERARCHY_INSPECTION,
            Self::Request
            | Self::ControlRequest
            | Self::Fourier
            | Self::Instrument
            | Self::QpeInstrument => TransportLimits::HIERARCHY_REQUEST,
        }
    }
}
#[derive(Clone, Copy)]
pub(super) enum CoefficientCheck {
    Membership(CoefficientParadigm),
    IncludeR3,
}

impl CoefficientCheck {
    fn tag(self) -> u8 {
        match self {
            Self::Membership(paradigm) => paradigm.wire_tag(),
            Self::IncludeR3 => 2,
        }
    }

    fn input(self) -> CoefficientParadigm {
        match self {
            Self::Membership(paradigm) => paradigm,
            Self::IncludeR3 => CoefficientParadigm::R3,
        }
    }

    fn output(self) -> CoefficientParadigm {
        match self {
            Self::Membership(paradigm) => paradigm,
            Self::IncludeR3 => CoefficientParadigm::RInfinity,
        }
    }
}

pub(super) struct Response {
    pub(super) mode: Mode,
    pub(super) paradigm: Option<CoefficientParadigm>,
    pub(super) inclusion_source: Option<CoefficientParadigm>,
    pub(super) context: crate::interchange::native_context::CheckedContext,
    pub(super) checker: PathBuf,
    pub(super) work: usize,
    pub(super) exact_work: usize,
    pub(super) indices: Vec<usize>,
    pub(super) pairs: Vec<usize>,
    pub(super) hadamards: Vec<usize>,
}

#[cfg(test)]
fn response_indices(bytes: &[u8], mode: Mode) -> Result<Response> {
    response_bound(
        bytes,
        mode,
        Scope::Inspection,
        Path::new(""),
        crate::edition::Edition::E2026,
        None,
    )?
    .map_err(|r| r.diagnostic)
}

fn response_bound(
    bytes: &[u8],
    mode: Mode,
    scope: Scope,
    checker: &Path,
    edition: crate::edition::Edition,
    selection: Option<(CoefficientCheck, u8)>,
) -> Result<ProcessReply<Response>> {
    use crate::interchange::native_context::{self, Reply};
    let context_mode = if selection.is_some() {
        ContextMode::HierarchyCoefficient
    } else {
        mode.context()
    };
    let (context, payload) = match native_context::parse(bytes, edition, context_mode, scope)? {
        Reply::Checked { context, payload } => (context, payload),
        Reply::Rejected(code) => {
            let detail = if code == "version" {
                format!(
                    "native checker product version does not match {}",
                    env!("CARGO_PKG_VERSION")
                )
            } else if code == "limit" {
                format!(
                    "a checking capacity was exceeded; aggregate structural-work allowance is 2000000 and shared exact-work allowance is {}; required work is unavailable in the native failure reply",
                    crate::contract::DEFAULT_EXACT_WORK
                )
            } else if code == "edition" {
                "the native checker does not support the requested constitutional edition"
                    .to_owned()
            } else if code == "coefficient_domain" {
                match selection {
                    Some((obligation, _)) => format!(
                        "a coefficient lies outside the selected domain {}",
                        obligation.input().as_str()
                    ),
                    None => "the native checker rejected a coefficient".to_owned(),
                }
            } else {
                "the native checker rejected the artifact or request".to_owned()
            };
            let diagnostic = Error::new(code, format!("Lean {}: {detail}", mode.description()));
            return Ok(Err(Rejection::unlocated(diagnostic)));
        }
    };
    let mut lines = payload.into_iter();
    let mut inclusion_source = None;
    let paradigm = if let Some((obligation, profile)) = selection {
        if lines.next() != Some(obligation.output().as_str())
            || lines.next() != Some(profile.to_string().as_str())
        {
            return Err(Error::format(
                "native coefficient domain or hierarchy profile differs",
            ));
        }
        if let CoefficientCheck::IncludeR3 = obligation {
            if lines.next() != Some("R_3-inclusion") {
                return Err(Error::format(
                    "native response omitted the canonical R_3 inclusion",
                ));
            }
            inclusion_source = Some(obligation.input());
        }
        Some(obligation.output())
    } else {
        None
    };
    let integer = |s: Option<&str>, maximum: usize| -> Result<usize> {
        let s = s.ok_or_else(|| Error::format("truncated runtime response"))?;
        if s.is_empty()
            || s.len() > 10
            || !s.bytes().all(|b| b.is_ascii_digit())
            || (s.len() > 1 && s.starts_with('0'))
        {
            return Err(Error::format("invalid runtime integer"));
        }
        let n = s
            .parse::<usize>()
            .map_err(|_| Error::format("runtime integer overflow"))?;
        if n > maximum {
            return Err(Error::format("runtime response exceeds its bound"));
        }
        Ok(n)
    };
    let work = integer(lines.next(), 2_000_000)?;
    let exact_work = integer(lines.next(), crate::contract::DEFAULT_EXACT_WORK)?;
    let count = integer(lines.next(), 100_000)?;
    let indices = (0..count)
        .map(|_| integer(lines.next(), 99_999))
        .collect::<Result<_>>()?;
    let pairs = match mode {
        Mode::Inspect => Vec::new(),
        Mode::Request
        | Mode::ControlRequest
        | Mode::Fourier
        | Mode::Instrument
        | Mode::QpeInstrument => {
            let count = integer(
                lines.next(),
                if matches!(mode, Mode::Fourier) {
                    8
                } else {
                    100_000
                },
            )?;
            (0..count)
                .map(|_| integer(lines.next(), 99_999))
                .collect::<Result<_>>()?
        }
    };
    let hadamards = if matches!(mode, Mode::QpeInstrument) {
        let count = integer(lines.next(), 16)?;
        (0..count)
            .map(|_| integer(lines.next(), 99_999))
            .collect::<Result<_>>()?
    } else {
        Vec::new()
    };
    if lines.next().is_some() {
        return Err(Error::format("trailing runtime response data"));
    }
    crate::frontend::work::request(
        "native_exact",
        "work_units",
        crate::contract::DEFAULT_EXACT_WORK,
        exact_work,
        None,
        false,
    );
    crate::frontend::work::request(
        "hierarchy_structural",
        "work_units",
        2_000_000,
        work,
        None,
        false,
    );
    Ok(Ok(Response {
        mode,
        paradigm,
        inclusion_source,
        context,
        checker: checker.to_owned(),
        work,
        exact_work,
        indices,
        pairs,
        hadamards,
    }))
}

pub(super) fn check(
    executable: &Path,
    edition: crate::edition::Edition,
    bytes: Vec<u8>,
    mode: Mode,
    view: Option<&[u8]>,
) -> Result<Response> {
    check_with_coefficient(executable, edition, bytes, mode, view, None)
}

pub(super) fn check_with_coefficient(
    executable: &Path,
    edition: crate::edition::Edition,
    bytes: Vec<u8>,
    mode: Mode,
    view: Option<&[u8]>,
    coefficient: Option<CoefficientCheck>,
) -> Result<Response> {
    let selection = match coefficient {
        Some(obligation) => {
            let profile = mode.coefficient_code().ok_or_else(|| {
                Error::new(
                    "unsupported",
                    "explicit coefficient selection requires a supported hierarchy request",
                )
            })?;
            if view.is_none() {
                return Err(Error::format(
                    "explicit coefficient selection requires an execution view",
                ));
            }
            Some((obligation, profile))
        }
        None => None,
    };
    let (argument, original) = match selection {
        Some((obligation, profile)) => {
            let mut original = Vec::with_capacity(bytes.len() + 2);
            original.extend_from_slice(&[obligation.tag(), profile]);
            original.extend_from_slice(&bytes);
            (ContextMode::HierarchyCoefficient.argument(), original)
        }
        None => (mode.argument(), bytes),
    };
    let (bytes, scope) = native_packet::encode(
        edition,
        &original,
        view.map(|graph| View {
            graph,
            caller: None,
        }),
    )?;
    let checker = std::fs::canonicalize(executable)
        .map_err(|error| Error::new("io", format!("cannot start Lean native checker: {error}")))?;
    mode.transport_limits()
        .invoke_decision(&checker, bytes, argument, |bytes| {
            response_bound(bytes, mode, scope, &checker, edition, selection)
        })
}

#[cfg(test)]
mod response_diagnostics_tests {
    use super::{Mode, response_indices};

    #[test]
    fn explicit_coefficient_reply_requires_both_checked_tags() {
        use super::{CoefficientCheck, CoefficientParadigm, Path, Scope, response_bound};
        use crate::edition::Edition;

        for (domain, profile, valid) in [
            ("R_3", "0", true),
            ("R_infty", "0", false),
            ("R_3", "2", false),
        ] {
            let frame = format!(
                "qleisli.native-result 3\npending\n2026\n{}\n--hierarchy-coefficient-check\nexecution\n{domain}\n{profile}\n12\n36\n0\n0\n",
                env!("CARGO_PKG_VERSION")
            );
            let checked = response_bound(
                frame.as_bytes(),
                Mode::Request,
                Scope::Execution,
                Path::new(""),
                Edition::E2026,
                Some((CoefficientCheck::Membership(CoefficientParadigm::R3), 0)),
            );
            assert_eq!(matches!(checked, Ok(Ok(_))), valid);
        }
    }

    #[test]
    fn canonical_inclusion_reply_cannot_be_confused_with_membership() {
        use super::{CoefficientCheck, CoefficientParadigm, Path, Scope, response_bound};
        use crate::edition::Edition;

        for (obligation, marker, valid) in [
            (CoefficientCheck::IncludeR3, "R_3-inclusion\n", true),
            (CoefficientCheck::IncludeR3, "", false),
            (
                CoefficientCheck::Membership(CoefficientParadigm::RInfinity),
                "R_3-inclusion\n",
                false,
            ),
        ] {
            let frame = format!(
                "qleisli.native-result 3\npending\n2026\n{}\n--hierarchy-coefficient-check\nexecution\nR_infty\n0\n{marker}12\n36\n0\n0\n",
                env!("CARGO_PKG_VERSION")
            );
            let decision = response_bound(
                frame.as_bytes(),
                Mode::Request,
                Scope::Execution,
                Path::new(""),
                Edition::E2026,
                Some((obligation, 0)),
            );
            if valid {
                assert_eq!(
                    decision
                        .unwrap()
                        .map_err(|r| r.diagnostic)
                        .unwrap()
                        .inclusion_source,
                    Some(CoefficientParadigm::R3)
                );
            } else {
                assert!(decision.is_err());
            }
        }
    }

    #[test]
    fn isometry_hierarchy_version_failure_is_explicit_and_never_accepts_generic_frames() {
        for mode in [
            Mode::Inspect,
            Mode::Request,
            Mode::Fourier,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            let error = response_indices(b"qleisli.native-result 3\nerror\nversion\n", mode)
                .err()
                .unwrap();
            assert_eq!(error.code, "version");
            assert!(
                error
                    .to_string()
                    .contains("native checker product version does not match")
            );
            for frame in [
                b"qleisli.qirf-native 2\nerror\nversion\nextra\n".as_slice(),
                b"qleisli.qirf-native 2\nerror\nversion".as_slice(),
                b"qleisli.qirf-native 2\nerror\ninvalid_ir\n".as_slice(),
                b"qleisli.qirf-native 2\nok\n".as_slice(),
                b"qleisli.qirf-native 1\nerror\nversion\n".as_slice(),
            ] {
                assert_eq!(response_indices(frame, mode).err().unwrap().code, "format");
            }
        }
    }

    #[test]
    fn native_context_requires_bounded_exact_work_and_rejects_legacy_acceptance() {
        for mode in [
            Mode::Inspect,
            Mode::Fourier,
            Mode::Request,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            let suffix = if matches!(mode, Mode::QpeInstrument) {
                "0\n"
            } else {
                ""
            };
            let pairs = if matches!(mode, Mode::Inspect) {
                ""
            } else {
                "0\n"
            };
            let valid = format!(
                "{}\npending\n2026\n{}\n{}\ninspection\n12\n36\n0\n{pairs}{suffix}",
                mode.header(),
                env!("CARGO_PKG_VERSION"),
                mode.argument()
            );
            let response = response_indices(valid.as_bytes(), mode).unwrap();
            assert_eq!(response.work, 12);
            assert_eq!(response.exact_work, 36);
            for malformed in [
                valid.replacen("result 3", "result 0", 1),
                valid.replacen("result 3", "result 1", 1),
                valid.replacen("result 3", "result 2", 1),
                valid.replacen("inspection", "execution", 1),
                valid.replacen("\n36\n", "\n20000001\n", 1),
                valid.replacen("\n36\n", "\n036\n", 1),
                format!("{valid}extra\n"),
            ] {
                assert!(response_indices(malformed.as_bytes(), mode).is_err());
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn nonzero_runtime_exit_preserves_framing_errors_and_checker_rejections() {
        use super::{Path, Scope, response_bound};
        use crate::edition::Edition;

        // Never rewrite an executable while parallel tests can spawn children:
        // inherited write descriptors can cause Linux ETXTBSY even after the
        // parent's write has closed. This immutable fixture varies via stdin.
        let executable = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/native-edition-context/request-failure.py");
        let decode = |bytes: &[u8], mode| {
            response_bound(
                bytes,
                mode,
                Scope::Inspection,
                Path::new(""),
                Edition::E2026,
                None,
            )
        };
        for mode in [
            Mode::Inspect,
            Mode::Request,
            Mode::ControlRequest,
            Mode::Fourier,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            for (case, expected) in [
                ("complete", "contract"),
                ("extra", "io"),
                ("missing-newline", "io"),
            ] {
                let error = mode
                    .transport_limits()
                    .with_timeout(std::time::Duration::from_secs(5))
                    .invoke_decision(
                        &executable,
                        format!("{case}\n").into_bytes(),
                        mode.argument(),
                        |bytes| decode(bytes, mode),
                    )
                    .err()
                    .unwrap();
                assert_eq!(error.code, expected, "{}", error.message);
            }
        }
        let legacy = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/native-edition-context/framing-rejection.sh");
        let error = Mode::Inspect
            .transport_limits()
            .invoke_decision(
                &legacy,
                b"complete\n".to_vec(),
                Mode::Inspect.argument(),
                |bytes| decode(bytes, Mode::Inspect),
            )
            .err()
            .expect("a version-3 checker must not produce a version-4 decision");
        assert_eq!(error.code, "io");
    }

    #[test]
    fn every_failure_mode_requires_exact_eof_after_the_final_newline() {
        for mode in [
            Mode::Inspect,
            Mode::Request,
            Mode::Fourier,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            for code in ["limit", "contract", "invalid_ir", "format"] {
                let reply = format!("{}\nerror\n{code}\n", mode.header());
                assert_eq!(
                    response_indices(reply.as_bytes(), mode).err().unwrap().code,
                    code
                );
                for malformed in [
                    reply.trim_end().to_owned(),
                    format!("{reply}extra\n"),
                    format!("{reply}x"),
                    format!("{reply}\n"),
                ] {
                    let error = response_indices(malformed.as_bytes(), mode).err().unwrap();
                    assert_eq!(error.code, "format");
                    assert!(error.message.contains("native"), "{}", error.message);
                }
            }
        }
    }

    #[test]
    fn framed_obligations_remain_mode_specific_and_reject_malformed_counts() {
        for mode in [
            Mode::Inspect,
            Mode::Request,
            Mode::Fourier,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            let pairs = if matches!(mode, Mode::Inspect) {
                ""
            } else {
                "1\n7\n"
            };
            let hadamards = if matches!(mode, Mode::QpeInstrument) {
                "1\n3\n"
            } else {
                ""
            };
            let reply = format!(
                "{}\npending\n2026\n{}\n{}\ninspection\n42\n{}2\n0\n9\n{pairs}{hadamards}",
                mode.header(),
                env!("CARGO_PKG_VERSION"),
                mode.argument(),
                "36\n"
            );
            let response = response_indices(reply.as_bytes(), mode).unwrap();
            assert_eq!(response.work, 42);
            assert_eq!(response.indices, [0, 9]);
            assert_eq!(
                response.pairs,
                if pairs.is_empty() { vec![] } else { vec![7] }
            );
            assert_eq!(
                response.hadamards,
                if hadamards.is_empty() {
                    vec![]
                } else {
                    vec![3]
                }
            );
            for bad in [
                reply.trim_end().to_owned(),
                format!("{reply}extra\n"),
                reply.replacen("\n42\n", "\n042\n", 1),
                reply.replacen("\n42\n", "\n2000001\n", 1),
            ] {
                assert!(response_indices(bad.as_bytes(), mode).is_err());
            }
        }
    }

    #[test]
    fn capacity_failure_identifies_the_selected_native_check_without_a_work_claim() {
        for mode in [
            Mode::Inspect,
            Mode::Request,
            Mode::Fourier,
            Mode::Instrument,
            Mode::QpeInstrument,
        ] {
            let reply = format!("{}\nerror\nlimit\n", mode.header());
            let error = match response_indices(reply.as_bytes(), mode) {
                Err(error) => error,
                Ok(_) => panic!("capacity rejection must not produce a check report"),
            };
            assert_eq!(error.code, "limit");
            assert!(error.message.contains(mode.description()));
            assert!(error.message.contains("2000000"));
            assert!(error.message.contains("required work is unavailable"));
        }
        let reply = b"qleisli.native-result 3\nerror\ncontract\n";
        let error = response_indices(reply, Mode::QpeInstrument).err().unwrap();
        assert_eq!(error.code, "contract");
        assert!(!error.message.contains("capacity"));
    }
}

#[cfg(all(test, unix))]
mod checker_path_tests {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use crate::interchange::{hierarchical::Kernel, json};

    #[cfg_attr(
        not(qleisli_native_tests),
        ignore = "native-kernel gate: requires QLEISLI_KERNEL"
    )]
    #[test]
    fn all_native_modes_retain_invoked_canonical_paths_after_alias_and_target_moves() {
        use std::os::unix::fs::{MetadataExt, symlink};
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let original = std::fs::canonicalize(std::env::var_os("QLEISLI_KERNEL").unwrap()).unwrap();
        let directory = std::env::temp_dir().join(format!(
            "qleisli-hierarchy-checker-path-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        let other = directory.join("other-checker");
        // Keep the renamed test executable independent of concurrent launches
        // of the original checker, including during macOS executable checks.
        std::fs::copy(&original, &other).unwrap();
        assert_eq!(std::fs::metadata(&other).unwrap().nlink(), 1);
        let other = std::fs::canonicalize(other).unwrap();
        let alias = directory.join("checker-alias");
        symlink(&original, &alias).unwrap();
        let kernel = Kernel::new(&alias, crate::edition::Edition::E2026);
        let inputs = json::parse(include_bytes!(
            "../../../tests/fixtures/rinf_scalar/hierarchy-mode-v2-inputs.json"
        ))
        .unwrap();
        let mut reports = Vec::new();
        let mut reconstructed = Vec::new();
        for row in inputs.field("rows").unwrap().array().unwrap() {
            if !row.field("accept").unwrap().boolean().unwrap() {
                continue;
            }
            let payload = json::encode(row.field("artifact").unwrap()).unwrap();
            let request = row.field("request").ok().map(|r| json::encode(r).unwrap());
            let candidate = row
                .field("candidate")
                .ok()
                .map(|r| json::encode(r).unwrap());
            // Legacy finite reconstruction retains the same actual invocation
            // path; no later environment or alias lookup supplies its context.
            let reconstruction = match row.field("mode").unwrap().text().unwrap() {
                "inspect" => kernel.inspect(&payload),
                "request" | "fourier" => kernel
                    .check_against(&payload, request.as_deref().unwrap())
                    .map(|report| report.reconstruction),
                "instrument" => kernel
                    .check_instrument(&payload, request.as_deref().unwrap())
                    .map(|report| report.reconstruction),
                "qpeInstrument" => kernel
                    .check_qpe_instrument(
                        &payload,
                        request.as_deref().unwrap(),
                        candidate.as_deref().unwrap(),
                    )
                    .map(|report| report.instrument.reconstruction),
                mode => panic!("unexpected mode {mode}"),
            }
            .unwrap();
            let report = match row.field("mode").unwrap().text().unwrap() {
                "inspect" => kernel.inspect_native(&payload),
                "request" | "fourier" => {
                    kernel.check_against_native(&payload, request.as_deref().unwrap())
                }
                "instrument" => {
                    kernel.check_instrument_native(&payload, request.as_deref().unwrap())
                }
                "qpeInstrument" => kernel.check_qpe_instrument_native(
                    &payload,
                    request.as_deref().unwrap(),
                    candidate.as_deref().unwrap(),
                ),
                mode => panic!("unexpected mode {mode}"),
            }
            .unwrap();
            assert_eq!(report.request(), request.as_deref());
            assert_eq!(report.candidate(), candidate.as_deref());
            assert_eq!(
                report.checker(),
                if reports.is_empty() {
                    &original
                } else {
                    &other
                }
            );
            assert_eq!(reconstruction.checker(), report.checker());
            reconstructed.push(reconstruction);
            reports.push(report);
            if reports.len() == 1 {
                std::fs::remove_file(&alias).unwrap();
                symlink(&other, &alias).unwrap();
            }
        }
        assert_eq!(reports.len(), 5);
        assert_eq!(reconstructed.len(), 5);
        std::fs::remove_file(&alias).unwrap();
        std::fs::rename(&other, directory.join("moved-checker")).unwrap();
        assert_eq!(reports[0].checker(), original);
        for report in &reports[1..] {
            assert_eq!(report.checker(), other);
            assert!(!report.checker().exists());
        }
        assert_eq!(reconstructed[0].checker(), original);
        for report in &reconstructed[1..] {
            assert_eq!(report.checker(), other);
            assert!(!report.checker().exists());
        }
    }
}
