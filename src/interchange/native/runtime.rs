//! Bounded process IO. A process status and a strictly framed reply must agree.
use std::path::Path;
#[cfg(test)]
use std::time::{Duration, Instant};

use super::{AdmissionFailure, AdmissionResult, Error, Result, source_evidence::Locator};
use crate::contract::DEFAULT_EXACT_WORK;
use crate::edition::Edition;
use crate::interchange::native_context::{Mode, VerificationMode};
use crate::interchange::native_packet::Scope;
use crate::interchange::process::{Rejection, Reply as ProcessReply, TransportLimits};

pub(super) const REJECTION_MESSAGE: &str =
    "Lean native checker rejected the artifact/request; no fallback";

const WORK: &str = "native exact matrix work budget exhausted";
const CAPACITY: &str = "native exact arithmetic exceeded its coefficient capacity";

// The transport decodes counted work refusals and this module handles
// capacity refusals. Keep generic limits and transport failures separate.
pub(crate) fn exact_limit(error: &Error) -> Option<crate::contract::exact::ExactError> {
    use crate::contract::exact::ExactError;
    if error.code != "limit" {
        return None;
    }
    match error.message.as_str() {
        WORK => Some(ExactError::WorkLimit),
        CAPACITY => Some(ExactError::ArithmeticCapacity),
        _ => None,
    }
}

pub(super) struct Decision {
    pub(super) context: crate::interchange::native_context::CheckedContext,
    pub(super) exact_work: usize,
}

#[cfg(test)]
fn response(bytes: &[u8], requested: bool) -> Result<usize> {
    response_bound(
        bytes,
        requested,
        Scope::Inspection,
        crate::edition::Edition::E2026,
        crate::interchange::native_context::Mode::Ordinary,
    )
    .and_then(|reply| reply.map_err(|rejection| rejection.diagnostic))
    .map(|value| value.exact_work)
}

pub(super) struct Invocation<'a> {
    pub(super) requested: bool,
    pub(super) scope: Scope,
    pub(super) edition: Edition,
    pub(super) work: usize,
    pub(super) source_subject: Option<(&'a [u8], &'a [u8])>,
}

#[cfg(test)]
fn response_bound(
    bytes: &[u8],
    requested: bool,
    scope: Scope,
    edition: Edition,
    mode: impl Into<VerificationMode>,
) -> Result<ProcessReply<Decision>> {
    response_with_work(
        bytes,
        mode.into(),
        Invocation {
            requested,
            scope,
            edition,
            work: DEFAULT_EXACT_WORK,
            source_subject: None,
        },
    )
}

fn response_with_work(
    bytes: &[u8],
    mode: VerificationMode,
    invocation: Invocation<'_>,
) -> Result<ProcessReply<Decision>> {
    let Invocation {
        requested,
        scope,
        edition,
        work: work_limit,
        source_subject,
    } = invocation;
    if bytes == b"qleisli.native-result 3\nerror\nlimit\nexact_capacity\n" {
        if !matches!(
            (mode.base, requested, scope),
            (Mode::QmatchSourceV5, true, Scope::Execution)
                | (Mode::Ordinary, false, Scope::Execution | Scope::Inspection)
        ) {
            return Err(Error::format(
                "native exact limit disagrees with the invocation",
            ));
        }
        return Ok(Err(Rejection {
            code: "limit",
            diagnostic: Error::limit(CAPACITY),
            locator: None,
        }));
    }
    if let Some(locator) = Locator::read(bytes)? {
        let code = locator.code();
        if !carries_source_evidence(mode.base)
            || code == "contract" && mode.base != Mode::QmatchSourceV5
            || scope != Scope::Execution
            || !requested
        {
            return Err(Error::format(
                "native source evidence locator disagrees with the invocation",
            ));
        }
        let mut refusal = Rejection {
            code,
            diagnostic: Error::new(code, REJECTION_MESSAGE),
            locator: Some(locator),
        };
        refusal.locator = match (refusal.locator.take(), source_subject) {
            (Some(locator), Some((artifact, request))) if locator.matches(artifact, request)? => {
                if let Some(diagnostic) = locator.diagnostic(artifact) {
                    refusal.diagnostic = diagnostic;
                }
                Some(locator)
            }
            _ => None,
        };
        return Ok(Err(refusal));
    }
    use crate::interchange::native_context::{self, Reply};
    let (context, payload) = match native_context::parse(bytes, edition, mode, scope)? {
        Reply::Rejected(code) => {
            let diagnostic = Error::workspace_restoration(code).unwrap_or_else(|| {
                match code {
                    "version" => Error::new(
                        "kernel",
                        "native checker product version differs from the Rust package",
                    ),
                    // A bare limit is ambiguous. The invocation is known, but
                    // neither the exhausted resource nor the amount consumed is.
                    "limit" => Error::limit(format!(
                        "native checker limit in {} (exact work allowance {work_limit} units, no further detail)",
                        mode.argument()
                    )),
                    _ => Error::new(code, REJECTION_MESSAGE),
                }
            });
            return Ok(Err(Rejection {
                code,
                diagnostic,
                locator: None,
            }));
        }
        Reply::Checked { context, payload } => (context, payload),
    };
    // The finite writer omits source work only for ordinary inspection,
    // including its coefficient selectors. Contract inspection carries it.
    let ordinary_inspection = scope == Scope::Inspection
        && matches!(mode.base, Mode::Ordinary | Mode::FiniteCoefficient(_));
    let (work, flag, source) = match (ordinary_inspection, payload.as_slice()) {
        (true, [work, flag]) => (*work, *flag, None),
        (false, [work, flag, "source_work", used, bound]) => {
            let used = work_count(used)?;
            if work_count(bound)? != DEFAULT_EXACT_WORK || used > DEFAULT_EXACT_WORK {
                return Err(Error::format("native source work bound disagrees"));
            }
            (*work, *flag, Some(used))
        }
        _ => return Err(Error::format("malformed/trailing native response")),
    };
    let work = work_count(work)?;
    if work > work_limit || flag != if requested { "1" } else { "0" } {
        return Err(Error::format(
            "native work bound or request coverage disagrees",
        ));
    }
    if let Some(used) = source {
        crate::frontend::work::request(
            "native_source",
            "work_units",
            DEFAULT_EXACT_WORK,
            used,
            None,
            true,
        );
    }
    crate::frontend::work::request("native_exact", "work_units", work_limit, work, None, false);
    Ok(Ok(Decision {
        context,
        exact_work: work,
    }))
}

fn work_count(work: &str) -> Result<usize> {
    if work.is_empty()
        || work.len() > 8
        || !work.bytes().all(|b| b.is_ascii_digit())
        || work.len() > 1 && work.starts_with('0')
    {
        return Err(Error::format("noncanonical native work count"));
    }
    work.parse()
        .map_err(|_| Error::format("invalid native work count"))
}

pub(super) fn check_mode(
    executable: &Path,
    packet: Vec<u8>,
    mode: VerificationMode,
    invocation: Invocation<'_>,
) -> AdmissionResult<Decision> {
    invoke_mode(
        executable,
        packet,
        mode,
        invocation,
        TransportLimits::FINITE,
    )
}

#[cfg(test)]
fn invoke(
    executable: &Path,
    packet: Vec<u8>,
    requested: bool,
    timeout: Duration,
) -> AdmissionResult<usize> {
    invoke_mode(
        executable,
        packet,
        VerificationMode::parse("--qirf-native+R_3")?,
        Invocation {
            requested,
            scope: Scope::Inspection,
            edition: Edition::E2026,
            work: DEFAULT_EXACT_WORK,
            source_subject: None,
        },
        TransportLimits::FINITE.with_timeout(timeout),
    )
    .map(|value| value.exact_work)
}

fn invoke_mode(
    executable: &Path,
    packet: Vec<u8>,
    mode: VerificationMode,
    invocation: Invocation<'_>,
    limits: TransportLimits,
) -> AdmissionResult<Decision> {
    let reply = invoke_mode_reply(executable, packet, mode, invocation, limits);
    crate::interchange::process::classify_reply(executable, reply)?.map_err(
        |Rejection {
             code, diagnostic, ..
         }| match code {
            "format" | "invalid_ir" | "contract" | "limit" | "clean_workspace"
            | "dirty_workspace" | "decoded_view" | "coefficient_domain" => {
                AdmissionFailure::NativeRejection { code, diagnostic }
            }
            _ => AdmissionFailure::Infrastructure(diagnostic),
        },
    )
}

pub(super) fn invoke_mode_reply(
    executable: &Path,
    packet: Vec<u8>,
    mode: VerificationMode,
    invocation: Invocation<'_>,
    limits: TransportLimits,
) -> Result<ProcessReply<Decision>> {
    if !mode.base.supports_finite_selection() && !matches!(mode.base, Mode::FiniteCoefficient(_)) {
        return Err(Error::format(
            "finite checking requires a finite native mode",
        ));
    }
    let limits = if carries_source_evidence(mode.base) {
        limits.with_source_evidence(mode.base == Mode::QmatchSourceV5)
    } else {
        limits
    };
    limits.invoke_reply_with_work(
        executable,
        packet,
        &mode.argument(),
        invocation.work,
        |bytes| response_with_work(bytes, mode, invocation),
    )
}

fn carries_source_evidence(mode: Mode) -> bool {
    matches!(
        mode,
        Mode::OrdinaryRoot | Mode::RuntimeRoot | Mode::QmatchSourceV5
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qmatch_meaning_locator_retains_the_refusal_without_usable_provenance() {
        use crate::digest::sha256;
        let artifact = br#"{"sources":[{"path":"main","text":"checked_op"}]}"#;
        let request = b"typed qmatch request";
        let request_digest = sha256(request);
        let artifact_digest = sha256(artifact);
        let snapshot =
            sha256(b"qleisli.source-evidence-snapshot-v1\0\x04\0\0\0main\x0a\0\0\0checked_op");
        let reply = format!(
            "qleisli.native-result 3\nerror\ncontract\nqleisli.source-evidence-locator 1\n{request_digest}\n{artifact_digest}\n{snapshot}\nmissing_evidence\nmeaning\n17:0:0:10\n"
        );
        let decode = |bytes: &[u8], mode: Mode, source_subject| {
            response_with_work(
                bytes,
                mode.into(),
                Invocation {
                    requested: true,
                    scope: Scope::Execution,
                    edition: Edition::E2026,
                    work: DEFAULT_EXACT_WORK,
                    source_subject,
                },
            )
        };
        let rejection = |bytes: &[u8], source_subject| {
            decode(bytes, Mode::QmatchSourceV5, source_subject)
                .unwrap()
                .err()
                .unwrap()
        };
        let subject = Some((artifact.as_slice(), request.as_slice()));
        let checked = rejection(reply.as_bytes(), subject);
        assert_eq!(checked.code, "contract");
        assert!(checked.locator.is_some());
        for fallback in [
            rejection(reply.as_bytes(), None),
            rejection(reply.replace("17:0:0:10", "17:0:0:11").as_bytes(), subject),
            rejection(b"qleisli.native-result 3\nerror\ncontract\n", subject),
        ] {
            assert_eq!(fallback.diagnostic, checked.diagnostic);
            assert!(fallback.locator.is_none());
        }
        assert!(decode(reply.as_bytes(), Mode::RuntimeRoot, subject).is_err());
        assert!(
            decode(
                reply.as_bytes(),
                Mode::QmatchSourceV5,
                Some((artifact.as_slice(), b"different request")),
            )
            .is_err()
        );
    }

    #[test]
    fn bare_limits_report_the_invocation_without_inventing_an_arithmetic_cause() {
        for requested in [true, false] {
            let rejected = response_with_work(
                b"qleisli.native-result 3\nerror\nlimit\n",
                VerificationMode::parse("--qirf-native+R_infty").unwrap(),
                Invocation {
                    requested,
                    scope: Scope::Execution,
                    edition: Edition::E2026,
                    work: 1234,
                    source_subject: None,
                },
            )
            .unwrap()
            .err()
            .unwrap();
            assert_eq!(rejected.code, "limit");
            let error = rejected.diagnostic;
            assert_eq!(error.code, "limit");
            assert!(
                error
                    .message
                    .contains("native checker limit in --qirf-native+R_infty")
            );
            assert!(error.message.contains("allowance 1234 units"));
            assert_eq!(exact_limit(&error), None);
        }
    }

    #[test]
    fn capacity_refusals_are_bound_to_the_invocation() {
        use crate::contract::exact::ExactError;
        for (mode, requested, scope, allowed) in [
            (Mode::Ordinary, false, Scope::Inspection, true),
            (Mode::Ordinary, false, Scope::Execution, true),
            (Mode::Ordinary, true, Scope::Inspection, false),
            (Mode::Ordinary, true, Scope::Execution, false),
            (Mode::Ordinary, false, Scope::Caller, false),
            (Mode::QmatchSourceV5, true, Scope::Execution, true),
            (Mode::RuntimeRoot, true, Scope::Execution, false),
        ] {
            let result = response_bound(
                b"qleisli.native-result 3\nerror\nlimit\nexact_capacity\n",
                requested,
                scope,
                Edition::E2026,
                mode,
            );
            if allowed {
                let rejection = result.unwrap().err().unwrap();
                assert_eq!(rejection.code, "limit");
                assert_eq!(rejection.diagnostic, Error::limit(CAPACITY));
                assert_eq!(
                    exact_limit(&rejection.diagnostic),
                    Some(ExactError::ArithmeticCapacity)
                );
            } else {
                assert!(result.is_err());
            }
        }
        assert_eq!(exact_limit(&Error::limit(REJECTION_MESSAGE)), None);
        assert_eq!(exact_limit(&Error::new("io", CAPACITY)), None);
    }

    #[test]
    fn bare_work_refusals_cannot_supply_an_arithmetic_cause() {
        use crate::contract::exact::ExactError;
        for (mode, requested, scope) in [
            (Mode::Ordinary, false, Scope::Inspection),
            (Mode::Ordinary, false, Scope::Execution),
            (Mode::QmatchSourceV5, true, Scope::Execution),
            (Mode::RuntimeRoot, true, Scope::Execution),
        ] {
            for reason in ["exact_work", "source_work"] {
                let reply = format!("qleisli.native-result 3\nerror\nlimit\n{reason}\n");
                let result =
                    response_bound(reply.as_bytes(), requested, scope, Edition::E2026, mode);
                assert_eq!(result.err().unwrap().code, "format");
            }
        }
        // Counted refusals are decoded by the transport before finite payloads.
        let error = Error::limit("native exact matrix work budget exhausted");
        assert_eq!(exact_limit(&error), Some(ExactError::WorkLimit));
    }

    #[test]
    fn ordinary_and_qmatch_replies_enforce_the_same_exact_work_limit() {
        use crate::interchange::native_context::Mode;
        for mode in [Mode::Ordinary, Mode::QmatchSource, Mode::QmatchSourceV5] {
            for (work, allowed) in [(13_000_001, true), (20_000_000, true), (20_000_001, false)] {
                let reply = format!(
                    "qleisli.native-result 3\naccepted\n2026\n{}\n{}\nexecution\n{work}\n1\nsource_work\n0\n20000000\n",
                    env!("CARGO_PKG_VERSION"),
                    mode.argument(),
                );
                let result = response_bound(
                    reply.as_bytes(),
                    true,
                    Scope::Execution,
                    crate::edition::Edition::E2026,
                    mode,
                );
                assert_eq!(result.is_ok(), allowed, "{} {work}", mode.argument());
            }
        }
    }

    #[test]
    fn source_work_is_a_separate_bounded_field_of_typed_responses() {
        let decode = |mode: Mode, suffix: &str| {
            let reply = format!(
                "qleisli.native-result 3\naccepted\n2026\n{}\n{}\nexecution\n42\n1\n{suffix}",
                env!("CARGO_PKG_VERSION"),
                mode.argument()
            );
            response_bound(
                reply.as_bytes(),
                true,
                Scope::Execution,
                Edition::E2026,
                mode,
            )
        };
        let correct = "source_work\n20000000\n20000000\n";
        for mode in [
            Mode::Ordinary,
            Mode::Contract,
            Mode::CarrierPure,
            Mode::QmatchSource,
            Mode::QmatchSourceV5,
            Mode::OrdinaryRoot,
            Mode::RuntimeRoot,
        ] {
            let decoded = decode(mode, correct).unwrap().ok().unwrap();
            assert_eq!(decoded.exact_work, 42);
            for malformed in [
                "",
                "source_work\n",
                "source_work\n0\n",
                "source_work\n0\n20000000",
                "source_work\n0\n020000000\n",
                "source_work\n-1\n20000000\n",
                "source_work\n00\n20000000\n",
                "source_work\n0\n19999999\n",
                "source_work\n0\n20000001\n",
                "source_work\n20000001\n20000000\n",
                "source_work\n0\n20000000\n0\n",
                "source_work\n0\n20000000\nsource_work\n0\n20000000\n",
            ] {
                assert!(decode(mode, malformed).is_err(), "{mode:?} {malformed:?}");
            }
        }
    }

    #[test]
    fn finite_source_work_presence_is_bound_to_the_invocation() {
        for (selector, contract) in [
            ("--qirf-native", false),
            ("--qirf-r3-check", false),
            ("--qirf-r-infty-check", false),
            ("--qirf-native+R_3", false),
            ("--qirf-native+R_infty", false),
            ("--qirf-contract", true),
            ("--qirf-contract+R_3", true),
        ] {
            let mode = VerificationMode::parse(selector).unwrap();
            for scope in [Scope::Inspection, Scope::Execution, Scope::Caller] {
                let decode = |suffix: &str| {
                    let reply = format!(
                        "qleisli.native-result 3\naccepted\n2026\n{}\n{selector}\n{}\n42\n{}\n{suffix}",
                        env!("CARGO_PKG_VERSION"),
                        scope.name(),
                        u8::from(contract)
                    );
                    response_bound(reply.as_bytes(), contract, scope, Edition::E2026, mode)
                };
                let trailer = "source_work\n0\n20000000\n";
                let (valid, invalid) = if !contract && scope == Scope::Inspection {
                    ("", trailer)
                } else {
                    (trailer, "")
                };
                assert_eq!(decode(valid).unwrap().ok().unwrap().exact_work, 42);
                assert_eq!(
                    decode(invalid).err().unwrap().code,
                    "format",
                    "{selector} {scope:?}"
                );
            }
        }
    }

    #[test]
    fn finite_reply_requires_the_same_obligation_and_selected_domain() {
        use crate::edition::Edition;
        use crate::interchange::native_context::VerificationMode;

        let expected = VerificationMode::parse("--ordinary-root-check+R_infty").unwrap();
        let reply = format!(
            "qleisli.native-result 3\naccepted\n2026\n{}\n{}\nexecution\n42\n1\nsource_work\n0\n20000000\n",
            env!("CARGO_PKG_VERSION"),
            expected.argument(),
        );
        let check = |reply: &str| {
            response_bound(
                reply.as_bytes(),
                true,
                Scope::Execution,
                Edition::E2026,
                expected,
            )
        };
        assert_eq!(
            check(&reply)
                .unwrap()
                .ok()
                .unwrap()
                .context
                .finite_paradigm(),
            Some(crate::interchange::native::CoefficientParadigm::RInfinity)
        );
        for altered in [
            reply.replace("+R_infty", ""),
            reply.replace("+R_infty", "+R_3"),
            reply.replace("--ordinary-root-check", "--qirf-native"),
        ] {
            assert_eq!(check(&altered).err().unwrap().code, "format");
        }
        let inclusion = VerificationMode::parse("--ordinary-root-check+R_3-inclusion").unwrap();
        let validation = |reply: &str| {
            response_bound(
                reply.as_bytes(),
                true,
                Scope::Execution,
                Edition::E2026,
                inclusion,
            )
        };
        assert!(validation(&reply).is_err());
        let included = reply.replace("+R_infty", "+R_3-inclusion");
        assert!(validation(&included).is_ok_and(|decision| decision.is_ok()));
        assert!(check(&included).is_err());
        for selector in [
            "--hierarchy-pending+R_infty",
            "--qirf-r3-check+R_infty",
            "--qirf-native+R_infinity",
            "--ordinary-root-check+R_3+R_infty",
        ] {
            assert!(VerificationMode::parse(selector).is_err(), "{selector}");
        }
    }

    #[test]
    fn replies_bind_request_presence_and_reject_ambiguous_success() {
        let good = format!(
            "qleisli.native-result 3\naccepted\n2026\n{}\n--qirf-native\ninspection\n42\n0\n",
            env!("CARGO_PKG_VERSION")
        );
        assert_eq!(response(good.as_bytes(), false).unwrap(), 42);
        assert!(response(good.as_bytes(), true).is_err());
        for bad in [
            "qleisli.engineering-pure-native 1\nengineering-checked\nexecution\n42\n".into(),
            good.replace("result 3", "result 2"),
            good.replace("42", "042"),
            good.replace("42", "20000001"),
            good.replace("\n0\n", "\ntrue\n"),
            good.trim_end().to_owned(),
            format!("{good}extra"),
            format!("{good}\n"),
            "qleisli.qirf-native 2\nerror\ncontract\nextra".into(),
        ] {
            assert!(response(bad.as_bytes(), false).is_err(), "{bad}");
        }
        assert_eq!(
            response(b"qleisli.native-result 3\nerror\ncontract\n", false)
                .unwrap_err()
                .code,
            "contract"
        );
    }

    #[test]
    #[cfg(unix)]
    fn process_failures_never_fall_back_or_wait_beyond_the_deadline() {
        use std::os::unix::fs::symlink;
        use std::time::{SystemTime, UNIX_EPOCH};
        let directory = std::env::temp_dir().join(format!(
            "qleisli-native-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(std::path::PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/native-edition-context/request-failure.py");
        // Immutable code avoids ETXTBSY from concurrent forked children that
        // temporarily inherit a fixture writer. Each link selects one case.
        for (case, code) in [
            ("failed-acceptance", "io"),
            ("contract", "contract"),
            ("decoded_view", "decoded_view"),
            ("coefficient_domain", "coefficient_domain"),
            ("large-output", "limit"),
            ("sleep", "limit"),
            ("inherited-pipe", "limit"),
            ("empty", "io"),
        ] {
            let executable = directory.join(case);
            symlink(&fixture, &executable).unwrap();
            let start = Instant::now();
            let failure =
                invoke(&executable, vec![0; 4096], false, Duration::from_secs(1)).unwrap_err();
            assert_eq!(
                matches!(
                    &failure,
                    AdmissionFailure::NativeRejection {
                        code: "contract" | "decoded_view" | "coefficient_domain",
                        ..
                    }
                ),
                matches!(case, "contract" | "decoded_view" | "coefficient_domain"),
                "{case}: {failure:?}"
            );
            let error = failure.into_diagnostic();
            assert_eq!(error.code, code, "{case}: {error}");
            assert!(start.elapsed() < Duration::from_secs(2));
        }
        let legacy_directory = directory.join("legacy");
        std::fs::create_dir(&legacy_directory).unwrap();
        let legacy_checker = legacy_directory.join("contract");
        let legacy_fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/verification_v030/native-edition-context/process-failure.sh");
        symlink(&legacy_fixture, &legacy_checker).unwrap();
        let failure =
            invoke(&legacy_checker, vec![0; 64], false, Duration::from_secs(2)).unwrap_err();
        assert!(matches!(&failure, AdmissionFailure::Infrastructure(_)));
        let error = failure.into_diagnostic();
        assert_eq!(error.code, "io");
        assert!(error.message.contains("request identity"));
        let unavailable = invoke(
            &directory.join("absent"),
            vec![],
            false,
            Duration::from_millis(100),
        )
        .unwrap_err();
        assert!(
            matches!(unavailable, AdmissionFailure::Infrastructure(error) if error.code == "io")
        );
    }
}
