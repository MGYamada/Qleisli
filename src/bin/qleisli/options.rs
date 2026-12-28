use qleisli::frontend::project::SourcePolicy;
use qleisli::interchange::native::CoefficientParadigm;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::PathBuf;

pub(super) const ECOSYSTEM_HELP: &str = "Qleisli tools

Qleisli and its tools are independent projects. They are not affiliated with,
endorsed by, or sponsored by the Rust Project or the Rust Foundation.

qlirgo: project and package orchestration.
qlilint: Qleisli linting from v0.3.1. Earlier companion releases use qlinties.
qlifmt: Qleisli source formatting.
qlidoc: Qleisli API documentation.
qleisliup and qleisliup-init: installation and toolchain selection.
These tools are distributed separately; consult their own documentation.

QLT — Qleisli Testsuite: mathematical tests.
QDB — Qleisli Debugger: failure/obligation navigation.
QCP — Qleisli Circuit Profiler: circuit/resource profiling.
Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB.

This help is documentation only; it does not check programs or issue accepted handles.
Documentation: https://github.com/MGYamada/Qleisli/blob/main/docs/src/introduction.md
";

/// Full command help shown on request or after a text usage diagnostic.
pub(super) const USAGE: &str = "usage:
  qleisli --help | qleisli help
  qleisli --version
  qleisli help ecosystem
  qleisli test <source-root> [--qrate] [--format=json]
  qleisli profile <source-root> --entry=MODULE::FUNCTION [--format=json]
  qleisli check <source-root> [--entry-only] [--format=json] [source-options]
  qleisli run <source-root> [--format=json | --show-exact-zeros] [source-options]
  qleisli think uncompute <source-root> --method=baseline --out=PATH (experimental)
  qleisli think uncompute --help (including explicit Codex options)
  qleisli run <source-root> --qraii=PATH (experimental, offline)
  qleisli sample <source-root> --shots=N --seed=S [--format=json] [source-options]
  qleisli emit-ir <source-root> --output=PATH [--format=json] [source-options]
  qleisli verify-ir <artifact-file> --edition=2026 [--against=REQUEST] [--paradigm=R_3|R_infty] [--lean-kernel=PATH] [--format=json]
  qleisli engineering compare-pure ACTUAL --edition=2026 --against=REQUEST [--lean-kernel=PATH] [--format=json]
  qleisli engineering compare-pure-tensor ACTUAL --edition=2026 --against=REQUEST [--lean-kernel=PATH] [--format=json]
  qleisli engineering compare-instrument ACTUAL --edition=2026 --against=REQUEST [--lean-kernel=PATH] [--format=json]
  qleisli engineering compare-openqasm3 TARGET --edition=2026 --against=REQUEST [--lean-kernel=PATH] [--format=json]
  qleisli engineering compare-openqasm3-gate TARGET --edition=2026 --against=REQUEST [--lean-kernel=PATH] [--format=json]
  qleisli doc <source-file> [--source-bytes=N --project-bytes=N | --legacy-source-limits]
  qleisli <check|run|sample|emit-proposal> --entry=MODULE::FUNCTION --module=NAME=PATH [selected-source-options]
  qleisli interop <check|run|sample|emit-ir|emit-qasm|emit-qir> <file|-> --input=<qasm|qirf> --edition=2026 [--shots=N --seed=S] [--lean-kernel=PATH]
  qleisli interop <check|run|sample|emit-ir|emit-qasm|emit-qir> <source> --input=qli [--expect-edition=2026] [--shots=N --seed=S] [--lean-kernel=PATH]
  qleisli interop emit-qasm <source> --input=qli --resources [--expect-edition=2026] [--lean-kernel=PATH]
  qleisli interop emit-llq <file|-> --input=qirf --edition=2026 [--output=PATH] [--lean-kernel=PATH]
  interop always returns JSON; qli input takes a project directory.
  --paradigm=R_3|R_infty selects interop coefficients (default: R_infty).
  Raw qirf/qasm interop requires --edition=2026; source projects select it in Qlirgo.toml.
  Edition selects the constitutional regime, independently of the compiler release.
source-options: --source-bytes=N --project-bytes=N, or --legacy-source-limits; --qrate
  Packaged builds select their bundled native Lean verifier automatically.
  Source builds select an audited verifier with --lean-kernel=PATH or QLEISLI_KERNEL.
  --entry-only checks concrete dependencies of main after the common project source checks.
  --work reports budgets for check, run, sample, emit-ir, emit-proposal, test and profile.
  Plain project check validates all concrete roots and also accepts libraries without main.
  --paradigm=R_3|R_infty selects exact coefficients for project checks and execution (default: R_infty).
  Project checks and execution use the finite Raw phase profile, in multiples of one eighth.
  For finer dyadic phases use --entry with --ir-profile=hierarchy and --paradigm=R_infty.
  --qrate selects the explicit [source].root in the selected directory's Qlirgo.toml.
  Byte limits are positive decimal integers; defaults: 1048576/file, 16777216/project.
  Bounded projects allow max(64, project byte limit / 1024) directory entries.
  --legacy-source-limits cannot be combined with explicit byte limits.
selected-source-options: --type=NAME=TYPE --nat=NAME=N --operation=NAME=MODULE::FUNCTION
  --operation-nat=NAME.PARAMETER=N --ir-profile=auto|raw|hierarchy
  --paradigm=R_3|R_infty selects exact coefficients; the default is R_infty.
  --operation-type=NAME.PARAMETER=TYPE binds a provider's own Basis parameters.
  --type binds exact ordinary Basis types; it is distinct from runtime --basis.
  Source builds accept --lean-kernel=PATH (alias --kernel=PATH) or QLEISLI_KERNEL.
  --request=PATH or --qpe-provider=PATH lock the hierarchy route.
  --target-openqasm=PATH --max-gates=N --max-t-gates=N check an exact selected hierarchy gate realization.
  --basis=N is hierarchy run/sample quantum input; Raw requires a closed source entry.
  Selected-source samples are bounded to 1024 shots. emit-proposal is untrusted.
  Project and interop accept --shots=1..1000000 and --seed=0..18446744073709551615 (decimal, no leading zeros).
  Raw sampling also limits execution to 1000000 steps per shot and 10000000 steps per request.
  doc produces Markdown text; verify-ir does not accept source-options.
discovery: qleisli help ecosystem introduces language/tools without a project/kernel.
  QLT: mathematical tests; QDB: failure/obligation navigation; QCP: circuit/resource profiling.
  Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB.
  qlirgo/qlilint/qlifmt/qlidoc are separate tooling; names grant no semantic authority.
  Documentation: https://github.com/MGYamada/Qleisli/blob/main/docs/src/introduction.md
  --version prints the product name and version without checking a project or loading Lean.
  It does not establish binary provenance or release qualification.
  Help and --version are text-only. Extra flags, including --format=json, are usage errors.";

pub(super) struct Options {
    pub command: String,
    pub path: PathBuf,
    pub policy: SourcePolicy,
    pub shots: Option<u64>,
    pub seed: Option<u64>,
    pub output: Option<PathBuf>,
    pub against: Option<PathBuf>,
    pub qrate: bool,
    pub entry_only: bool,
    pub show_exact_zeros: bool,
    pub lean_kernel: Option<PathBuf>,
    pub edition: Option<qleisli::edition::Edition>,
    pub paradigm: Option<CoefficientParadigm>,
}

/// Canonical unsigned decimal spelling; the caller supplies its range and type.
pub(super) fn natural<T: std::str::FromStr>(text: &str) -> Option<T> {
    if text.is_empty()
        || !text.bytes().all(|b| b.is_ascii_digit())
        || text.len() > 1 && text.starts_with('0')
    {
        None
    } else {
        text.parse().ok()
    }
}

pub(super) const DEFAULT_COEFFICIENT_PARADIGM: CoefficientParadigm = CoefficientParadigm::RInfinity;

pub(super) fn coefficient_paradigm(value: &str) -> Option<CoefficientParadigm> {
    match value {
        "R_3" => Some(CoefficientParadigm::R3),
        "R_infty" | "R_infinity" => Some(CoefficientParadigm::RInfinity),
        _ => None,
    }
}

impl Options {
    pub fn kernel(
        &self,
        edition: qleisli::edition::Edition,
    ) -> Result<qleisli::interchange::native::Kernel, qleisli::interchange::Error> {
        use qleisli::interchange::native::Kernel;
        let kernel = Kernel::new(
            Kernel::select_executable(self.lean_kernel.as_deref())?,
            edition,
        );
        Ok(kernel.with_coefficient_paradigm(self.paradigm.unwrap_or(DEFAULT_COEFFICIENT_PARADIGM)))
    }

    pub fn requested_edition(
        &self,
    ) -> Result<qleisli::edition::Edition, qleisli::interchange::Error> {
        self.edition.ok_or_else(|| qleisli::interchange::Error {
            counterexample: None,
            code: "edition",
            message: "raw verification requires --edition=2026; edition selects the constitutional regime, independently of the compiler release".into(),
            json_pointer: String::new(),
        })
    }

    pub fn parse(args: &[OsString], json: bool) -> Result<Self, String> {
        let mut positional = Vec::new();
        let mut seen = BTreeSet::new();
        let mut legacy = false;
        let (mut source, mut project, mut shots, mut seed) = (None, None, None, None);
        let (mut output, mut against) = (None, None);
        let mut qrate = false;
        let mut entry_only = false;
        let mut show_exact_zeros = false;
        let mut lean_kernel = None;
        let mut edition = None;
        let mut paradigm = None;
        for arg in args {
            let rejected = || format!("invalid or unsupported argument {arg:?}");
            let text = arg.to_str();
            if let Some(flag) = text.filter(|s| s.starts_with("--")) {
                let flag = flag.split_once('=').map_or(flag, |(name, _)| name);
                if !seen.insert(flag) {
                    return Err(format!("{flag} was specified more than once ({arg:?})"));
                }
            }
            match text {
                Some("--format=json") if json => {}
                Some("--legacy-source-limits") => legacy = true,
                Some("--qrate") => qrate = true,
                Some("--entry-only") => entry_only = true,
                Some("--work") => {}
                Some("--show-exact-zeros") if !json => show_exact_zeros = true,
                Some("--show-exact-zeros") => {
                    return Err("--show-exact-zeros conflicts with --format=json".into());
                }
                Some(s) if s.starts_with("--paradigm=") => {
                    paradigm = Some(coefficient_paradigm(&s[11..]).ok_or_else(rejected)?);
                }
                Some(s) if s.starts_with("--edition=") => {
                    edition = Some(s[10..].parse().map_err(|_| rejected())?);
                }
                Some(s) if s.starts_with("--lean-kernel=") && s.len() > 14 => {
                    lean_kernel = Some(PathBuf::from(&s[14..]));
                }
                Some(s) if s.starts_with("--source-bytes=") => {
                    source = Some(natural(&s[15..]).ok_or_else(rejected)?)
                }
                Some(s) if s.starts_with("--project-bytes=") => {
                    project = Some(natural(&s[16..]).ok_or_else(rejected)?)
                }
                Some(s) if s.starts_with("--shots=") => {
                    shots = Some(natural(&s[8..]).ok_or_else(rejected)?)
                }
                Some(s) if s.starts_with("--seed=") => {
                    seed = Some(natural(&s[7..]).ok_or_else(rejected)?)
                }
                Some(s) if s.starts_with("--output=") && s.len() > 9 => {
                    output = Some(PathBuf::from(&s[9..]));
                }
                Some(s) if s.starts_with("--against=") && s.len() > 10 => {
                    against = Some(PathBuf::from(&s[10..]));
                }
                _ if !arg.as_encoded_bytes().starts_with(b"-") => positional.push(arg),
                _ => return Err(rejected()),
            }
        }
        let [command, path, rest @ ..] = positional.as_slice() else {
            return Err("expected a source command and one path operand".into());
        };
        if let Some(extra) = rest.first() {
            return Err(format!("unexpected path operand {extra:?}"));
        }
        let command = command.to_str().ok_or("the source command must be UTF-8")?;
        if legacy && (source.is_some() || project.is_some()) {
            return Err(
                "--legacy-source-limits conflicts with --source-bytes and --project-bytes".into(),
            );
        }
        for (flag, value) in [("--source-bytes", source), ("--project-bytes", project)] {
            if value == Some(0) {
                return Err(format!("{flag} must be positive"));
            }
        }
        for (flag, forbidden) in [
            ("--output", output.is_some() && command != "emit-ir"),
            ("--against", against.is_some() && command != "verify-ir"),
            ("--shots", shots.is_some() && command != "sample"),
            ("--seed", seed.is_some() && command != "sample"),
            ("--source-bytes", source.is_some() && command == "verify-ir"),
            (
                "--project-bytes",
                project.is_some() && command == "verify-ir",
            ),
            ("--legacy-source-limits", legacy && command == "verify-ir"),
            ("--qrate", qrate && matches!(command, "verify-ir" | "doc")),
            ("--entry-only", entry_only && command != "check"),
            (
                "--work",
                seen.contains("--work") && matches!(command, "verify-ir" | "doc"),
            ),
            ("--lean-kernel", lean_kernel.is_some() && command == "doc"),
            ("--paradigm", paradigm.is_some() && command == "doc"),
            ("--edition", edition.is_some() && command != "verify-ir"),
            ("--show-exact-zeros", show_exact_zeros && command != "run"),
            ("--format=json", json && command == "doc"),
        ] {
            if forbidden {
                return Err(format!("{flag} is unavailable for {command:?}"));
            }
        }
        match command {
            "sample" => {
                let shots = shots.ok_or("sample requires --shots=N")?;
                if !(1..=1_000_000).contains(&shots) {
                    return Err("--shots must be in 1..=1000000 for sample".into());
                }
                seed.ok_or("sample requires --seed=S")?;
            }
            "emit-ir" if output.is_none() => return Err("emit-ir requires --output=PATH".into()),
            "check" | "run" | "doc" | "emit-ir" | "verify-ir" => {}
            _ => return Err(format!("unknown source command {command:?}")),
        }
        Ok(Self {
            command: command.into(),
            path: PathBuf::from(path),
            policy: if legacy {
                SourcePolicy::Legacy
            } else {
                SourcePolicy::Bounded {
                    source_bytes: source.unwrap_or(1 << 20),
                    project_bytes: project.unwrap_or(16 << 20),
                }
            },
            shots,
            seed,
            output,
            against,
            qrate,
            entry_only,
            show_exact_zeros,
            lean_kernel,
            edition,
            paradigm,
        })
    }
}
