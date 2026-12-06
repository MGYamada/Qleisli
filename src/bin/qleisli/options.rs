use qleisli::frontend::project::SourcePolicy;
use qleisli::interchange::native::CoefficientParadigm;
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
These analysis commands are planned for future releases.

This help is documentation only; it does not check programs or issue accepted handles.
Documentation: https://github.com/MGYamada/Qleisli/blob/main/docs/src/introduction.md
";

/// Shared by text and machine-readable usage diagnostics.
pub(super) const USAGE: &str = "usage:
  qleisli --help | qleisli help
  qleisli help ecosystem
  qleisli check <source-root> [--format=json] [source-options]
  qleisli run <source-root> [--format=json | --show-exact-zeros] [source-options]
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
  interop always returns JSON; qli input takes a project directory.
  --paradigm=R_3|R_infty selects interop coefficients (default: R_infty).
  Raw qirf/qasm interop requires --edition=2026; source projects select it in Qlirgo.toml.
  Edition selects the constitutional regime, independently of the compiler release.
source-options: --source-bytes=N --project-bytes=N, or --legacy-source-limits; --qrate
  --lean-kernel=PATH selects the required native Lean verifier (or set QLEISLI_KERNEL).
  Use an explicitly built/audited native kernel. No automatic download or fallback.
  --paradigm=R_3|R_infty selects exact coefficients for project checks and execution (default: R_infty).
  --qrate selects the explicit [source].root in the selected directory's Qlirgo.toml.
  Byte limits are positive decimal integers; defaults: 1048576/file, 16777216/project.
  Bounded projects allow max(64, project byte limit / 1024) directory entries.
  --legacy-source-limits cannot be combined with explicit byte limits.
selected-source-options: --type=NAME=TYPE --nat=NAME=N --operation=NAME=MODULE::FUNCTION
  --operation-nat=NAME.PARAMETER=N --ir-profile=auto|raw|hierarchy
  --paradigm=R_3|R_infty selects exact coefficients; the default is R_infty.
  --operation-type=NAME.PARAMETER=TYPE binds a provider's own Basis parameters.
  --type binds exact ordinary Basis types; it is distinct from runtime --basis.
  --lean-kernel=PATH (alias --kernel=PATH), or QLEISLI_KERNEL
  --request=PATH or --qpe-provider=PATH lock the hierarchy route.
  --target-openqasm=PATH --max-gates=N --max-t-gates=N check an exact selected hierarchy gate realization.
  --basis=N is hierarchy run/sample quantum input; Raw requires a closed source entry.
  Selected-source samples are bounded to 1024 shots. emit-proposal is untrusted.
  Project and interop accept --shots=1..1000000 and --seed=0..18446744073709551615 (decimal, no leading zeros).
  Raw sampling also limits execution to 1000000 steps per shot and 10000000 steps per request.
  doc produces Markdown text; verify-ir does not accept source-options.
discovery: qleisli help ecosystem introduces language/tools without a project/kernel.
  QLT: mathematical tests; QDB: failure/obligation navigation; QCP: circuit/resource profiling.
  These analysis commands are planned for future releases.
  qlirgo/qlilint/qlifmt/qlidoc are separate tooling; names grant no semantic authority.
  Documentation: https://github.com/MGYamada/Qleisli/blob/main/docs/src/introduction.md
  Help is text-only; invalid/extra flags, including --format=json, remain usage errors.";

pub(super) struct Options {
    pub command: String,
    pub path: PathBuf,
    pub policy: SourcePolicy,
    pub shots: Option<u64>,
    pub seed: Option<u64>,
    pub output: Option<PathBuf>,
    pub against: Option<PathBuf>,
    pub qrate: bool,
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
        let kernel = match &self.lean_kernel {
            Some(path) => qleisli::interchange::native::Kernel::new(path, edition),
            None => qleisli::interchange::native::Kernel::selected(edition)?,
        };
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

    pub fn parse(args: &[OsString], json: bool) -> Option<Self> {
        let mut positional = Vec::new();
        let (mut format, mut legacy) = (false, false);
        let (mut source, mut project, mut shots, mut seed) = (None, None, None, None);
        let (mut output, mut against) = (None, None);
        let mut qrate = false;
        let mut show_exact_zeros = false;
        let mut lean_kernel = None;
        let mut edition = None;
        let mut paradigm = None;
        for arg in args {
            match arg.to_str() {
                Some("--format=json") if json && !format => format = true,
                Some("--legacy-source-limits") if !legacy => legacy = true,
                Some("--qrate") if !qrate => qrate = true,
                Some("--show-exact-zeros") if !json && !show_exact_zeros => show_exact_zeros = true,
                Some(s) if s.starts_with("--paradigm=") && paradigm.is_none() => {
                    paradigm = Some(coefficient_paradigm(&s[11..])?);
                }
                Some(s) if s.starts_with("--edition=") && edition.is_none() => {
                    edition = Some(s[10..].parse().ok()?);
                }
                Some(s)
                    if s.starts_with("--lean-kernel=") && lean_kernel.is_none() && s.len() > 14 =>
                {
                    lean_kernel = Some(PathBuf::from(&s[14..]));
                }
                Some(s) if s.starts_with("--source-bytes=") && source.is_none() => {
                    source = Some(natural(&s[15..])?)
                }
                Some(s) if s.starts_with("--project-bytes=") && project.is_none() => {
                    project = Some(natural(&s[16..])?)
                }
                Some(s) if s.starts_with("--shots=") && shots.is_none() => {
                    shots = Some(natural(&s[8..])?)
                }
                Some(s) if s.starts_with("--seed=") && seed.is_none() => {
                    seed = Some(natural(&s[7..])?)
                }
                Some(s) if s.starts_with("--output=") && output.is_none() && s.len() > 9 => {
                    output = Some(PathBuf::from(&s[9..]));
                }
                Some(s) if s.starts_with("--against=") && against.is_none() && s.len() > 10 => {
                    against = Some(PathBuf::from(&s[10..]));
                }
                _ if !arg.as_encoded_bytes().starts_with(b"-") => positional.push(arg),
                _ => return None,
            }
        }
        if format != json
            || positional.len() != 2
            || legacy && (source.is_some() || project.is_some())
            || source == Some(0)
            || project == Some(0)
        {
            return None;
        }
        let command = positional[0].to_str()?;
        if command != "emit-ir" && output.is_some()
            || command != "verify-ir" && against.is_some()
            || matches!(command, "emit-ir" | "verify-ir") && (shots.is_some() || seed.is_some())
            || command == "verify-ir" && (legacy || source.is_some() || project.is_some())
            || matches!(command, "verify-ir" | "doc") && qrate
            || command == "doc" && (lean_kernel.is_some() || paradigm.is_some())
            || command != "verify-ir" && edition.is_some()
            || command != "run" && show_exact_zeros
        {
            return None;
        }
        match command {
            "sample" if shots.is_some_and(|n| (1..=1_000_000).contains(&n)) && seed.is_some() => {}
            "check" | "run" if shots.is_none() && seed.is_none() => {}
            "doc" if !json && shots.is_none() && seed.is_none() => {}
            "emit-ir" if output.is_some() => {}
            "verify-ir" => {}
            _ => return None,
        }
        Some(Self {
            command: command.into(),
            path: PathBuf::from(positional[1]),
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
            show_exact_zeros,
            lean_kernel,
            edition,
            paradigm,
        })
    }
}
