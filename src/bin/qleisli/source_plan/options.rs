//! Argument contract for explicit source specialization.

use std::{collections::BTreeMap, ffi::OsString, path::PathBuf};

use qleisli::interchange::{engineering_openqasm::GateCounts, native::CoefficientParadigm};

use super::super::options::{DEFAULT_COEFFICIENT_PARADIGM, coefficient_paradigm, natural};

pub(super) const USAGE: &str =
    "usage: qleisli <check|run|sample|emit-proposal> --entry=module::function
  --module=name=PATH (repeat) --type=name=TYPE --nat=name=N (repeat)
  [--operation=name=module::function --operation-nat=name.parameter=N] (repeat)
  [--operation-type=name.parameter=TYPE] (repeat)
  [--ir-profile=auto|raw|hierarchy] [--lean-kernel=PATH]
  [--request=PATH | --qpe-provider=PATH] [--format=json]
  [--paradigm=R_3|R_infty] selects coefficients for Raw or hierarchy (default: R_infty).
  check can verify a literal gate with --target-openqasm=PATH --max-gates=N --max-t-gates=N.
  [--basis=N] [--shots=N --seed=N] [--output=PATH] [--work]
  Packaged builds use the bundled checker.
  Source builds use --lean-kernel (alias --kernel) or QLEISLI_KERNEL.
  Raw run/sample require zero runtime parameters and no quantum result.
  --basis is hierarchy run/sample-only (default 0); it is never ordinary input.
  --type binds an exact closed ordinary Basis; it does not select runtime input.
  Selected-source sample requires shots in 1..1024 and a seed.
  emit-proposal requires output. Source contracts and Meaning checks use the selected kernel.
  Module-map checking covers every declaration, native checking the selected instance.
discovery: qleisli help ecosystem introduces language/tools without a project/kernel.
  QLT: mathematical tests; QDB: failure/obligation navigation; QCP: circuit/resource profiling.
  Use qleisli test <source-root> and qleisli profile <source-root> --entry=MODULE::FUNCTION. Use qleisli debug --help for experimental QDB.
  Documentation: https://github.com/MGYamada/Qleisli/blob/main/docs/src/introduction.md";

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum IrProfile {
    #[default]
    Auto,
    Raw,
    Hierarchy,
}

pub(super) struct OpenQasmTarget {
    pub path: PathBuf,
    pub limits: GateCounts,
}

#[derive(Default)]
pub(super) struct Options {
    pub command: String,
    pub entry: String,
    pub modules: BTreeMap<String, PathBuf>,
    pub ns: BTreeMap<String, u32>,
    pub types: BTreeMap<String, String>,
    pub ops: BTreeMap<String, String>,
    pub op_ns: BTreeMap<String, BTreeMap<String, u32>>,
    pub op_types: BTreeMap<String, BTreeMap<String, String>>,
    pub kernel: Option<PathBuf>,
    pub request: Option<PathBuf>,
    pub provider: Option<PathBuf>,
    pub openqasm_target: Option<OpenQasmTarget>,
    pub output: Option<PathBuf>,
    pub basis: Option<usize>,
    pub shots: Option<usize>,
    pub seed: Option<u64>,
    pub ir_profile: IrProfile,
    pub paradigm: Option<CoefficientParadigm>,
}

/// Flags selecting this input form, including malformed/incomplete requests.
/// These never fall through to a project execution after selected parsing fails.
pub(super) fn selected(args: &[OsString]) -> bool {
    args.iter().any(|arg| {
        arg.to_str().is_some_and(|arg| {
            [
                "--entry",
                "--module",
                "--nat",
                "--type",
                "--operation",
                "--operation-nat",
                "--operation-type",
                "--ir-profile",
                "--request",
                "--qpe-provider",
                "--target-openqasm",
                "--max-gates",
                "--max-t-gates",
                "--basis",
                "--kernel",
            ]
            .iter()
            .any(|flag| arg == *flag || arg.strip_prefix(flag).is_some_and(|s| s.starts_with('=')))
        })
    })
}

pub(super) fn parse(args: &[OsString]) -> Result<Options, String> {
    let mut result = Options::default();
    let mut singleton = std::collections::BTreeSet::new();
    let mut positional = Vec::new();
    let (mut target, mut max_gates, mut max_t_gates) = (None, None, None);
    for arg in args {
        let rejected = || format!("invalid, repeated, or unsupported argument {arg:?}");
        let text = arg.to_str().ok_or_else(rejected)?;
        if !text.starts_with('-') {
            positional.push(text);
            continue;
        }
        if text == "--work" && singleton.insert("work") {
            continue;
        }
        let (flag, value) = text
            .strip_prefix("--")
            .and_then(|option| option.split_once('='))
            .ok_or_else(rejected)?;
        let flag = if flag == "kernel" {
            "lean-kernel"
        } else {
            flag
        };
        if value.is_empty()
            || !matches!(
                flag,
                "module" | "nat" | "type" | "operation" | "operation-nat" | "operation-type"
            ) && !singleton.insert(flag)
        {
            return Err(rejected());
        }
        match flag {
            "entry" => result.entry = value.into(),
            "module" => {
                let (key, path) = value.split_once('=').ok_or_else(rejected)?;
                if key.is_empty()
                    || path.is_empty()
                    || result.modules.insert(key.into(), path.into()).is_some()
                {
                    return Err(rejected());
                }
            }
            "nat" => {
                let (key, value) = value.split_once('=').ok_or_else(rejected)?;
                if key.is_empty()
                    || result
                        .ns
                        .insert(key.into(), natural(value).ok_or_else(rejected)?)
                        .is_some()
                {
                    return Err(rejected());
                }
            }
            "type" => {
                let (key, value) = value.split_once('=').ok_or_else(rejected)?;
                if key.is_empty()
                    || value.is_empty()
                    || result.types.insert(key.into(), value.into()).is_some()
                {
                    return Err(rejected());
                }
            }
            "operation" => {
                let (key, definition) = value.split_once('=').ok_or_else(rejected)?;
                if key.is_empty()
                    || definition.is_empty()
                    || result.ops.insert(key.into(), definition.into()).is_some()
                {
                    return Err(rejected());
                }
            }
            "operation-nat" => {
                let (key, value) = value.split_once('=').ok_or_else(rejected)?;
                let (operation, name) = key.split_once('.').ok_or_else(rejected)?;
                if operation.is_empty()
                    || name.is_empty()
                    || result
                        .op_ns
                        .entry(operation.into())
                        .or_default()
                        .insert(name.into(), natural(value).ok_or_else(rejected)?)
                        .is_some()
                {
                    return Err(rejected());
                }
            }
            "operation-type" => {
                let (key, value) = value.split_once('=').ok_or_else(rejected)?;
                let (operation, name) = key.split_once('.').ok_or_else(rejected)?;
                if operation.is_empty()
                    || name.is_empty()
                    || value.is_empty()
                    || result
                        .op_types
                        .entry(operation.into())
                        .or_default()
                        .insert(name.into(), value.into())
                        .is_some()
                {
                    return Err(rejected());
                }
            }
            "lean-kernel" => result.kernel = Some(value.into()),
            "request" => result.request = Some(value.into()),
            "qpe-provider" => result.provider = Some(value.into()),
            "target-openqasm" => target = Some(value.into()),
            "max-gates" => max_gates = Some(natural(value).ok_or_else(rejected)?),
            "max-t-gates" => max_t_gates = Some(natural(value).ok_or_else(rejected)?),
            "output" => result.output = Some(value.into()),
            "basis" => result.basis = Some(natural(value).ok_or_else(rejected)?),
            "shots" => result.shots = Some(natural(value).ok_or_else(rejected)?),
            "seed" => result.seed = Some(natural(value).ok_or_else(rejected)?),
            "paradigm" => {
                result.paradigm = Some(coefficient_paradigm(value).ok_or_else(rejected)?);
            }
            "ir-profile" => {
                result.ir_profile = match value {
                    "auto" => IrProfile::Auto,
                    "raw" => IrProfile::Raw,
                    "hierarchy" => IrProfile::Hierarchy,
                    _ => return Err(rejected()),
                }
            }
            "format" if value == "json" => {}
            _ => return Err(rejected()),
        }
    }
    if let Some(extra) = positional.get(1) {
        return Err(format!("unexpected selected-source operand {extra:?}"));
    }
    let command = *positional
        .first()
        .ok_or("expected a selected-source command")?;
    if result.entry.is_empty() {
        return Err("selected-source commands require --entry=MODULE::FUNCTION".into());
    }
    if result.modules.is_empty() {
        return Err("selected-source commands require --module=NAME=PATH".into());
    }
    if result.request.is_some() && result.provider.is_some() {
        return Err("--request and --qpe-provider are mutually exclusive".into());
    }
    for (flag, name) in [
        (
            "--operation-nat",
            result
                .op_ns
                .keys()
                .find(|key| !result.ops.contains_key(*key)),
        ),
        (
            "--operation-type",
            result
                .op_types
                .keys()
                .find(|key| !result.ops.contains_key(*key)),
        ),
    ] {
        if let Some(name) = name {
            return Err(format!(
                "{flag} for {name:?} requires a matching --operation"
            ));
        }
    }
    let no_hierarchy = result.ir_profile == IrProfile::Raw || command == "emit-proposal";
    for (flag, forbidden) in [
        ("--request", no_hierarchy && result.request.is_some()),
        ("--qpe-provider", no_hierarchy && result.provider.is_some()),
        (
            "--output",
            command != "emit-proposal" && result.output.is_some(),
        ),
        (
            "--paradigm",
            command == "emit-proposal" && result.paradigm.is_some(),
        ),
        ("--shots", command != "sample" && result.shots.is_some()),
        ("--seed", command != "sample" && result.seed.is_some()),
        (
            "--basis",
            !matches!(command, "run" | "sample") && result.basis.is_some(),
        ),
    ] {
        if forbidden {
            return Err(format!(
                "{flag} is unavailable for this {command:?} invocation"
            ));
        }
    }
    match command {
        "sample" => {
            let shots = result
                .shots
                .ok_or("selected-source sample requires --shots=N")?;
            if !(1..=1024).contains(&shots) {
                return Err("--shots must be in 1..=1024 for selected-source sample".into());
            }
            result
                .seed
                .ok_or("selected-source sample requires --seed=S")?;
        }
        "emit-proposal" if result.output.is_none() => {
            return Err("emit-proposal requires --output=PATH".into());
        }
        "check" | "run" | "emit-proposal" => {}
        _ => return Err(format!("unknown selected-source command {command:?}")),
    }
    result.command = command.into();
    match (target, max_gates, max_t_gates) {
        (None, None, None) => {}
        (Some(path), Some(gates), Some(t_gates))
            if result.command == "check"
                && result.ir_profile != IrProfile::Raw
                && result.provider.is_none() =>
        {
            result.ir_profile = IrProfile::Hierarchy;
            result.openqasm_target = Some(OpenQasmTarget {
                path,
                limits: GateCounts { gates, t_gates },
            });
        }
        _ => return Err("--target-openqasm, --max-gates and --max-t-gates require a hierarchy check without --qpe-provider".into()),
    }
    Ok(result)
}

impl Options {
    pub(super) fn coefficient_paradigm(&self) -> CoefficientParadigm {
        self.paradigm.unwrap_or(DEFAULT_COEFFICIENT_PARADIGM)
    }
}
