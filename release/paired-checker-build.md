# Build the paired Qleisli CLI

Use a target-native `qleisli-kernel` prepared for the package. Complete all
byte-changing steps on the checker first, including stripping, Mach-O load path
changes and signing. Measure those final bytes. Build the CLI for the same
target with `cargo build --locked --release --bin qleisli --features packaged-kernel`.
Set `QLEISLI_PACKAGED_KERNEL_BYTES` and `QLEISLI_PACKAGED_KERNEL_SHA256` for the
build. The digest uses lowercase hexadecimal digits. Missing or invalid input
stops the build.

Install `qleisli` and `qleisli-kernel` as distinct executable files in the
same directory. A user-facing link to the CLI may live elsewhere. Give
users read and execute access and restrict writes to the package administrator.
The CLI resolves its own location and checks the checker size and SHA-256 before
its first native request. It checks the verified file's metadata again before
each checker process starts and removes native loader override variables from
the child environment. The file checks assume the installed tree is stable
during execution. Explicit checker flags are unavailable in this build, and
runtime `QLEISLI_KERNEL` has no effect.

Run `python3 scripts/check_paired_checker.py --cli PATH --checker PATH` on
the target before assembling a candidate. The check runs a small project in a
temporary layout and verifies refusals for missing, mismatched and symlinked
checker files. The normal build without the feature retains explicit source
build selection. Report fields about release attestation keep their existing
meaning. The built-in digest records the expected checker bytes for this CLI.
The installer signature, release approval and official acquisition evidence
authorize the package as a whole.

On macOS, use the [installer rehearsal](paired-macos-pkg-rehearsal.md) to check
the staged layout and exercise the extracted pair.
