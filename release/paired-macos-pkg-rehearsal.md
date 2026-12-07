# Rehearse the paired macOS installer

Use a trusted local paired build prepared with the
[paired CLI procedure](paired-checker-build.md). Run on a Mac matching the
target. Choose `aarch64-apple-darwin` on Apple Silicon or `x86_64-apple-darwin`
on Intel. The rehearsal uses Python 3.11+, `otool`, `pkgbuild`, `pkgutil` and
`lsbom`. It executes the supplied CLI and checker.

```sh
mkdir -p "$output_directory"
python3 scripts/rehearse_macos_pkg.py --target "$target" \
  --cli "$paired_cli" --checker "$paired_checker" \
  --notice "$lean_prefix/LICENSE" --notice "$lean_prefix/LICENSES" \
  --output-directory "$output_directory" > "$output_directory/rehearsal.json"
```

Pass `--notice` for each additional third-party notice that accompanies the
build. For dynamic GMP, pass `--gmp` with the actual `libgmp.10.dylib` file
and `--gmp-source` with the unpacked GMP source directory containing its license
texts. For static GMP, pass `--gmp-source` to include the same license texts.
The rehearsal checks the Mach-O architecture and image type of both executables
and the optional dylib. Verification of GMP linkage, source provenance and
license obligations belongs to the final package audit.
[#823](https://github.com/MGYamada/Qleisli/issues/823)
[#860](https://github.com/MGYamada/Qleisli/issues/860)

The script uses an isolated rehearsal package identifier and the install
location `/Library/Qleisli-Rehearsal/<checkout-version>`. It creates a flat
unsigned `.pkg`, expands it in a temporary directory and checks its identifier,
version, install location, full payload SHA-256 inventory, and root-owned
file types and modes. The CLI and checker remain separate executables in `bin/`.
With an empty home and only the extracted `bin/` on `PATH`, the script runs
`check`, `run` and `sample` on first-qubit and Bell outside the checkout.
It only saves the `.pkg` after those checks pass. The JSON receipt records
the archive and payload identities and test observations.

A release candidate needs its own approved install layout and source/build
identity, exact native dependency and GMP evidence, Developer ID signatures,
notarization and stapling. Qualify installation, Gatekeeper and separate online
and offline first use with the final package bytes on each native architecture.
This rehearsal expands into a temporary directory and needs no admin install.
Use the paired CLI procedure for checker refusal controls.
[#497](https://github.com/MGYamada/Qleisli/issues/497)
[#858](https://github.com/MGYamada/Qleisli/issues/858)

## Native CI rehearsals

The v0.3.2 integration branches exercise the same source commit on
`macos-15` (Apple Silicon) and `macos-15-intel` (Intel). The CI action verifies
the GNU GMP 6.3.0 source digest, builds and tests GMP for the runner, and uses
the resulting static archive for the pinned Lean checker. It binds the Rust
CLI to the built checker and verifies the first-use operations from the
expanded package. The retained evidence records the exact source identity,
toolchain versions, Mach-O load commands, GMP input and checker symbols,
and the package receipt. Each runner uses its installed macOS version as the
deployment target for this build and verifies the images' recorded minimum
versions. This evidence describes the runner used for the rehearsal. Each
runner retains a versioned unsigned package when its own checks pass. Use
the reviewed build and installer inputs
separately for the manual signing and notarization rehearsal.
[GitHub-hosted macOS runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
[#497](https://github.com/MGYamada/Qleisli/issues/497)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
