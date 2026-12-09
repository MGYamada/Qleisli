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
and the optional dylib. It records their minimum macOS versions with the host
version and refuses an image that requires a newer release before packaging.
The final package audit verifies GMP linkage, source provenance and license obligations.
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

## Check a manually built product archive

For a per-target product archive, prepare a product requirements property list
with a single `arch` array entry (`arm64` or `x86_64`) and a single `os` array
entry for the reviewed minimum macOS version. Use the selected component as
input to `productbuild` and keep the generated Distribution for review.

```sh
productbuild --synthesize --product "$product_requirements_plist" \
  --package "$component_pkg" "$distribution_xml"
productbuild --distribution "$distribution_xml" \
  --package-path "$(dirname "$component_pkg")" "$product_pkg"
```

Check the unsigned product before manual signing, then repeat on the stapled
package using its own recorded SHA-256. The verifier expands a temporary copy,
checks the single architecture and reviewed minimum in the Distribution,
and inspects the CLI, checker and any bundled GMP dylib. It records those
minimum versions and the exact expanded payload inventory.

```sh
python3 scripts/check_macos_product_archive.py \
  --archive "$product_pkg" --archive-sha256 "$recorded_archive_sha256" \
  --target "$target" --minimum-macos "$reviewed_minimum_macos" > product-check.json
```

Use the final signed and stapled archive for the separate native installation,
Gatekeeper, and online and offline first-use checks.
[#497](https://github.com/MGYamada/Qleisli/issues/497)
[#860](https://github.com/MGYamada/Qleisli/issues/860)

## Manual hosted rehearsal

The paired-package rehearsal runs on `macos-15` (Apple Silicon),
`macos-15-intel` (Intel), and Ubuntu 24.04 x86_64. Set `SOURCE_REF` to the
reviewed ref and `SOURCE_SHA` to its full commit ID. Each runner checks that
the ref selected for the dispatch matches that commit before building.

```sh
gh workflow run ci.yml --repo MGYamada/Qleisli \
  --ref "$SOURCE_REF" --field paired_rehearsal_commit="$SOURCE_SHA"
```

The action verifies the GNU GMP 6.3.0 source digest, builds and tests GMP for
the runner, and links both the Lean checker and the staged Rust CLI to the
resulting static archive. It checks the wide Lean dispatcher's source and
compiled declarations before linking, binds the Rust CLI to the resulting
checker, and verifies first use and the wide-phase probes from the expanded
package. Each runner builds for its installed macOS release and records the
images' minimum OS versions. Each successful run retains a versioned unsigned
package together with the source and workflow identities, toolchain versions,
Mach-O load commands, GMP inputs and symbols for both executables, build logs,
and package receipt. Use the reviewed build
and installer inputs for the separate manual signing and notarization
rehearsal.
[GitHub-hosted macOS runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
[#497](https://github.com/MGYamada/Qleisli/issues/497)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
