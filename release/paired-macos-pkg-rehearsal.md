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

## Automate distribution signing and notarization

Run the signing steps on a Mac with the reviewed Developer ID Application and
Installer identities in the keychain and an existing `notarytool` profile.
Use reviewed inputs for the selected target and minimum macOS. The commands
take a profile name. Store certificates and credentials in the keychain.

1. Sign the final checker before building the CLI. If bundling a GMP dylib,
   sign it too with `sign-image --kind gmp` before staging the payload.

   ```sh
   python3 scripts/sign_macos_package.py sign-image \
     --image "$unsigned_checker" --sha256 "$reviewed_checker_sha256" \
     --output "$signed_checker" --application-identity "$application_identity" \
     --team "$apple_team" --target "$target" --minimum-macos "$reviewed_minimum" > checker-signing.json
   ```

2. Use the signed checker in the [paired CLI build](paired-checker-build.md)
   and in the reviewed, script-free component package. Build on the native
   target. Keep all checker and GMP bytes unchanged from this point. Sign the
   paired CLI and assemble the installer. The script reopens the signed
   product and exercises first-qubit, Bell, and wide-phase requests through
   the bundled checker before it saves the product.

   ```sh
   python3 scripts/sign_macos_package.py prepare \
     --component "$paired_component" --sha256 "$reviewed_component_sha256" \
     --output "$signed_product" --application-identity "$application_identity" \
     --installer-identity "$installer_identity" --team "$apple_team" \
     --target "$target" --minimum-macos "$reviewed_minimum" > signed-product.json
   ```

3. Submit the exact signed product after the operator authorizes submission.
   Keep the signed product and the submission record. Supply its SHA-256
   from the reviewed signing receipt.

   ```sh
   python3 scripts/notarize_macos_package.py submit \
     --archive "$signed_product" --sha256 "$signed_product_sha256" \
     --team "$apple_team" --target "$target" --minimum-macos "$reviewed_minimum" \
     --notary-profile "$notary_profile" --submission "$submission_record"
   ```

4. Wait on that submission and staple to a new file. If the wait times out,
   run `finish` again with the same submission record and signed bytes.
   A pending record after an interrupted upload requires reconciliation with
   Apple's submission history before another upload. An invalid submission
   requires the Apple log for the recorded ID. Keep the original signed
   archive, the stapled archive, and both receipts.

   ```sh
   python3 scripts/notarize_macos_package.py finish \
     --archive "$signed_product" --sha256 "$signed_product_sha256" \
     --team "$apple_team" --target "$target" --minimum-macos "$reviewed_minimum" \
     --notary-profile "$notary_profile" --submission "$submission_record" \
     --output "$stapled_product" > stapled-product.json
   ```

   [Apple notarization workflow](https://developer.apple.com/documentation/security/customizing-the-notarization-workflow)
   [Apple distribution signing](https://developer.apple.com/documentation/xcode/creating-distribution-signed-code-for-the-mac/)

## Check GitHub runner credentials

The `macOS signing readiness` workflow runs manually from protected `main`.
The `macos-release-signing` GitHub Environment allows only the `main` branch
and requires approval from the repository owner. Disable administrator
bypass. Before granting access to the credentials, the workflow checks
these protections through the GitHub API.

Under `Settings → Environments → macos-release-signing`, set these
environment variables and secrets. Use the full certificate names including
the team ID in parentheses.

| Environment variables | Value |
| --- | --- |
| `APPLE_TEAM_ID` | Apple Developer team ID |
| `APPLE_APPLICATION_IDENTITY` | Developer ID Application certificate name |
| `APPLE_INSTALLER_IDENTITY` | Developer ID Installer certificate name |

| Environment secrets | Value |
| --- | --- |
| `DEVELOPER_ID_APPLICATION_P12_BASE64` | Base64 of the Application certificate and private key export |
| `DEVELOPER_ID_APPLICATION_P12_PASSWORD` | Password for that PKCS#12 export |
| `DEVELOPER_ID_INSTALLER_P12_BASE64` | Base64 of the Installer certificate and private key export |
| `DEVELOPER_ID_INSTALLER_P12_PASSWORD` | Password for that PKCS#12 export |
| `APPLE_NOTARY_KEY_P8_BASE64` | Base64 of the App Store Connect team API private key |
| `APPLE_NOTARY_KEY_ID` | That API key's identifier |
| `APPLE_NOTARY_ISSUER_ID` | The App Store Connect API issuer ID |

Encode each file on a single line. Store these values directly as environment
secrets. See [Apple's API key instructions](https://developer.apple.com/documentation/AppStoreConnectAPI/creating-api-keys-for-app-store-connect-api)
and [GitHub's macOS certificate guidance](https://docs.github.com/en/actions/how-tos/deploy/deploy-to-third-party-platforms/sign-xcode-applications).

With the workflow on `main`, dispatch from the Actions tab or run
`gh workflow run macos-signing-readiness.yml --ref main`. Review the run's
commit, then approve its environment deployment. The macOS runner imports
both identities into a temporary keychain, validates them, authenticates
to Apple's notary service and removes the temporary keychain and files.
A successful run records that the runner can use the configured credentials.
Candidate signing, package submission and installation qualification remain
separate release steps.

## Rehearse signing and notarization on GitHub

Leave `distribution_candidate` disabled for rehearsals. The separate
[distribution procedure](v0.3.2-distribution.md) uses a versioned prefix and
requires both installation and encrypted retention.
For [v0.3.5](v0.3.5-distribution.md), only an approved distribution
candidate may proceed. A rehearsal cannot authorize signing that version.

Use the manually dispatched macOS package signing workflow with a successful
[unsigned run](#manual-hosted-rehearsal). Supply the full source commit, the
run ID and attempt, the native target, and the SHA-256 of that target's ZIP
as recorded in the artifact metadata. The workflow checks the selected run
and artifact metadata before the operator approves the protected environment.
Approval authorizes signing and submission of this rehearsal to Apple.

The macOS job verifies the ZIP and installer inventory before it signs the
checker. It also checks the unsigned run's `gmp.h` and `libgmp.a` against that
run's GMP build receipt, its paired build receipt and `packaging/baselines.toml`,
and requires the package images to declare the reviewed macOS floor. It
relinks the paired CLI from the same source against those GMP bytes with the
signed checker's SHA-256 and records the link in `cli-build.json`. The signing
job builds no GMP of its own.
It then signs the relinked CLI and installer, submits the rehearsal, verifies
the ticket and assesses the stapled package using Gatekeeper. By default
only the source selection, signing, submission and stapling receipts leave
the runner. See [encrypted retention](#encrypted-retention) to recover
the exact final installer for independent validation.

Enable `verify_installed` for each target to verify native first use during
its rehearsal. The selected native runner checks the stapled package against
its retained SHA-256, verifies its signatures and ticket with Gatekeeper
enabled, and installs it into a clean rehearsal prefix. The same
`verify-installed` invocation checks the Installer receipt and installed
payload, and runs the first-use and wide-phase probes. It repeats the probes
with fresh user state in a network-denied process sandbox. A live loopback
control checks that the sandbox denies the connection before the probes run.
In both environments, a temporary copy of the installed CLI exercises
checker selection. It checks the paired executable despite environment,
PATH and working-directory substitutes, then requires refusals for an
explicit override, a missing checker, a symlink, a one-byte change and the
pinned v0.3.1 checker. The active installation stays intact. Earlier unsigned
archives may lack the v0.3.1 control. Their receipts omit `wrong_release`
and require a separate check before qualification.
Both observations bind the installed executable digests and stapled
package digest in `native-installation.json`. Follow the separate release
procedure for a clean offline installation of the production package.

If Apple's wait expires, consult the saved submission receipt and Apple
history before dispatching another rehearsal. GitHub job reruns skip the
signing and submission job. Choose a new dispatch after reconciling an
interrupted submission.

## Encrypted retention

This optional path keeps the exact stapled bytes for a second machine.
Use a separate RSA recipient certificate with a 3072 or 4096 bit key and
more than seven days of remaining validity. Keep the private key offline.
Never use the Apple signing keys or send the recipient private key to CI.
The macOS runner uses Homebrew OpenSSL 3. On the receiving machine, run
the commands below with OpenSSL 3 in a private directory. For a new key,
back up the encrypted private key and its passphrase separately.

```sh
umask 077
openssl req -x509 -newkey rsa:3072 -days 90 -subj /CN=Qleisli-retention \
  -keyout recipient.key -outform DER -out recipient.der
openssl base64 -A -in recipient.der
shasum -a 256 recipient.der
```

Set the public certificate's single-line base64 output as the
`MACOS_RETENTION_CERTIFICATE_DER_BASE64` variable in `macos-release-signing`.
Independently check the recipient fingerprint with the key holder. Supply
that 64-character lowercase hex digest as `retention_certificate_sha256`
and select `verify_installed`. Leave the digest empty for receipts alone.
The workflow checks the pin and performs a trial encryption before signing.
It requires the previous-release checker and successful native installation,
including the network-denied checks, before sealing the installer.

Download both artifacts from the approved run and attempt within seven days.
The installer artifact contains only `stapled.pkg.cms`. The receipt artifact
includes `encrypted-package.json`, which binds both digests and the recipient.
Verify the run, source commit, target, certificate fingerprint and archive
digest against the independently retained selection and stapling records.
Authenticated encryption protects the payload. The approved run and its
receipts establish provenance. Decrypt to a new file and verify it before use.

```sh
set -eu
umask 077
receipt=encrypted-package.json
test "$(shasum -a 256 recipient.der | cut -d' ' -f1)" = "$(jq -er .recipient_der_sha256 "$receipt")"
test "$(shasum -a 256 stapled.pkg.cms | cut -d' ' -f1)" = "$(jq -er .cms_sha256 "$receipt")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/installer.pkg" && rmdir "$tmp"' EXIT
openssl cms -decrypt -binary -inform DER -inkey recipient.key \
  -in stapled.pkg.cms -out "$tmp/installer.pkg"
actual=$(shasum -a 256 "$tmp/installer.pkg" | cut -d' ' -f1)
test "$actual" = "$(jq -er .archive.sha256 "$receipt")"
test "$actual" = "$(jq -er .archive.sha256 stapled-product.json)"
test "$actual" = "$(jq -er .archive.sha256 native-installation.json)"
test ! -e verified.pkg && test ! -L verified.pkg || exit 1
cp -n "$tmp/installer.pkg" verified.pkg
```

Recheck the ticket, Gatekeeper, signatures and installation on the intended
native host. Preserve the receipts with the recovered bytes. The retention
step grants no permission to publish or promote them.

## Qualify installation on each native Mac

Use a clean Apple Silicon Mac for the ARM package and a clean Intel Mac for
the Intel package. Bring the exact versioned stapled archive and its reviewed
SHA-256. Leave Gatekeeper enabled and install using macOS Installer with its
normal authorization. After installation, verify Gatekeeper, the Installer
receipt, the installed files, and native first use. Supply the matching
v0.3.1 control from the unsigned rehearsal. The verifier checks its target
digest against `packaging/legacy-kernels.toml`. Use `--offline-first-use`
to repeat the installed probes with process-level network denial.

```sh
python3 scripts/notarize_macos_package.py verify-installed \
  --legacy-kernel "$legacy_checker" \
  --archive "$stapled_product" --sha256 "$stapled_product_sha256" \
  --team "$apple_team" --target "$target" --minimum-macos "$reviewed_minimum" > native-installation.json
```

Retain separate records for clean online and offline installation. For the
offline run, acquire the package and its authenticated evidence first, then
disconnect a separate clean host or restore a clean image before installation.
Record the network isolation and acquisition independently. Repeat on the
public download once its separate publication is approved.

## Manual hosted rehearsal

Choose `unsigned-package-linux.yml` for Ubuntu 24.04 x86_64,
`unsigned-package-macos-arm64.yml` for Apple Silicon, or
`unsigned-package-macos-intel.yml` for Intel. Each workflow is independent
and manually dispatched. Set `SOURCE_REF` to the reviewed ref,
`SOURCE_SHA` to its full commit ID and `WORKFLOW` to the chosen file.

```sh
gh workflow run "$WORKFLOW" --repo MGYamada/Qleisli \
  --ref "$SOURCE_REF" --field source_commit="$SOURCE_SHA"
```

Each run verifies the native runner, the exact checkout and the compiler and
AC5 locks before the native build. The verified package artifact follows the
compatibility checks and AC5. Failed runs retain diagnostic evidence under a
separate artifact name.

The hosted Linux rehearsal is development-only. It checks the staged
executables against the paired build receipt for that commit, but measures
the system library policy on the same runner. Its development record cannot
qualify a public archive. The [Linux candidate procedure](../packaging/linux/README.md#assemble-and-rehearse-the-paired-archive)
requires a separately reviewed policy and trusted executable digests.

`packaging/baselines.toml` names the GMP 6.3.0 source digest and, for each
target, its runner, the GMP triple, the fixed mpn path that configure must
select and the minimum macOS release (15.0) or Linux baseline. Intel macOS uses
the core2 path, because the x86_64/k8 code that `x86_64-apple-darwin` selects
fails GMP's own tests on macOS.
`scripts/build_pinned_gmp.py` verifies the source digest, builds GMP once for
the target with that triple, runs `make check`, and writes
`evidence/gmp-build.json` with the selected configuration, test summary and
archive and header digests. It refuses a different mpn path and, on macOS,
an object whose minimum OS differs from the floor. Each configure, build,
test and install step has a time limit.

These steps and the receipt's tool probes inherit only `PATH`, `HOME` and
`TMPDIR`. The script sets `LC_ALL=C`, `ZERO_AR_DATE=1` and the reviewed
deployment target on macOS. It rejects nonempty compiler or configuration
overrides listed in `AMBIENT`, including `MAKEFLAGS`, `GNUMAKEFLAGS`,
`MFLAGS`, `MAKEFILES`, `MAKE`, `AR`, `ARFLAGS`, `RANLIB`, `NM`, `M4`, `CPP`,
`AS` and `LD`. Other unlisted variables are dropped. Tool selection still
depends on the host and its executable search path.

For the D12 baseline procedure, `scripts/build_paired_native.py pair`
requires a clean checkout before the build and checks the same commit and
clean state before recording the receipt. It extracts the checker,
`Audit.lean`, the imported source fixture and the compiler from that commit.
The checker builds in fresh staging without the checkout's Lake cache,
using a disposable copy of the Lean toolchain in which only `lib/libgmp.a`
is replaced. The runner's own toolchain stays unchanged. The builder
checks the staged sources, audits the compiled declarations and replays
`QleisliKernel` and `Main` with `leanchecker --fresh` from the same copy.
Inspect `lean-audit.log`, `lean-replay-QleisliKernel.log` and
`lean-replay-Main.log` in the evidence directory. A failure stops the
build before it issues a receipt.

Both `pair` and the signed-checker `cli` command refuse compiler, wrapper,
flag and linker overrides listed in `REFUSED` and `REFUSED_PATTERN`,
including `RUSTC`, `CARGO_BUILD_RUSTC`, `CC` and `AR`. Cargo inherits only
`HOME`, `TMPDIR`, `CARGO_HOME` and `CARGO_NET_OFFLINE`. The builder sets its
own search path, selects the recorded Rust toolchain's `rustc`, fixes the
shim tools to `/usr/bin/cc` and `/usr/bin/ar`, and records all three paths.
When the selected macOS toolchain provides `libLLVM.dylib`, the builder
sets the library fallback path for `rust-objcopy` to that toolchain's `lib`.
Host tools and Cargo home configuration still require a trusted build host.

The CLI embeds the audited checker's digest and links against the same GMP
archive with a linker map. `evidence/paired-native-build.json` records the checker link command and
search paths, the GMP archive that the CLI map names, the GMP symbols and
minimum OS of both executables, and the Lean and Rust toolchains. The action
then verifies first use and the wide-phase probes from the expanded package.
It checks the rehearsed pair against the pinned v0.3.1 checker for its target
in `evidence/legacy-compatibility.json`: the published `aarch64-apple-darwin`
archive, or on Intel a rebuild from the v0.3.1 tag that must match the pinned
digest in `packaging/legacy-kernels.toml` (#823, D15). All three hosts also
retain the finite-matrix and gate comparisons in `evidence/matrix-wire-cutover.json`.
The report checks version 1 with the pinned v0.3.1 reader and version 2 with
the candidate. It also records the candidate's refusal of version-1 matrices.
Earlier rehearsal reports remain in `evidence/legacy-r3-compatibility.json` and
`evidence/r3-gate-compatibility.json`.
The Mac artifacts retain the pinned checker as a negative control in
`evidence/v0.3.1-compatibility-checker` outside the installer.
The same pair is then
timed at each provisional wide limit and one step past it in
`evidence/wide-limit-timings.json`, and the AC5 benchmarks run three times on
the rehearsal's GMP in `evidence/ac5-benchmark-*.txt` (#823, D4).
Each successful run retains a versioned unsigned package together with the
source and workflow identities, both build receipts, `gmp.h` and `libgmp.a`,
Mach-O load commands, build logs, and package receipt. The signing rehearsal
reuses those GMP bytes.
[GitHub-hosted macOS runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
[#497](https://github.com/MGYamada/Qleisli/issues/497)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
