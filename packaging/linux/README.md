# Linux x86_64 native dependency audit

On a clean instance of the reviewed Linux x86_64 baseline, supply the installed
`bin/qleisli` and `bin/qleisli-kernel` from the same trusted build. The dynamic
GNU route uses `lib/libgmp.so.10` with SONAME `libgmp.so.10` and
`$ORIGIN/../lib` as the sole RUNPATH of each executable. GNU `readelf` verifies
the ELF headers and declared dependencies. The reviewed system interpreter
reports the actual startup closure, including transitive libraries. Each
resolved file must have the expected real path and SHA-256. Keep the payload
and host baseline stable while the audit runs.
[GNU readelf](https://sourceware.org/binutils/docs/binutils/readelf.html)
[Linux dynamic loader](https://man7.org/linux/man-pages/man8/ld.so.8.html)

Supply a reviewed JSON policy and its SHA-256 from outside the payload.

| Field | Value |
| --- | --- |
| `format`, `version` | `qleisli.linux-native-baseline`, integer `1` |
| `target` | `x86_64-unknown-linux-gnu` |
| `interpreter` | Exact system interpreter path declared by the ELF files |
| `os_libraries` | Map from reviewed SONAME to canonical system `path` and `sha256`, including `ld-linux-x86-64.so.2` |
| `gmp` | Object with `path` set to `lib/libgmp.so.10` and the pinned `sha256`, or `null` for a package using a separately reviewed static GMP build |

```sh
python3 scripts/audit_linux_native.py --payload "$installed_prefix" \
  --policy "$reviewed_baseline" --policy-sha256 "$trusted_baseline_digest" \
  > "$startup_receipt"
```

The record binds the audited payload bytes and the baseline digest. The exact
candidate still requires build provenance for GMP 6.3.0 and its licenses,
identities for the released package and embedded standard library, and an
independent first-use run on the reviewed host. Record libraries loaded during
that run and compare them with the same baseline and payload. Static GMP
requires separate link-input evidence for both executables. Retain each
route's final installer digest and offline first-use receipt alongside this
startup record.
[#497](https://github.com/MGYamada/Qleisli/issues/497)
[#823](https://github.com/MGYamada/Qleisli/issues/823)
[#858](https://github.com/MGYamada/Qleisli/issues/858)
[#860](https://github.com/MGYamada/Qleisli/issues/860)

## Assemble and rehearse the paired archive

Stage the compiler built with the packaged checker feature and its matching
native kernel under `bin/`. Measure both executable digests from the trusted
build record. Include Qleisli `LICENSE` and `NOTICE` under
`share/licenses/Qleisli/`, Lean's runtime `LICENSE` under `share/licenses/Lean/`,
and GMP `COPYINGv2`, `COPYINGv3` and `COPYING.LESSERv3` under
`share/licenses/GMP/`. Run `cargo fetch --locked` and
`python3 scripts/rust_notices.py` in the source checkout before staging
`release/RUST-NOTICES.txt` as `share/licenses/Rust/THIRD-PARTY.txt`
with mode 0644. The offline payload check compares both the complete notice
file and its registry inventory with the locked source. Include any other
notices required by the build.
Keep the full clean source checkout used by the build and the approved host
policy available. Run in a fresh Linux network namespace with only loopback
and without inheriting connected sockets or using host proxies. Use a trusted
`strace` with `--kill-on-exit`. The command below creates the network namespace
and drops privileges before invoking the rehearsal.

```sh
online_netns="$(readlink /proc/self/ns/net)"
sudo unshare --net -- setpriv \
  --reuid "$(id -u)" --regid "$(id -g)" --init-groups --no-new-privs -- \
  python3 scripts/rehearse_linux_package.py --online-netns "$online_netns" \
  --source-root "$checked_source" \
  --payload "$staged_prefix" --output-directory "$output_directory" \
  --policy "$reviewed_baseline" --policy-sha256 "$trusted_baseline_digest" \
  --cli-sha256 "$checked_cli_digest" --checker-sha256 "$checked_kernel_digest" \
  > "$rehearsal_record"
```

The tool writes a versioned `.tar.gz` after reading back its inventory,
checking the extracted GNU ELF startup closure and exercising the extracted
executables. It checks the kernel's product identity with a retained caller
request and verifies that a missing packaged checker cannot be replaced
through the environment. For v0.3.2 it runs `check`, `run` and `sample`
with four shots and seed 7 for first qubit and the candidate's Bell
project. The trace must show the packaged checker in all six operations.
The v0.3.2 wide-phase preflight runs automatically, including the checked
inverse, the exact coefficient probes and the native reply stream. The
receipt records the archive hash and size, source commit and tree, std source
manifest hash, installed files, namespace identity and observed native files.
The trace follows the compiler's child processes and hashes the successful
image launches and executable file mappings. Each path must match the
extracted payload or the reviewed OS policy, including libraries loaded after
startup. The startup audit checks the kernel-provided ELF interpreter.
Observations cover the exercised operations. Use a reviewed host with stable
package and system files and without host filesystem sockets that offer network
access. Keep build provenance, GMP link inputs and independent evidence from
the final official route with this receipt for release qualification.
[Linux `strace`](https://man7.org/linux/man-pages/man1/strace.1.html)
[Linux network namespaces](https://man7.org/linux/man-pages/man7/network_namespaces.7.html)
[#497](https://github.com/MGYamada/Qleisli/issues/497)
[#700](https://github.com/MGYamada/Qleisli/issues/700)
[#858](https://github.com/MGYamada/Qleisli/issues/858)

Use a separate clean networked host for online first use. Invoke the same
Python command directly with `--online-first-use`, omitting `--online-netns`
and the namespace wrapper. Use a fresh output directory and retain the
online rehearsal record separately. Compare both resulting archive digests
and sizes to the selected candidate. The online check records the network
namespace and requires an interface beyond loopback. Verify connectivity
independently as part of host setup.

## Verify the public GitHub Releases archive offline

After the qualified bytes are exposed, fetch the archive from its versioned
public GitHub Releases URL. Take the candidate rehearsal record and its trusted
SHA-256 from the approved release evidence. Set `asset_url` to the URL of the
exact asset, such as the following v0.3.2 path.

```sh
asset_url="https://github.com/MGYamada/Qleisli/releases/download/v0.3.2/qleisli-0.3.2-x86_64-unknown-linux-gnu.tar.gz"
curl --disable --fail --location --proto '=https' --proto-redir '=https' \
  --output "$downloaded_archive" "$asset_url"
```

Use the original download for the fresh offline check. Start with the reviewed
host baseline and the clean candidate source checkout used for the build.

```sh
online_netns="$(readlink /proc/self/ns/net)"
sudo unshare --net -- setpriv \
  --reuid "$(id -u)" --regid "$(id -g)" --init-groups --no-new-privs -- \
  python3 scripts/verify_linux_public_archive.py \
  --online-netns "$online_netns" --source-root "$checked_source" \
  --download "$downloaded_archive" --asset-url "$asset_url" \
  --candidate-record "$candidate_rehearsal_record" \
  --candidate-record-sha256 "$trusted_candidate_record_digest" \
  --policy "$reviewed_baseline" > "$public_offline_receipt"
```

The verifier checks the downloaded archive's size and SHA-256 before unpacking
it. It repeats the paired native dependency audit and offline first use, then
compares the installed files, startup closure and first-use results against the
offline candidate record. For v0.3.2 this includes the seeded samples and the
complete wide-phase observation. Missing or different wide-phase evidence
fails verification. Repeat on a fresh networked host with `--online-first-use`
as above, using the same offline candidate record and a separate output file.
The receipt includes the acquisition URL supplied by the operator,
candidate record SHA-256, verified archive identity and observations from this run.
Retain it with the acquisition and separate online first-use evidence for the same
public route. The approved release evidence supplies the candidate record digest and
the authenticated snapshot used for official offline qualification.
[GitHub Releases](https://docs.github.com/en/repositories/releasing-projects-on-github/linking-to-releases)
[curl manual](https://curl.se/docs/manpage.html)
[#858](https://github.com/MGYamada/Qleisli/issues/858)

## Manual hosted rehearsal

Use the [paired-package workflow dispatch](../../release/paired-macos-pkg-rehearsal.md#manual-hosted-rehearsal)
to build and exercise the Linux archive on Ubuntu 24.04 x86_64 at the reviewed
commit. The job builds GMP from the Linux entry of `packaging/baselines.toml`
and links the checker and the CLI against that one archive. It retains the
archive, ELF metadata, the GMP and paired build receipts, the pinned `gmp.h`
and `libgmp.a`, and the result of running the extracted pair inside a separate
network namespace.

The hosted job writes a development record with format
`qleisli.linux-development-package-rehearsal`. Its `--development-pair`
input is the preceding `paired-native-build.json` for the same commit and
target. Both staged executable hashes must match that receipt. The runner
measures its own loader and system libraries, so the resulting policy
digest describes that run only. Public archive verification rejects this
record even if its exact digest is supplied. Produce a separate candidate
rehearsal using the independently reviewed policy and trusted build inputs
[above](#assemble-and-rehearse-the-paired-archive).

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
