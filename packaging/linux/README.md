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
`share/licenses/GMP/`. Include any additional notices required by the build.
Keep the full clean source checkout used by the build and the approved host
policy available.

```sh
python3 scripts/rehearse_linux_package.py --source-root "$checked_source" \
  --payload "$staged_prefix" --output-directory "$output_directory" \
  --policy "$reviewed_baseline" --policy-sha256 "$trusted_baseline_digest" \
  --cli-sha256 "$checked_cli_digest" --checker-sha256 "$checked_kernel_digest" \
  > "$rehearsal_record"
```

The tool writes a versioned `.tar.gz` after reading back its inventory,
checking the extracted GNU ELF startup closure and exercising the extracted
executables. It checks the kernel's product identity with a retained caller
request, runs the first-qubit source with an empty home, and verifies that a
missing packaged checker cannot be replaced through the environment. The
receipt records the archive hash and size, source commit and tree, std source
manifest hash, installed files and observations. Keep build provenance,
GMP link inputs and the independent runtime and offline observations with that
receipt for release qualification. [#497](https://github.com/MGYamada/Qleisli/issues/497)
[#700](https://github.com/MGYamada/Qleisli/issues/700)
[#858](https://github.com/MGYamada/Qleisli/issues/858)

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
