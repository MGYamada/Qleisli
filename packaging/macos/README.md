# macOS native dependency audit

The installed payload contains a native `bin/qleisli` and
`bin/qleisli-kernel`. The static audit covers thin macOS Mach-O images for
`aarch64-apple-darwin` and `x86_64-apple-darwin` separately. It hashes and
inspects the exact installed files, follows the bundled GMP dependency when
present, and records the SDK, minimum macOS version and dylib versions for
each image. The dependency traversal ends at exact OS install names in the
trusted host policy. Apple resolves these names through dyld, including
libraries in the shared cache. [Dynamic Library Overview](https://developer.apple.com/library/archive/documentation/DeveloperTools/Conceptual/DynamicLibraries/100-Articles/OverviewOfDynamicLibraries.html)

## Link and audit the payload

Run `cargo fetch --locked` before the rehearsal. Both architectures stage
`release/RUST-NOTICES.txt` as `share/licenses/Rust/THIRD-PARTY.txt` with
mode 0644. The rehearsal regenerates the notices from the verified archives.
The expanded component and signed product checks compare the installed
file with the original inventory and bytes.

Use the deployment target selected for the exact candidate and host. Pass it
to both the Rust build and the fresh Lean build through
`MACOSX_DEPLOYMENT_TARGET`. Lean 4.35.0 defaults to `99.0` when the variable
is absent. The audit reads the actual Mach-O deployment command and rejects
an image that advertises a minimum above the declared baseline.
[Lean 4.35.0 compiler wrapper](https://github.com/leanprover/lean4/blob/v4.35.0/src/Leanc.lean)

For a dynamic GMP build, use `lib/libgmp.10.dylib` in the installed payload
with install name `@rpath/libgmp.10.dylib`. The executables may use
`@loader_path/../lib/libgmp.10.dylib` directly, or the GMP install name with
the single run path `@loader_path/../lib`. The audit checks the exact
bundled-library hash, client ABI requirement and GMP's own dependencies. It
refuses ambient search directories, unknown load commands and additional
native images. [Run-Path Dependent Libraries](https://developer.apple.com/library/archive/documentation/DeveloperTools/Conceptual/DynamicLibraries/100-Articles/RunpathDependentLibraries.html)

The caller supplies a reviewed JSON policy with these fields.

| Field | Contents |
| --- | --- |
| `format` and `version` | `qleisli.macos-native-baseline` and integer `1` |
| `target` | The exact architecture-specific Rust target triple |
| `minimum_macos` | The declared baseline in dotted version form |
| `os_libraries` | The exact allowed OS install names, including `/usr/lib/dyld`, for this baseline |
| `gmp` | `path` and `sha256` for the installed dynamic library, or `null` for a payload with no bundled dylib |

```bash
python3 scripts/audit_macos_native.py --payload "$installed_payload" \
  --policy "$reviewed_host_policy" --policy-sha256 "$reviewed_policy_digest" \
  > "$static_native_receipt"
```

Generate the record from the installed bytes of the signed and stapled
package during candidate and public qualification. Use the reviewed policy
digest from outside the inspected payload. Record the final installer digest
separately, and bind that digest and this inventory to the appropriate
qualification record. Runtime-loaded images, the OS baseline inventory,
static linkage provenance and licenses, native smoke runs, signatures and
Gatekeeper evidence require their own checks. A `null` GMP policy records the
absence of a bundled dylib. Static GMP qualification requires exact build
inputs and linkage evidence for both executables, together with the final
wide-phase smoke. [#497](https://github.com/MGYamada/Qleisli/issues/497)
[#823](https://github.com/MGYamada/Qleisli/issues/823)
[#858](https://github.com/MGYamada/Qleisli/issues/858)
[#860](https://github.com/MGYamada/Qleisli/issues/860)

Retain the linker map and the contributing archives' digests for the static
linkage review. The stock Lean 4.35.0 toolchain's Apple Silicon checker build
retains LibUV object code even when `otool -L` shows only OS dylibs. Bind the
linker map to the exact linked executable and carry that identity into signing.
[Lean 4.35.0 native build configuration](https://github.com/leanprover/lean4/blob/v4.35.0/src/CMakeLists.txt)

## Verify link inputs before signing

Capture a complete macOS linker map for each executable at the actual link with
`-Wl,-map,PATH`. Retain the output bytes before signing and the contributing
object files, archives, dylibs and SDK stubs. Compile source files to retained
objects before linking when a compiler driver would otherwise remove its
temporary objects. For Rust, use a linker wrapper to retain temporary objects
before returning control to `rustc`. Use `-C strip=none` to package the exact
linker output. If stripping is part of the reviewed build, bind the stripper
invocation and the input and output digests. The map digest covers every
original byte, including literal string data printed in symbol labels.

Supply a reviewed JSON policy in
format `qleisli.macos-link-input-policy` with integer `version` `1`, the exact
`target`, the absolute `build_directory` used for the link, the absolute
`link_output` path, lowercase `image_sha256` and `map_sha256`, and `inputs`
mapping the resolved absolute input paths to their SHA-256 digests. Resolve
relative map paths against the recorded build directory. Authorize the policy
digest separately from the files being audited. Review third-party code inside
combined archives when reviewing their member inventories.

```bash
python3 scripts/audit_macos_link_inputs.py --image "$linked_executable" \
  --link-map "$link_map" --policy "$reviewed_link_policy" \
  --policy-sha256 "$reviewed_link_policy_digest" > "$link_input_receipt"
```

The receipt binds the image and map to the reviewed inputs and records each
archive member named in the map. It marks members with nonzero-size live
symbols and reports the sum of symbol extents attributed by the linker.
Approve the link evidence for both executables and bind each pre-sign image
identity to its signed, installed counterpart. The installed dependency graph
and runtime load inventory are separate checks.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
