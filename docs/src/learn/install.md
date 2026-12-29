# Installing Qleisli

To check or run a `.qli` program, install two executables from the same
version. The `qleisli` CLI reads projects, includes the
standard library, and runs the reference simulator. The native
`qleisli-kernel` verifies each program before execution.

See the [latest stable release](https://github.com/MGYamada/Qleisli/releases/latest)
and select its version below. For v0.3.3 and later, use the
[matched package for your host](#releases-after-v031).

## Install v0.3.0

1. With Cargo and Rust 1.85 or later, install the exact CLI version.
   Cargo installs the CLI into its binary directory, normally
   `$HOME/.cargo/bin`. Add that directory to your `PATH` if needed.

   ```sh
   cargo install qleisli --version '=0.3.0' --locked
   ```

2. Download the v0.3.0 checker archive and its checksum for your platform
   into the same directory.

   | Platform | Checker archive | Checksum |
   | --- | --- | --- |
   | Linux x86_64 | [tar.gz](https://github.com/MGYamada/Qleisli/releases/download/v0.3.0/qleisli-kernel-0.3.0-x86_64-unknown-linux-gnu.tar.gz) | [SHA-256](https://github.com/MGYamada/Qleisli/releases/download/v0.3.0/qleisli-kernel-0.3.0-x86_64-unknown-linux-gnu.tar.gz.sha256) |
   | macOS Apple Silicon | [tar.gz](https://github.com/MGYamada/Qleisli/releases/download/v0.3.0/qleisli-kernel-0.3.0-aarch64-apple-darwin.tar.gz) | [SHA-256](https://github.com/MGYamada/Qleisli/releases/download/v0.3.0/qleisli-kernel-0.3.0-aarch64-apple-darwin.tar.gz.sha256) |

   The archive supplies the separate checker executable. It runs without a
   Lean development environment. For Intel Mac, follow [Build from source](#build-from-source).
   The v0.3.0 release validation built and tested the checker from source on
   that host.

3. Open a shell in the download directory. Set `qleisli_bundle` to the
   archive's name without `.tar.gz`. The example is for Apple Silicon.
   On Linux x86_64, use `qleisli-kernel-0.3.0-x86_64-unknown-linux-gnu`
   and replace `shasum -a 256 -c` with `sha256sum -c`.

   ```sh
   qleisli_bundle=qleisli-kernel-0.3.0-aarch64-apple-darwin
   qleisli_install_dir="$HOME/.local/share/qleisli"
   shasum -a 256 -c "$qleisli_bundle.tar.gz.sha256" &&
     mkdir -p "$qleisli_install_dir" &&
     tar -xzf "$qleisli_bundle.tar.gz" -C "$qleisli_install_dir" &&
     export QLEISLI_KERNEL="$qleisli_install_dir/$qleisli_bundle/bin/qleisli-kernel"
   ```

   Keep the entire extracted bundle, including its license files.
   `QLEISLI_KERNEL` selects the checker for this shell. For a single command,
   use `qleisli check PROJECT --lean-kernel=/absolute/path/to/qleisli-kernel`.
   If macOS blocks the downloaded executable, keep Gatekeeper enabled and
   use the v0.3.0 source-build instructions below.

4. In the same shell, follow [Measuring your first qubit](first-qubit.md#prepare-and-measure)
   to create a schema-2 `Qlirgo.toml` with edition `"2026"`, check the
   project, and run it. The first program prints bit `0` with probability
   one. Stable v0.3.0 also accepts existing schema-2 `Qargo.toml` projects.
   If both manifest names are present in a directory, their bytes must match.

## Build from source

For a stable source build, start with the release checkout.

```sh
git clone --branch v0.3.0 --single-branch https://github.com/MGYamada/Qleisli.git qleisli-0.3.0
cd qleisli-0.3.0
```

For development, use the exact candidate checkout you want to test. Install
Python 3.11 or later for the GMP build script, Cargo, Rust 1.85 or later
and the Lean toolchain pinned in `lean-kernel/lean-toolchain`.
Check the interpreter with `python3 --version`. Rustup can install Rust and Elan selects
Lean from that file when you run Lake in `lean-kernel/`. On macOS, install the
Xcode Command Line Tools for the native build. Run these commands from the
checkout root.

From v0.3.2, prepare the pinned GMP 6.3.0 build before compiling Qleisli.
The native configurations are macOS on Apple Silicon or Intel and Ubuntu
24.04 on x86_64.

```sh
gmp_work="$(mktemp -d)"
gmp_work="$(cd "$gmp_work" && pwd -P)"
python3 scripts/build_pinned_gmp.py prepare --work "$gmp_work"
export QLEISLI_GMP_PREFIX="$gmp_work/gmp-install"
export QLEISLI_GMP_RECEIPT="$gmp_work/evidence/gmp-build.json"
if [ "$(uname -s)" = Darwin ]; then
  export MACOSX_DEPLOYMENT_TARGET=15.0
fi
```

```sh
cargo build --locked --bin qleisli &&
  (cd lean-kernel && lake build && lake env lean -DwarningAsError=true Audit.lean) &&
  export PATH="$PWD/target/debug:$PATH" &&
  export QLEISLI_KERNEL="$PWD/lean-kernel/.lake/build/bin/qleisli-kernel"
```

Run [the first project](first-qubit.md#prepare-and-measure) in the same shell.

## Install v0.3.1

v0.3.1 is the last release of the `qleisli` CLI on crates.io. On Linux
x86_64 with glibc, install that release with Cargo.

```sh
cargo install qleisli --version '=0.3.1' --locked
```

Download the GNU/Linux checker and its SHA-256 file from
[Qleisli v0.3.1](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.1).
Verify the checksum before extracting it, then set `QLEISLI_KERNEL` to
the absolute path of the extracted `bin/qleisli-kernel`.

On Apple Silicon and Intel Mac, keep Gatekeeper enabled and use this checkout
with the [source build instructions](#build-from-source).

```sh
git clone --branch v0.3.1 --single-branch https://github.com/MGYamada/Qleisli.git qleisli-0.3.1
cd qleisli-0.3.1
```

## v0.3.1 companion routes

The v0.3.1 release checks use the exact Qleisli package and the pinned qlirgo
source and lockfile. The companion supplies four commands: `qlirgo`,
`qlilint`, `qlifmt` and `qlidoc`. The native `qleisli-kernel` is part of
Qleisli. It is selected separately from the companion commands.

| Host | Qleisli CLI and checker | Companion target in pre-publication checks |
| --- | --- | --- |
| Linux x86_64 with glibc | Install the v0.3.1 CLI and GNU/Linux checker. | `x86_64-unknown-linux-musl` |
| macOS Apple Silicon | Build both tools from the v0.3.1 tag with Gatekeeper enabled. | `aarch64-apple-darwin` |
| macOS Intel | Build both tools from the v0.3.1 tag with Gatekeeper enabled. | `x86_64-apple-darwin` |

The Linux companion target uses musl. The separately selected GNU checker
requires a glibc host. The v0.3.1 release has no macOS installer package.

In a directory outside both source checkouts, save the
[first-qubit program](first-qubit.md#prepare-and-measure) as `src/main.qli`.
Create empty `tests` and `docs` directories and save this `Qlirgo.toml`
at the project root.

```toml
schema-version = 2

[qrate]
name = "first-qubit"
version = "0.1.0"
edition = "2026"

[source]
root = "src"

[tests]
root = "tests"

[docs]
root = "docs"
```

With the matching CLI and checker selected, run these commands from
the project root.

```sh
qleisli check src
qlirgo check --manifest-path Qlirgo.toml
```

The release checks record the compiler, bundled std and checker identities.
They also confirm that both tools refuse a nonempty project when the checker
is unavailable. A version banner or successful formatting does not exercise
the checker.

## Releases after v0.3.1

Official Qleisli releases after v0.3.1 are distributed as prebuilt packages
on GitHub Releases. Each package holds the CLI together with its matching
checker. Cargo does not install these packages, and `cargo install qleisli`
cannot select a release after v0.3.1.

### Verifying v0.3.5

The published `SHA256SUMS` lets you check the downloaded bytes. A
checksum from the same page cannot authenticate the publisher. The
macOS packages also carry Developer ID Installer signatures. These
signatures cover neither the Ubuntu archive nor an installed-file
inventory. The downloads include no independently authenticated package
record or installed-file inventory. If your installation requires that
evidence, obtain it from a source you already trust before proceeding.

The [release notes](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.5)
give the Git tag key fingerprint and link to the
[signer record](https://github.com/MGYamada/Qleisli/blob/4312c24f295ab824b2bade6ecd78b0407a4e13ac/release/v0.3.5-signer.txt).
Verify it against a trusted source. Git tag verification covers the source
revision. The macOS installer uses Apple Developer ID. The attached
`INSTALL.md` refers to an approved installer identity and team without
naming either. Run its `pkgutil --check-signature` and `spctl --assess`
commands. Require a trusted installer signature, a trusted timestamp and
Gatekeeper acceptance from Notarized Developer ID. If your policy requires
a specific team, obtain that approval independently before installation.
Stop if a required check fails.

### Verifying v0.3.4

[Qleisli v0.3.4](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.4)
ships one package for each supported host. Choose the Intel or Apple Silicon
installer for macOS 15 or later, or the x86-64 archive for Ubuntu 24.04
with glibc 2.39. Each includes the CLI, native checker and standard library.

Use the [corrected v0.3.4 installation guide](https://github.com/MGYamada/Qleisli/blob/main/release/v0.3.4/INSTALL.md)
for package sizes, checksums and host instructions. The
[original attachment](https://github.com/MGYamada/Qleisli/releases/download/v0.3.4/INSTALL.md)
on the immutable release asks for an independent record and an installed-file
inventory that the release does not provide.

The published `SHA256SUMS` lets you check the downloaded bytes. A
checksum from the same page cannot authenticate the publisher. The
macOS packages also carry Developer ID Installer signatures. These
signatures cover neither the Ubuntu archive nor an installed-file
inventory. The downloads include no independently authenticated package
record, approved signing-key fingerprint or installed-file inventory.
If your installation requires that evidence, stop until you obtain it
from a source you already trust.

Compare the download digest with
[`SHA256SUMS`](https://github.com/MGYamada/Qleisli/releases/download/v0.3.4/SHA256SUMS).
On macOS check the package signer, team and Gatekeeper assessment against
your independently approved policy. Stop on a failed check. The
[signed tag](https://github.com/MGYamada/Qleisli/blob/v0.3.4/CONTRIBUTING.md#tags-and-releases)
object `e924210f75e83e827b84a623ed1e61131c95f93f` identifies
[commit `fb62005f`](https://github.com/MGYamada/Qleisli/commit/fb62005f5dc2adac4e0027a49aeb7d62f7073aa5).
Verifying the signature against an independently approved key authenticates
the source revision only. It does not cover the uploaded packages.

After verification and installation, run the [Bell example](https://github.com/MGYamada/Qleisli/blob/main/release/v0.3.4/INSTALL.md#first-use)
through `qleisli check` and `qleisli run`. Expect equal probabilities for
`00` and `11` up to rounding.

**Upgrading QLT tests from v0.3.3 or earlier?** The first returned bit
has weight one in [probability arrays](../reference/type-model.md#bit-order-and-basis-indices).
The printed key `10` uses index 1. Before comparing saved results, follow
“Upgrade QLT probability tables” in the
[release notes](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.4).

### Verifying the v0.3.3 packages

[Qleisli v0.3.3](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.3)
was published on December 16, 2026. The draft notice in the attached
[`INSTALL.md`](https://github.com/MGYamada/Qleisli/releases/download/v0.3.3/INSTALL.md)
refers to the review stage. The verification requirements apply to the
published packages.

- The attached [`SHA256SUMS`](https://github.com/MGYamada/Qleisli/releases/download/v0.3.3/SHA256SUMS)
  lets you check that a download matches the listed bytes. A checksum from
  the same release cannot by itself authenticate the publisher or tell you
  which installed files to trust.
- On macOS 15, the Apple Silicon and Intel installers also carry a package
  signature. Follow the checks in `INSTALL.md` for the expected Developer ID
  Installer identity, team and notarization. This signature covers the
  installer. It provides no verification of the Ubuntu 24.04 x86-64 GNU
  archive or a separate inventory of installed files.
- The v0.3.3 attachments omit `AUTHENTICATION.json` and `verify-qleisli.py`.
  The v0.3.2 files apply only to that release.

**Before extracting or installing**, obtain the authenticated selection
for your host, verification key and expected file inventory through an
independently trusted channel. Check the package size and digest against
that record and the digest against `SHA256SUMS`. **Stop if the required
trust material is missing or any check fails.**

After verification, follow the host instructions in `INSTALL.md`. Check
the installed files against the authenticated inventory. Keep the CLI,
checker and notices together. Use the Bell example to test the installation.

### Other versions and tools

To reproduce v0.3.2, follow the
[v0.3.2 installation guide](https://github.com/MGYamada/Qleisli/releases/download/v0.3.2/INSTALL.md).

The [`qleisli-tooling` Rust library](https://crates.io/crates/qleisli-tooling)
continues to be published on crates.io.

qlirgo and qleisliup are separate products with their own routes. They
publish their releases on crates.io. Match qlirgo to the installed Qleisli
version. Follow the [v0.3.4 instructions](https://github.com/MGYamada/qlirgo/releases/tag/v0.3.4)
or the [v0.3.3 instructions](https://github.com/MGYamada/qlirgo/releases/tag/v0.3.3).
A tracked Cargo installation needs authenticated records for the exact
pair before checking a qrate. For the standalone developer bundle, select
the matching checker as described in those instructions.

To test an unreleased Qleisli checkout, build it from source as described in
[Build from source](#build-from-source).

## Reproduce v0.3.0-beta

Use this route for examples pinned to the
[v0.3.0-beta prerelease](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.0-beta).

```sh
cargo install qleisli --version '=0.3.0-beta' --locked
```

Extract and select the matching v0.3.0-beta checker from that release
using its accompanying SHA-256 file. If you build from source, check out
`v0.3.0-beta` and build both tools from that tag. Follow the
[v0.3.0-beta quickstart](https://github.com/MGYamada/Qleisli/blob/v0.3.0-beta/README.md#example),
which uses `Qargo.toml` with schema 2 and edition `"2026"`.
