# Installing Qleisli 0.3.4

Choose the package for your computer on the [release page](https://github.com/MGYamada/Qleisli/releases/tag/v0.3.4). Each package contains the CLI, its matching native Lean checker, the standard library and license notices. The [source for this release](https://github.com/MGYamada/Qleisli/tree/fb62005f5dc2adac4e0027a49aeb7d62f7073aa5) is commit `fb62005f5dc2adac4e0027a49aeb7d62f7073aa5`.

## Verify the download

The published `SHA256SUMS` lets you check the downloaded bytes. A
checksum from the same page cannot authenticate the publisher. The
macOS packages also carry Developer ID Installer signatures. These
signatures cover neither the Ubuntu archive nor an installed-file
inventory. The downloads include no independently authenticated package
record, approved signing-key fingerprint or installed-file inventory.
If your installation requires that evidence, stop until you obtain it
from a source you already trust.

Compare the file size and SHA-256 below and check the digest against
[`SHA256SUMS`](https://github.com/MGYamada/Qleisli/releases/download/v0.3.4/SHA256SUMS).
Verifying the Git tag with an independently approved key authenticates
only the source revision. Stop if a required check fails.

| Native host | Package | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| Apple Silicon, macOS 15 or newer | `qleisli-0.3.4-aarch64-apple-darwin.pkg` | 39070553 | `28539379a835c60c995d4418425950dbaa07751f2d4dc9567150098be8aae0dd` |
| Intel Mac, macOS 15 or newer | `qleisli-0.3.4-x86_64-apple-darwin.pkg` | 42981800 | `426b90c90d09fa237f6f9322e5f937d1afeadfa00cc4828ec2c3857fb3be1338` |
| Ubuntu 24.04, x86-64, glibc 2.39 | `qleisli-0.3.4-x86_64-unknown-linux-gnu.tar.gz` | 43047692 | `bd7eef075f10b889e8d8f2ca6c09c280eedac1ce9ae3ba4e4816a226e9b18b18` |

## macOS

Run these commands in the download directory. On an Intel Mac, set `pkg` to the Intel filename from the table.

```sh
pkg=qleisli-0.3.4-aarch64-apple-darwin.pkg
wc -c < "$pkg"
shasum -a 256 "$pkg"
pkgutil --check-signature "$pkg"
spctl --assess --type install --verbose=4 "$pkg"
```

Check the approved Developer ID Installer identity and team, the trusted timestamp and Gatekeeper's acceptance from Notarized Developer ID. Keep Gatekeeper enabled. Stop at any warning. Open the verified installer in Finder and follow the prompts. After checking both Developer ID Application signatures against your policy, select the versioned directory for this shell.

```sh
export PATH="/Library/Qleisli/0.3.4/bin:$PATH"
```

## Ubuntu

Check the archive in the download directory.

```sh
archive=qleisli-0.3.4-x86_64-unknown-linux-gnu.tar.gz
wc -c < "$archive"
sha256sum "$archive"
```

After verifying the file, extract it as a regular user into a fresh directory under your home directory.

```sh
prefix=$(mktemp -d "$HOME/qleisli-0.3.4.XXXXXXXX") &&
  tar -xzf "$archive" -C "$prefix" &&
  export PATH="$prefix/qleisli-0.3.4-x86_64-unknown-linux-gnu/bin:$PATH"
```

When relocating the package, move the whole versioned directory, update your path and verify the files again.

## First use

Keep the CLI, checker and notices together. If a checker is missing or mismatched, reinstall from the same verified package. Never substitute the checker from another release. The installed tools run without Cargo, Python, Lean, Lake, a separate GMP installation or an initial download.

Try a Bell pair from an empty directory.

```sh
mkdir bell
cat > bell/Qlirgo.toml <<'TOML'
schema-version = 2

[qrate]
edition = "2026"
TOML
cat > bell/main.qli <<'QLI'
observe fn main() -> (Bit, Bit) {
    let (a, b) = cnot(h(init0()), init0());
    (measure_z(a), measure_z(b))
}
QLI
qleisli check bell
qleisli run bell
qleisli sample bell --shots=8 --seed=0
```

The simulator should report `00` and `11` with equal probabilities up to rounding. The sample counts can differ. Continue with [your first qubit](https://github.com/MGYamada/Qleisli/blob/fb62005f5dc2adac4e0027a49aeb7d62f7073aa5/docs/src/learn/first-qubit.md).

If you use QLT probability arrays, [review the multi-bit change](https://github.com/MGYamada/Qleisli/blob/fb62005f5dc2adac4e0027a49aeb7d62f7073aa5/docs/src/reference/type-model.md#bit-order-and-basis-indices). The first returned bit has weight one. For example, the printed key `10` now uses array index 1.

The last crates.io release of the Qleisli CLI was 0.3.1. The `qleisli-tooling` library is for Rust clients. Install qlirgo separately and use a qualified combination for your host and installation method.

## Source, notices and personal builds

Find license and notice files under `share/licenses`. Both executables link GMP 6.3.0 statically. Obtain the unmodified `gmp-6.3.0.tar.xz` and `qleisli-0.3.4-source-and-relink.tar.gz`. The latter includes the same GMP source, Qleisli, the 23 locked Rust dependency archives and the build instructions. Verify both downloads before extraction. In a fresh working directory, compare the copies and verify the kit with Python 3.11 or newer.

```sh
tar -xzf qleisli-0.3.4-source-and-relink.tar.gz &&
  cmp gmp-6.3.0.tar.xz qleisli-0.3.4-source-and-relink/gmp-6.3.0.tar.xz &&
  cd qleisli-0.3.4-source-and-relink &&
  python3 -I -B replay.py
```

Follow the included README to rebuild offline with a modified GMP. Rebuild the checker first, then link the CLI to the new checker identity. Keep your rebuilt pair separate from the official installation. This process requires no project signing key.
