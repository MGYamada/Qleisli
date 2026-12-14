# Security policy

## Supported versions

Security fixes are made on `main` and published as a new version. Only the
latest released version is supported. Earlier versions are not patched, and a
published release is never replaced.

## Reporting a vulnerability

Report privately through GitHub. Open the repository's security page and choose
**Report a vulnerability**, or go directly to the
[private report form](https://github.com/MGYamada/Qleisli/security/advisories/new).
Do not open a public issue or pull request for an undisclosed vulnerability.

A useful report states:

- the Qleisli version, how it was installed (a release package, or a build
  from source), and the host platform;
- what the attacker controls, for example a source program, an IR artifact or
  its evidence, a project manifest, a release asset, or another account on the
  same machine;
- what the attacker gains;
- the steps or files that reproduce it.

Qleisli is maintained by one person. No response time is promised.

## Scope

There is no separate threat model, and this policy adopts no guarantee. A
report is in scope when Qleisli does something that its written contracts
forbid. The contracts are in the [trust boundary](TRUSTBOUNDARY.md), the
Reference chapters under `docs/src/reference/`, the
[constitutional CI](CONSTITUTIONALCI.md) and the
[CI and release checks](.github/ci/README.md). Some examples:

- the Lean kernel accepting an artifact or request that the Reference forbids;
- Rust proceeding after a native decision that is missing, failed or
  incompatible;
- a small input that costs CPU, memory or disk beyond a documented limit;
- a release asset that differs from what the release's checksums and records
  name.

A proof obligation that the documents already list as pending is not a
vulnerability by itself. Behaviour that contradicts a written contract is.

qlirgo has its own [security policy](https://github.com/MGYamada/qlirgo/security/policy).
A way to make the Qleisli checker accept what it should reject belongs here,
also when qlirgo is how it is reached.

A vulnerability in a dependency belongs with that dependency's maintainers.
Report it here as well when it affects Qleisli as built from its lockfiles or
with the pinned GMP.
