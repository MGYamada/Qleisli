# Named Coin permutation (#1296)

This informed repair study starts from the two reports in
[#1296](https://github.com/MGYamada/Qleisli/issues/1296). It records
the original programs and observations before changing the readers.
The baseline CLI used the native Lean checker. `$STUDY` replaces only
the temporary study directory in diagnostics.

- `named` checks and runs the reported two-label permutation.
  Its sibling `main` calls `unit` and `measure_z`. The baseline rejected
  the declaration of `flip`. The `inline` control returned one.
- `uninvoked` drops the call but keeps an entry that uses implicit names.
  The same declaration failed before any execution.
- `fixed` maps both labels to Heads. It must fail injectivity.
- `enc` asserts a unitary effect for a recoding into Bit and records
  the effect error. `embedded` calls that recoding as an isometry.

These are CLI observations for a targeted repair. They do not certify a
general nominal execution profile or a theorem about source preservation.
