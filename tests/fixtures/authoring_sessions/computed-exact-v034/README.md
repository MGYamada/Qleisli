# Project exact-work diagnostic for a computed predicate

[Issue #1358](https://github.com/MGYamada/Qleisli/issues/1358) supplied
[the source](main.qli) and edition. Running `qleisli run .` with the native
checker on `20bd7679e` gave [this refusal](before.txt), with the temporary
directory prefix removed. The root totals exclude the final refused charge.
The regression in [common_authoring_diagnostics](../../../common_authoring_diagnostics.rs)
checks both expansions of the same site and the refused request separately.
