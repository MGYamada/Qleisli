# Operation recursion controls

This informed compatibility study accompanies the
[depth study](../forwarded-recursion-v033/README.md). Each saved baseline
run used the recorded source and the matching native checker. Commands are
inert. The controls exercise a constructed operation, a separately specialized
provider, use after recursion and a quantum selection on a second input.

An early experiment omitted the full source context for the selection.
It rejected the previously accepted two-step program at line 3, column 1
with `unsupported: recursive operation requires its original source context`.
The resulting regression test keeps the original result `00`. The narrow
producer only applies to plain single-input calls.
