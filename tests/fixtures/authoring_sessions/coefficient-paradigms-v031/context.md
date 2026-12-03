# Coefficient paradigm baseline context

Issue [#309](https://github.com/MGYamada/Qleisli/issues/309) requires an
explicit coefficient domain, Lean-checked exact membership, and an accepted
handle bound to the request and selected domain. The production exact scalar
work from [#339](https://github.com/MGYamada/Qleisli/issues/339) is the basis
for the implementation.

These three first programs use the same one-qubit source shape. In the
notation of the type model, `phase[1,3]` and `phase[2,4]` both denote the
same exact eighth root; `phase[1,4]` denotes a primitive sixteenth root.
The planned finite domain R₃ should admit the first two and refuse the
third. The planned R∞ domain should admit all three. This study exercises
the current project check, selected Raw closed entry and selected hierarchy
unitary entry. Those routes already have their own target restrictions.

The baseline results and project manifests are recorded in ["README.md"](README.md).
