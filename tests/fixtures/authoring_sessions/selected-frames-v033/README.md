# Selected checks with an incomplete native reply

Informed transport study for #1273. The first experiment used a fine phase
with explicit `R_infty`. Both automatic and explicit profile selection
chose a hierarchy. This second experiment uses Hadamard so the same source
is available to both profiles. Each invocation explicitly selects its
profile. The final check also selects the hierarchy coefficient domain.
All use the existing immutable
`tests/fixtures/verification_v030/native-edition-context/request-failure.py`
test double. With an ordinary verification packet it writes the protocol
header and a matching request digest but no decision.

The repaired routes must report `io` for that incomplete response. Complete
refusals keep their own codes. This study makes no acceptance claim. The
source build permits selecting the test double. Package policy is unchanged.
`$REPO` denotes the checkout root.
