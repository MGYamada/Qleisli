# Register helper replay (#1290)

The [first draft](../syndrome-draft-v033/README.md) showed that each
correction must return the register in both branches. This version
injects X and Z on data qubit 5, checks six syndromes in separate helpers
and applies the corresponding conditional corrections. The output is
one if the seven decoded measurement results match the initial word.

Adding another module with no calls from the entry to that module made
the baseline report a work refusal in the bundled library. The ordinary
project checks must keep that module. This is a single computational
basis experiment. It gives no claim about arbitrary encoded inputs,
fault tolerance or the full program reported in the issue.
