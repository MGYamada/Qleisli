# Frontend reports from v0.3.3

These are informed reproductions from the GitHub reports and the current
Reference, collected before changes. Each folder is a separate project.
The two control calls adapt the fragments in #1285. The split example
changes the join to isolate the result pattern in #1299. The second #1246
program comes from the follow-up about register corrections.

The programs with invalid syntax, arity or shape should still fail with
guidance at the relevant source location. Both #1246 examples should run.
Two X gates on zero return zero. Two independent fair bits used to flip
different axes of a zero register give all four outcomes with weight 1/4.
These are bounded checks, with no claim about general source preservation.
