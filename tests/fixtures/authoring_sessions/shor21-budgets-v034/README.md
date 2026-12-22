# Coherent table and QLT work budgets

Informed replay of #1286 and #1288 from the Shor 21 authoring trial. The
sources multiply a five-bit register by 2, 4 and 16 modulo 21. Each
multiplier is one `basis` table over a classical function in algebraic
normal form.

At the recorded baseline a selected entry evaluated all tables of a program
against one allowance of 10000 label steps and 100000 value cells.
[One map applied three times](one-map-thrice-run.json) ran.
[Two different maps](two-maps-run.json) and the
[four-phase-bit order finding](shor21-t4-raw-run.json) stopped at the step
allowance. [One five-bit map written with helpers](helpers5-run.json)
stopped at the cell allowance.

The project route [ran](shor21-t3-run.json) the three-phase-bit order
finding. [`qleisli test .`](shor21-t3-test.json) stopped the same entry at
the selected producer limit of 100000 units.

Base 2 has order 6 modulo 21. The exponents 0 to 7 leave the work register
in 1, 2, 4, 8, 16, 11, 1 and 2, so the reading y has probability
(2 + cos(3 pi y / 2)) / 16. The first returned bit is the low bit of y, and
the test lists the weights by basis ordinal.

The stored CLI observations used the recorded checkout and its matching
native checker. The sources, test file and commands are inert study data.
