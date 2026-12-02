# Recursive register project checking

The [first project](attempt-01/main.qli) retains the two source files from
[Issue #748](https://github.com/MGYamada/Qleisli/issues/748). The edition-2026
manifest selects the ordinary project route. The [baseline run](before-11.json)
uses the unmodified baseline compiler and an explicitly selected native checker.
It reports exhaustion of the 1,000,000-unit source work allowance while checking
`regs::measure_bits`.

The regression varies only the register width. It checks representative widths
through 12 and bounds the growth of actual native decisions. Local checks covered
every width from 0 through 12, with 75 native requests at width 0 and four more
per bit. The 12-bit run produces twelve zero bits with probability one.
The recorded [session](session.json) binds the original input files and baseline
observation.
