# Selected Raw GHZ control study

The original GHZ source in [Issue #725](https://github.com/MGYamada/Qleisli/issues/725) exercises a zero-iteration fold and a two-port control call in a wider register. The first selected-entry execution refuses the one-bit case for missing concrete call coverage and the seven-bit case for the finite whole-space width limit.

The CLI regression compares both GHZ outcomes against the all-zero and all-one bit strings and checks each probability against one half. Separate negative controls exercise an active non-sector-preserving call and a genuinely seven-bit control interval on both routes.

See the [original source and captured requests](session.json).
