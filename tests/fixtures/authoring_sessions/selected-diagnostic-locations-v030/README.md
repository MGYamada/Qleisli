# Selected-entry diagnostic locations

These four first projects reproduce the diagnostic reports in
[#726](https://github.com/MGYamada/Qleisli/issues/726). They were authored with
the repository's diagnostics and parser reference available. The first parser
and name-resolution examples retain a Unicode comment and CRLF line endings.

- [Parse refusal](attempt-01/parse/main.qli) and its
  [output](before-parse.json)
- [Unknown name](attempt-01/name/main.qli) and its
  [output](before-name.json)
- [Missing manifest](attempt-01/manifest/main.qli) and its
  [output](before-manifest.json)
- [Misplaced yield](attempt-01/yield/main.qli) and its
  [output](before-yield.json)

The [session manifest](session.json) records the original byte identities.
Before the repair, all four text refusals used a module and byte range.
The regression tests in [selected_source_cli.rs](../../../selected_source_cli.rs)
expect the path with line and column in text, preserve the JSON byte range,
and check the missing manifest path and static fold guidance.
