# Rule-of-law governance

The ratified edition 2026 Constitution is Qleisli's supreme law. Ordinary
project decisions, specifications, pull requests, implementations, and releases
must conform to it. The human Constitution Guardian Office has exclusive
authority to interpret it for a defined case or scope. The protected guarantee
ledger binds later work to its recorded guarantees, scopes, and premises. Lean
or the designated independent checker checks proofs of the resulting formal
propositions under their recorded assumptions. See the
[authority hierarchy](authority.md).

## Community deliberation and the legislation ledger

GitHub Discussions serves as the community parliament. Bring public reports,
questions, proposals, objections, and alternatives there. Discussions, polls,
reactions, and advisory consensus inform maintainers' decisions. See
[GitHub Discussions](https://github.com/MGYamada/Qleisli/discussions).

GitHub Issues serves as the subordinate legislation ledger. Use it to record
ordinary policy proposals, design rules, decisions, amendments, supersession,
and the reasoning behind them. Opening an issue starts a record. An ordinary
rule takes effect through the applicable maintainer decision, with the outcome
recorded in its issue. The constitutional process governs interpretations and
guarantee admissions. See [GitHub Issues](https://github.com/MGYamada/Qleisli/issues).

## Trace an ordinary rule to its decision and evidence

1. In the issue, record the proposed rule, its scope, the relevant discussion
   when there was one, and the reasons for the decision. Identify the
   responsible maintainer and record the status and outcome of review.
2. Cite the issue and its recorded decision in the authoritative specification
   or policy, implementing pull request, and applicable release notes. Link
   the documentation and pull request from the issue.
3. Link the actual verification results from the issue or pull request. Use
   them to show which checks establish conformance to the adopted rule.

Implementations carry out the adopted decision. Pull requests document the
changes, and CI checks the applicable requirements.

When an adopted rule is amended or superseded, link the successor decision
from the earlier issue and cite the earlier decision in the successor. Record
the status and reasons in the ledger so contributors can find both the
applicable rule and its history.

## History

This policy supersedes the v0.2.3 wording about Issues and Discussions.
The [v0.2.3 changelog](https://github.com/MGYamada/Qleisli/blob/fe8f326af9f4ede8189c5cc60e91a5dbdc388f5e/CHANGELOG.md#L3566-L3567)
records the earlier wording. The [legislation ledger issue](https://github.com/MGYamada/Qleisli/issues/492)
and [the issue defining the roles of Issues and Discussions](https://github.com/MGYamada/Qleisli/issues/493)
record the later policy.
