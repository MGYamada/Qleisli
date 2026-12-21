# Project source work outside the entry's dependencies

The [follow-up on #1287](https://github.com/MGYamada/Qleisli/issues/1287#issuecomment-7892001777)
supplied this CNOT project. The regression in
[exclusive_access.rs](../../../exclusive_access.rs) generates the project
from the original shapes and counts. With the 23 small unused bodies,
`qleisli check . --format=json` on `81f591ca3` produced [before.json](before.json).
None of the 23 bodies appears among the three largest charges.
