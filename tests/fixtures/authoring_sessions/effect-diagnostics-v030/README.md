# Body effect assertions and checked public effects

The isometry project preserves the reproducer from the issue. The other
projects are the Unitary body check and three controls based on the reported
module comparison. The provider body in those three controls applies the same
Z gate. [Issue #721](https://github.com/MGYamada/Qleisli/issues/721)

The initial CLI checks report an effect error for the observed Isometry body,
the observed Unitary body and the imported Observe provider. The same-module
provider and imported Unitary provider pass. The session manifest binds each
project to its input files and command observations. [Session manifest](session.json)

The current CLI retains the Isometry assertion error, the Unitary explanation
and the cross-module public effect error with the provider declaration. The
native-enabled integration test compares call and provider locations in text
and JSON. [Body effect tests](../../../body_effects.rs)
