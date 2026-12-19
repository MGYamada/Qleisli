# Repeated register calls (#1290)

This informed replay follows the generator from
[#1290](https://github.com/MGYamada/Qleisli/issues/1290). In the first
observation, 75 in-place CNOT calls in a helper ran out of finite work.
The same calls on separately owned bits succeeded. The two-module
project calls only `m0::run`. It failed with 60 CNOTs in each helper
and ran with none in the second helper.

Every successful run measures the first bit of a register that started
with a Hadamard on that bit. Both outcomes have probability one half.
These fixtures compare particular calls under the aggregate limits.
They do not define a maximum circuit size.
