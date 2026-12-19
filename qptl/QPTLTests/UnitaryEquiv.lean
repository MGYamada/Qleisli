/-
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
-/
import QPTL.UnitaryEquiv

namespace QPTLTests
open QPTL.OrderedCircuit

example : denote (.seq .h .h) = denote (.identity .bit) := by unitary_equiv
example : denote (.seq (.seq .h .x) .h) = denote .z := by unitary_equiv
example : denote (.seq .h (.seq .z .h)) = denote .x := by unitary_equiv
example : denote (.seq (.tensor .x .z) (.tensor .x .z)) =
    denote (.identity (.pair .bit .bit)) := by unitary_equiv
example : denote (.tensor (.seq .h .h) .z) =
    denote (.tensor (.identity .bit) .z) := by unitary_equiv

example : denote (.tensor (.seq .x .z) (.seq .x .z)) =
    denote (.tensor (.seq .z .x) (.seq .z .x)) := by unitary_equiv

example : True := by
  fail_if_success
    have : denote (.seq (.seq .x .z) (.seq .x .z)) = denote (.identity .bit) := by unitary_equiv
  fail_if_success
    have : denote (.tensor .x .z) = denote (.tensor .z .x) := by unitary_equiv
  fail_if_success
    have : (3 : ℂ) = 3 := by unitary_equiv
  fail_if_success
    have : denote (.seq .h .h) = denote (.identity .bit) := by unitary_equiv (0)
  fail_if_success
    have : denote (.seq .h .h) = denote (.identity .bit) := by unitary_equiv (4097)
  trivial

section Family
variable (U : Nat → Matrix Basis.bit.Label Basis.bit.Label ℂ)
    (base : U 0 = 1)
    (step : ∀ n, U (n + 1) = denote (.seq .h .h) * U n)

include base step in
example : ∀ n, U n = 1 := by unitary_equiv_family base step

include base step in
example : ∀ n, U n = 1 := hadamard_family U base step

include base step in
example (_bad : ∀ n, U (n + 1) = denote (.seq .h .x) * U n)
    (_wrong : U 0 = denote .x) : True := by
  fail_if_success
    have : ∀ n, U n = 1 := by unitary_equiv_family base _bad
  fail_if_success
    have : ∀ n, U n = 1 := by unitary_equiv_family _wrong step
  fail_if_success
    have : ∀ n, U n = denote .z := by unitary_equiv_family base step
  trivial

end Family
end QPTLTests
