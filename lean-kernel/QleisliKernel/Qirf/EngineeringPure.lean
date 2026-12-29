import QleisliKernel.Qirf.PureLeaf
import QleisliKernel.Engineering.Pure

/-! Engineering comparison of two original rectangular pure artifacts.
Both existing exact PureLeaf gates run before any inequality check. This
component is used by a separate engineering protocol, never an exact accepted
handle. It provides no exact equality between the two meanings, capability, cleanup,
realization or resource certificate. A zero budget retains that claim kind.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.EngineeringPure
open Semantics.Exact Semantics.Finite Finite

/-- Each independent matrix request binds its own original root, dependency
order and exact ordered ports. A matrix or receipt cannot replace the body. -/
structure LeafRequest where
  artifact : Artifact
  order : Array Nat
  input : Semantics.Raw.Port
  output : Semantics.Raw.Port
  required : Matrix

/-- Common complete type trees are checked on both original root interfaces;
equal physical widths alone do not satisfy this requirement. -/
structure Request where
  domain : Basis
  codomain : Basis
  actual : LeafRequest
  ideal : LeafRequest
  epsilon : Coefficient

/-- Internal component data, never a production accepted-program handle or a
serialized success receipt. Each exact root has its own independent request. -/
structure Checked where
  actual : PureLeaf.Checked
  ideal : PureLeaf.Checked
  comparison : Engineering.Pure.Checked

/-- Every reference in either original graph contributes to the same
request ceiling, including repeated references to identical bytes. -/
def Request.sourceCost (request : Request) : Nat :=
  sourceWork request.actual.artifact + sourceWork request.ideal.artifact

def check (request : Request) : WorkM Checked := do
  guard (request.sourceCost ≤ exactWorkLimit) (.sourceWorkLimit 0 request.sourceCost)
  guard (width request.domain ≤ Engineering.maxBits && width request.codomain ≤ Engineering.maxBits) .limit
  let actual ← PureLeaf.check request.actual.artifact request.actual.order
    request.domain request.codomain request.actual.input request.actual.output
    request.actual.required
  let ideal ← PureLeaf.check request.ideal.artifact request.ideal.order
    request.domain request.codomain request.ideal.input request.ideal.output
    request.ideal.required
  let comparison ← Engineering.Pure.checkMatrices actual.actual ideal.actual request.epsilon
  return ⟨actual,ideal,comparison⟩

/-- The three successful calls belong to this one execution and share its
remaining work. The existing PureLeaf postconditions separately expose original
root validation, body reconstruction, effects, ports, exact Gram and equations. -/
structure Postcondition (request : Request) (checked : Checked) (work left : Nat) : Prop where
  sourceBound : request.sourceCost ≤ exactWorkLimit
  execution : ∃ afterActual afterIdeal,
    (PureLeaf.check request.actual.artifact request.actual.order
      request.domain request.codomain request.actual.input request.actual.output
      request.actual.required).run work = (.ok checked.actual,afterActual) ∧
    (PureLeaf.check request.ideal.artifact request.ideal.order
      request.domain request.codomain request.ideal.input request.ideal.output
      request.ideal.required).run afterActual = (.ok checked.ideal,afterIdeal) ∧
    (Engineering.Pure.checkMatrices checked.actual.actual checked.ideal.actual
      request.epsilon).run afterIdeal = (.ok checked.comparison,left)

theorem check_postcondition (request : Request) (checked : Checked) (work left : Nat)
    (ok : (check request).run work = (.ok checked,left)) :
    Postcondition request checked work left := by
  obtain ⟨_,afterSource,hs,hStart⟩ := bind_success
    (guard (request.sourceCost ≤ exactWorkLimit) (.sourceWorkLimit 0 request.sourceCost)) _ _ _ _ ok
  obtain ⟨sourceBound,unchanged⟩ := guard_success _ _ _ _ hs
  subst afterSource
  obtain ⟨_,_,hg,h⟩ := bind_success _ _ _ _ _ hStart
  obtain ⟨_,rfl⟩ := guard_success _ _ _ _ hg
  obtain ⟨actual,a,ha,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨ideal,b,hi,h⟩ := bind_success _ _ _ _ _ h
  obtain ⟨comparison,c,hc,h⟩ := bind_success _ _ _ _ _ h
  have same := (pure_success _ _ _ _ h).1
  have remaining := (pure_success _ _ _ _ h).2
  subst checked
  subst left
  exact ⟨of_decide_eq_true sourceBound,⟨a,b,ha,hi,hc⟩⟩

end QleisliKernel.Qirf.EngineeringPure
