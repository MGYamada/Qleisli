import Qleisli.HierarchicalFourierWord
import Qleisli.HierarchicalCircuitTrace

/-! Complex coefficient action of placed Hadamards, diagonal phases and output routing.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace Qleisli.HierarchicalFourierWord
open QleisliKernel.Hierarchical
open HierarchicalFourier (hadamard reverseBits reverse_twice fourier)
open HierarchicalOperators (Operator)
open HierarchicalCircuitTrace (eventMatrix eventsMatrix)
open scoped Matrix BigOperators

theorem events_on_wave (n : Nat) (atoms : Nat → Operator) (events : List CircuitTrace.Event)
    (wave : Wave n) : (eventsMatrix atoms n events) *ᵥ wave =
      events.foldl (fun state gate => (eventMatrix atoms n gate) *ᵥ state) wave := by
  have fold (events : List CircuitTrace.Event)
      (initial : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      (events.foldl (fun before gate => eventMatrix atoms n gate * before) initial) *ᵥ wave =
        events.foldl (fun state gate => (eventMatrix atoms n gate) *ᵥ state) (initial *ᵥ wave) := by
    induction events generalizing initial with
    | nil => rfl
    | cons gate tail ih =>
      simp only [List.foldl_cons,ih,Matrix.mulVec_mulVec]
  rw [eventsMatrix,fold,Matrix.one_mulVec]

private theorem selectedBit (n : Nat) (axis : Fin n) (bits : Fin n → Bool) :
    HierarchicalWiring.select [axis.val] (List.ofFn bits) = [bits axis] := by
  simp [HierarchicalWiring.select]

private theorem input_update (n : Nat) (axis : Fin n) (output input : Fin n → Bool)
    (outside : ∀ i : Fin n, i.val ∉ [axis.val] → output i = input i) :
    input = Function.update output axis (input axis) := by
  funext i
  by_cases there : i = axis
  · subst i
    simp
  · have absent : i.val ∉ [axis.val] := by simpa using (fun h => there (Fin.ext h))
    rw [Function.update_of_ne there,(outside i absent)]

/-- Its exact phase-fixed coefficient makes each selected actual H act on the
original ordered coordinate. Other input coordinates are carried unchanged. -/
theorem selected_hadamard_action (n : Nat) (atoms : Nat → Operator) (index : Nat)
    (axis : Fin n) (wave : Wave n)
    (fixed : ∀ output input : Bool, (atoms index).coefficient [output] [input] = hadamard output input) :
    (eventMatrix atoms n ⟨index,[axis.val]⟩) *ᵥ wave = act wave (.hadamard axis.val) := by
  classical
  funext output
  let zero := Function.update output axis false
  let one := Function.update output axis true
  have other (input : Fin n → Bool) (chosen : input = zero ∨ input = one) :
      ∀ i : Fin n, i.val ∉ [axis.val] → output i = input i := by
    intro i outside
    have distinct : i ≠ axis := fun equal => outside (by simp [equal])
    rcases chosen with rfl | rfl
    · exact (Function.update_of_ne distinct _ _).symm
    · exact (Function.update_of_ne distinct _ _).symm
  have separate : zero ≠ one := by
    intro same
    have atAxis := congrFun same axis
    simp [zero,one] at atAxis
  have point (input : Fin n → Bool) :
      eventMatrix atoms n ⟨index,[axis.val]⟩ output input * wave input =
        (if input = zero then hadamard (output axis) false * wave zero else 0) +
        (if input = one then hadamard (output axis) true * wave one else 0) := by
    by_cases first : input = zero
    · subst input
      rw [eventMatrix,ite_eq_left (other zero (Or.inl rfl))]
      simp [selectedBit,fixed,zero,separate]
    · by_cases second : input = one
      · subst input
        rw [eventMatrix,ite_eq_left (other one (Or.inr rfl))]
        simp [selectedBit,fixed,one,first]
      · have absent : ¬ ∀ i : Fin n, i.val ∉ [axis.val] → output i = input i := by
          intro agree
          have chosen := input_update n axis output input agree
          cases found : input axis with
          | false => exact first (by simpa [zero,found] using chosen)
          | true => exact second (by simpa [one,found] using chosen)
        rw [eventMatrix,ite_eq_right absent]
        simp [first,second]
  change (∑ input, eventMatrix atoms n ⟨index,[axis.val]⟩ output input * wave input) = _
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',act,axis.isLt,zero,one]
  rfl

/-- The original selected phase operations act diagonally when their final
coordinate routing restores the input layout. -/
theorem events_diagonal (n : Nat) (atoms : Nat → Operator) (events : List CircuitTrace.Event)
    (value : CircuitTrace.Event → (Fin n → Bool) → ℂ)
    (diagonal : ∀ event ∈ events, eventMatrix atoms n event = Matrix.diagonal (value event)) :
    eventsMatrix atoms n events = Matrix.diagonal (fun bits => (events.map (value · bits)).prod) := by
  classical
  have fold (events : List CircuitTrace.Event)
      (diagonal : ∀ event ∈ events, eventMatrix atoms n event = Matrix.diagonal (value event))
      (initial : (Fin n → Bool) → ℂ) :
      events.foldl (fun before event => eventMatrix atoms n event * before) (Matrix.diagonal initial) =
        Matrix.diagonal (fun bits => (events.map (value · bits)).prod * initial bits) := by
    induction events generalizing initial with
    | nil => simp
    | cons event tail ih =>
      simp only [List.foldl_cons,List.map_cons,List.prod_cons]
      rw [diagonal event List.mem_cons_self,Matrix.diagonal_mul_diagonal,
        ih (fun next h => diagonal next (List.mem_cons_of_mem _ h))]
      congr 1
      funext bits
      ring
  unfold eventsMatrix
  rw [← Matrix.diagonal_one,fold events diagonal]
  simp

theorem trace_diagonal (atoms : Nat → Operator) (trace : CircuitTrace.Trace)
    (route : trace.route = List.range trace.width)
    (value : CircuitTrace.Event → (Fin trace.width → Bool) → ℂ)
    (diagonal : ∀ event ∈ trace.events.toList,
      eventMatrix atoms trace.width event = Matrix.diagonal (value event)) :
    HierarchicalCircuitTrace.meaning atoms trace =
      Matrix.diagonal (fun bits => (trace.events.toList.map (value · bits)).prod) := by
  classical
  rw [HierarchicalCircuitTrace.meaning,route,HierarchicalCircuitTrace.route_identity,
    Matrix.one_mul,events_diagonal _ _ _ _ diagonal]

/-- The value at an original basis coordinate before a checked reversal. -/
def coordinate {n : Nat} (bits : Fin n → Bool) (i : Nat) : Bool :=
  if bound : i < n then bits ⟨i,bound⟩ else false

theorem range_of_restored_axes (route axes : List Nat)
    (routed : route.Perm (List.range axes.length)) (distinct : axes.Nodup)
    (unchanged : route.map (QleisliKernel.Layout.indexAt axes) = axes) :
    route = List.range axes.length := by
  have width : route.length = axes.length := by simpa using routed.length_eq
  apply List.ext_getElem
  · simpa using width
  · intro i left right
    have atAxis := List.getElem_of_eq unchanged (i := i) (by simpa using left)
    have inside : route[i] < axes.length := List.mem_range.mp
      (routed.mem_iff.mp (List.getElem_mem left))
    rw [List.getElem_map] at atAxis
    change QleisliKernel.Layout.indexAt axes route[i] = axes[i]'(by simpa using right) at atAxis
    simp only [QleisliKernel.Layout.indexAt,List.getElem?_eq_getElem inside,Option.getD_some] at atAxis
    simpa only [List.getElem_range] using distinct.getElem_inj_iff.mp atAxis

private theorem selected_reversal (n : Nat) (bits : Fin n → Bool) :
    HierarchicalWiring.select (List.range n).reverse (List.ofFn bits) = List.ofFn (reverseBits bits) := by
  apply List.ext_getElem
  · simp [HierarchicalWiring.select]
  · intro i left right
    have inside : i < n := by simpa using right
    have position : n - 1 - i < n := by omega
    simp [HierarchicalWiring.select,List.getElem_reverse,reverseBits,position]
    exact congrArg bits (Fin.ext (by simp; omega))

/-- The actual output reversal is applied to the entire coefficient function. -/
theorem reversal_on_wave (n : Nat) (wave : Wave n) :
    (HierarchicalCircuitTrace.routeMatrix n (List.range n).reverse) *ᵥ wave =
      fun output => wave (reverseBits output) := by
  classical
  funext output
  change (∑ input, HierarchicalCircuitTrace.routeMatrix n (List.range n).reverse output input * wave input) = _
  have involutive (input : Fin n → Bool) : output = reverseBits input ↔ input = reverseBits output := by
    constructor
    · intro equal
      simpa [reverse_twice] using (congrArg reverseBits equal).symm
    · intro equal
      subst input
      simp [reverse_twice]
  simp only [HierarchicalCircuitTrace.routeMatrix,selected_reversal,List.ofFn_inj,involutive,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The traced operator realizes the checked word after final reversal.
An opaque operation can realize a whole consecutive group, such as a
positive control of an ordinary phase-only body. -/
theorem trace_fourier (atoms : Nat → Operator) (trace : CircuitTrace.Trace)
    (gates : Array FourierWord.Event) (remaining used : Nat)
    (checked : FourierWord.check trace.width gates remaining = .ok used)
    (reversed : trace.route = (List.range trace.width).reverse)
    (groups : List (List FourierWord.Event)) (ordered : groups.flatten = gates.toList)
    (agrees : List.Forall₂ (fun event group => ∀ wave : Wave trace.width,
      (eventMatrix atoms trace.width event) *ᵥ wave = group.foldl act wave) trace.events.toList groups)
    (wave : Wave trace.width) :
    (HierarchicalCircuitTrace.meaning atoms trace) *ᵥ wave =
      fun output => ∑ input, fourier trace.width output input * wave input := by
  have same (events : List CircuitTrace.Event) (groups : List (List FourierWord.Event))
      (agrees : List.Forall₂ (fun event group => ∀ wave : Wave trace.width,
        (eventMatrix atoms trace.width event) *ᵥ wave = group.foldl act wave) events groups)
      (wave : Wave trace.width) :
      events.foldl (fun state event => (eventMatrix atoms trace.width event) *ᵥ state) wave =
        groups.flatten.foldl act wave := by
    induction agrees generalizing wave with
    | nil => rfl
    | cons step tail ih =>
      simp only [List.foldl_cons,List.flatten_cons,List.foldl_append,step,ih]
  rw [HierarchicalCircuitTrace.meaning,← Matrix.mulVec_mulVec,events_on_wave,
    same _ _ agrees,ordered,reversed,reversal_on_wave]
  funext output
  exact check_fourier trace.width gates remaining used checked wave output

theorem trace_fourier_matrix (atoms : Nat → Operator) (trace : CircuitTrace.Trace)
    (gates : Array FourierWord.Event) (remaining used : Nat)
    (checked : FourierWord.check trace.width gates remaining = .ok used)
    (reversed : trace.route = (List.range trace.width).reverse)
    (groups : List (List FourierWord.Event)) (ordered : groups.flatten = gates.toList)
    (agrees : List.Forall₂ (fun event group => ∀ wave : Wave trace.width,
      (eventMatrix atoms trace.width event) *ᵥ wave = group.foldl act wave) trace.events.toList groups) :
    HierarchicalCircuitTrace.meaning atoms trace = fourier trace.width := by
  apply Matrix.ext_iff_mulVec.mpr
  intro wave
  exact trace_fourier atoms trace gates remaining used checked reversed groups ordered agrees wave

end Qleisli.HierarchicalFourierWord
