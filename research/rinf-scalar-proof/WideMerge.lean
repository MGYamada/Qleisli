import WideWire

/-! Add or subtract ordered wide supports using exact phase comparison.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0 -/

namespace QleisliKernel.RInfScalar.WideMerge

open WideWire

private inductive Operation where
  | add | sub

private def combine : Operation → Coefficient → Coefficient → Except Error (Option Coefficient)
  | .add => coefficientAddReference
  | .sub => coefficientSubReference

private def rightTerm : Operation → Term → Except Error Term
  | .add => Except.ok
  | .sub => termNegReference

private def rightTerms : Operation → List Term → Except Error (List Term)
  | .add => Except.ok
  | .sub => (·.mapM termNegReference)

private def mergeLoop (op : Operation) : Nat → List Term → List Term → List Term → Except Error (List Term)
  | 0, left, right, reversed => (rightTerms op right).map (fun tail => reversed.reverse ++ (left ++ tail))
  | _ + 1, [], right, reversed => (rightTerms op right).map (reversed.reverse ++ ·)
  | _ + 1, left, [], reversed => .ok (reversed.reverse ++ left)
  | fuel + 1, a :: restA, b :: restB, reversed =>
    match phaseOrder a.phase b.phase with
    | .lt => mergeLoop op fuel restA (b :: restB) (a :: reversed)
    | .gt => (rightTerm op b).bind fun value => mergeLoop op fuel (a :: restA) restB (value :: reversed)
    | .eq => (combine op a.coefficient b.coefficient).bind fun coefficient =>
        let inserted := coefficient.toList.map (Term.mk a.phase)
        mergeLoop op fuel restA restB (inserted.reverse ++ reversed)

private def specification : Operation → Nat → List Term → List Term → Except Error (List Term)
  | .add => mergeReference
  | .sub => subtractReference

private theorem specification_succ (op : Operation) (fuel : Nat) (left right : List Term) :
    specification op (fuel + 1) left right = match left, right with
      | [], right => rightTerms op right
      | left, [] => .ok left
      | a :: restA, b :: restB =>
        match phaseOrder a.phase b.phase with
        | .lt => (specification op fuel restA (b :: restB)).map (a :: ·)
        | .gt => (rightTerm op b).bind fun value => (specification op fuel (a :: restA) restB).map (value :: ·)
        | .eq => (combine op a.coefficient b.coefficient).bind fun coefficient =>
            (specification op fuel restA restB).map (coefficient.toList.map (Term.mk a.phase) ++ ·) := by
  cases op <;> cases left <;> cases right <;>
    simp only [specification, mergeReference_succ, subtractReference_succ, phase_order_exact,
      rightTerms, rightTerm, combine, Except.bind, bind]
  all_goals split <;> rename_i order <;> rw [order] <;> rfl

private theorem append_map (value : Except Error (List Term)) (inserted reversed : List Term) :
    value.map ((inserted.reverse ++ reversed).reverse ++ ·) =
      (value.map (inserted ++ ·)).map (reversed.reverse ++ ·) := by
  cases value <;> simp [Except.map, List.reverse_append, List.append_assoc]

private theorem mergeLoop_eq (op : Operation) (fuel : Nat) (left right reversed : List Term) :
    mergeLoop op fuel left right reversed = (specification op fuel left right).map (reversed.reverse ++ ·) := by
  induction fuel generalizing left right reversed with
  | zero =>
    cases op
    · simp [mergeLoop, specification, mergeReference_zero, rightTerms, Except.map]
    · cases negative : right.mapM termNegReference <;>
        simp [mergeLoop, specification, subtractReference_zero, rightTerms, negative, Except.map]
  | succ fuel ih =>
    rw [specification_succ]
    cases left with
    | nil => rfl
    | cons a restA =>
      cases right with
      | nil => rfl
      | cons b restB =>
        simp only [mergeLoop]
        cases order : phaseOrder a.phase b.phase with
        | lt => exact (ih restA (b :: restB) (a :: reversed)).trans (append_map _ [a] reversed)
        | gt =>
          cases rightTerm op b with
          | error error => rfl
          | ok value =>
            simp only [Except.bind]
            exact (ih (a :: restA) restB (value :: reversed)).trans (append_map _ [value] reversed)
        | eq =>
          cases combine op a.coefficient b.coefficient with
          | error error => rfl
          | ok coefficient =>
            simp only [Except.bind]
            rw [ih]
            exact append_map _ _ _

private def checked (op : Operation) (left right : WideScalar) : Except Error WideScalar :=
  (mergeLoop op (left.terms.length + right.terms.length) left.terms right.terms []).bind checkedTerms

/-- Merge the two supports and apply the term limit after cancellation. -/
def checkedAdd := checked .add

/-- Subtract at equal keys before narrowing, and negate unmatched right coefficients individually. -/
def checkedSub := checked .sub

private theorem checked_eq (op : Operation) (left right : WideScalar) :
    checked op left right =
      (specification op (left.terms.length + right.terms.length) left.terms right.terms).bind checkedTerms := by
  unfold checked
  rw [mergeLoop_eq]
  cases specification op (left.terms.length + right.terms.length) left.terms right.terms <;> rfl

theorem checkedAdd_eq_reference (left right : WideScalar) :
    checkedAdd left right =
      (mergeReference (left.terms.length + right.terms.length) left.terms right.terms).bind checkedTerms :=
  checked_eq .add left right

theorem checkedSub_eq_reference (left right : WideScalar) :
    checkedSub left right =
      (subtractReference (left.terms.length + right.terms.length) left.terms right.terms).bind checkedTerms :=
  checked_eq .sub left right

private theorem checked_terms (op : Operation) (left right result : WideScalar)
    (accepted : checked op left right = .ok result) :
    specification op (left.terms.length + right.terms.length) left.terms right.terms = .ok result.terms := by
  rw [checked_eq] at accepted
  cases outcome : specification op (left.terms.length + right.terms.length) left.terms right.terms with
  | error error => simp [outcome, Except.bind] at accepted
  | ok terms =>
    simp only [outcome, Except.bind] at accepted
    rw [checkedTerms_terms _ _ accepted]

theorem checkedAdd_terms (left right result : WideScalar) (accepted : checkedAdd left right = .ok result) :
    mergeReference (left.terms.length + right.terms.length) left.terms right.terms = .ok result.terms :=
  checked_terms .add left right result accepted

theorem checkedSub_terms (left right result : WideScalar) (accepted : checkedSub left right = .ok result) :
    subtractReference (left.terms.length + right.terms.length) left.terms right.terms = .ok result.terms :=
  checked_terms .sub left right result accepted

#print axioms checkedAdd_terms
#print axioms checkedSub_terms

end QleisliKernel.RInfScalar.WideMerge
