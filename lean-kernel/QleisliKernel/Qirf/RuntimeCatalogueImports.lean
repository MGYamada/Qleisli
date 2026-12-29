import QleisliKernel.SourceTypes.GenericCatalogue
import QleisliKernel.SourceTypes.SourceRows

/-! Keep source rows required by imports, qualified references and prelude lookups in the checked
catalogue. Only a row already justified by the body or an earlier lookup may
anchor a path. Copyright 2026 Qleisli Project Contributors.
SPDX-License-Identifier: Apache-2.0 -/
namespace QleisliKernel.Qirf.RuntimeCatalogueImports
open Finite SourceTypes

abbrev Row := SourceRows.Row
abbrev Edge := Row × Row

private def importEdges {sources} (catalogue : GenericCatalogue.Checked sources) : List Edge :=
  catalogue.auxiliary.flatMap fun item =>
    match item with
    | .imported _ _ resolved _ =>
      match resolved.visited with
      | [] => []
      | first :: rest => rest.map fun target =>
        ((first.moduleName,first.source),(target.moduleName,target.source))
    | _ => []

/-- A sibling declaration in a retained module is also audited. Its
unqualified calls may have required a prelude lookup, including a negative
lookup before primitive resolution. Use the actual checked row. -/
private def preludeEdges {sources} (catalogue : GenericCatalogue.Checked sources) : List Edge :=
  catalogue.records.filterMap fun body =>
    (body.outcome.rows.find? (fun row => row.1 == "std::prelude")).map fun row =>
      ((body.owner,body.definition.original.envelope.source),row)

def directEdges {sources} (catalogue : GenericCatalogue.Checked sources) : List Edge :=
  importEdges catalogue ++ preludeEdges catalogue

theorem added_edge_checked {sources} (catalogue : GenericCatalogue.Checked sources) (edge : Edge)
    (used : edge ∈ directEdges catalogue) (fresh : edge ∉ importEdges catalogue) :
    ∃ body ∈ catalogue.records, edge.1 = (body.owner,body.definition.original.envelope.source) ∧
      edge.2.1 = "std::prelude" ∧ edge.2 ∈ body.outcome.rows := by
  have member : edge ∈ preludeEdges catalogue := (List.mem_append.mp used).resolve_left fresh
  obtain ⟨body,checked,selected⟩ := List.mem_filterMap.mp member
  obtain ⟨row,found,same⟩ := Option.map_eq_some_iff.mp selected
  subst edge
  have hit := List.find?_some found
  exact ⟨body,checked,rfl,beq_iff_eq.mp hit,List.mem_of_find?_eq_some found⟩

/-- A qualified body lookup can consult another source without an import.
The separator only gates the scan. The target must be an actual row from
the original checked body, including any intermediate reexport. -/
private def pathEdges {sources} (catalogue : GenericCatalogue.Checked sources) : List Edge :=
  catalogue.records.flatMap fun body =>
    if body.definition.original.envelope.occurrence.body.any (·.text == "::") then
      body.outcome.rows.filterMap fun row =>
        if row.1 == body.owner || row.1 == "std::prelude" then none
        else some ((body.owner,body.definition.original.envelope.source),row)
    else []

def edges {sources} (catalogue : GenericCatalogue.Checked sources) : List Edge :=
  directEdges catalogue ++ pathEdges catalogue

theorem path_edge_checked {sources} (catalogue : GenericCatalogue.Checked sources) (edge : Edge)
    (used : edge ∈ edges catalogue) (fresh : edge ∉ directEdges catalogue) :
    ∃ body ∈ catalogue.records, edge.1 = (body.owner,body.definition.original.envelope.source) ∧
      body.definition.original.envelope.occurrence.body.any (·.text == "::") = true ∧
      edge.2 ∈ body.outcome.rows := by
  have member : edge ∈ pathEdges catalogue := (List.mem_append.mp used).resolve_left fresh
  obtain ⟨body,checked,selected⟩ := List.mem_flatMap.mp member
  split at selected
  · rename_i hasPath
    obtain ⟨row,present,chosen⟩ := List.mem_filterMap.mp selected
    split at chosen
    · contradiction
    · have same := Option.some.inj chosen
      subst edge
      exact ⟨body,checked,rfl,hasPath,present⟩
  · contradiction

inductive Reachable (base : List Row) (paths : List Edge) : Row → Prop where
  | body {row} (original : row ∈ base) : Reachable base paths row
  | imported {origin target} (original : (origin,target) ∈ paths)
      (anchor : Reachable base paths origin) : Reachable base paths target

structure Rows (base : List Row) (paths : List Edge) where
  rows : List Row
  reachable : ∀ row, row ∈ rows → Reachable base paths row
  waiting : List {edge // edge ∈ paths}

private def add {base paths} (held : Rows base paths) (path : {edge // edge ∈ paths}) :
    WorkM (Rows base paths) := do
  let anchor ← NaturalAffine.witness (SourceRows.contains path.val.1 held.rows)
  if found : anchor.val = true then
    let present ← SourceRows.contains path.val.2 held.rows
    if present then return held
    have reached : Reachable base paths path.val.1 := by
      obtain ⟨before,after,ran⟩ := anchor.property
      have yes := SourceRows.contains_value _ _ before after anchor.val ran
      obtain ⟨row,member,equal⟩ := List.any_eq_true.mp (yes.symm.trans found)
      have source : path.val.1 = row := beq_iff_eq.mp equal
      exact source.symm ▸ held.reachable row member
    return ⟨path.val.2 :: held.rows,by
      intro row member
      rcases List.mem_cons.mp member with equal | older
      · subst row
        exact .imported path.property reached
      · exact held.reachable row older,held.waiting⟩
  else return {held with waiting := path :: held.waiting}

private theorem contains_membership (row : Row) (seen : List Row) (before after : Nat)
    (answer : Bool) (ran : (SourceRows.contains row seen).run before = (.ok answer,after)) :
    answer = true ↔ row ∈ seen := by
  rw [SourceRows.contains_value row seen before after answer ran, List.any_eq_true]
  constructor
  · rintro ⟨entry,member,same⟩
    exact (beq_iff_eq.mp same) ▸ member
  · intro member
    exact ⟨row,member,by simp⟩

private theorem add_preserves {base paths} (held output : Rows base paths) (path : {edge // edge ∈ paths})
    (before after : Nat) (ran : (add held path).run before = (.ok output,after)) :
    List.Sublist held.rows output.rows ∧ held.waiting ⊆ output.waiting ∧
      (path.val.2 ∈ output.rows ∨ (path ∈ output.waiting ∧ path.val.1 ∉ held.rows)) := by
  obtain ⟨anchor,middle,_,tail⟩ := bind_success _ _ _ _ _ ran
  obtain ⟨first,last,read⟩ := anchor.property
  have anchorMember := contains_membership path.val.1 held.rows first last anchor.val read
  by_cases found : anchor.val = true
  · simp only [found,dite_true] at tail
    obtain ⟨present,paid,test,rest⟩ := bind_success _ _ _ _ _ tail
    by_cases already : present = true
    · simp only [already,ite_true] at rest
      have same := (pure_success _ _ _ _ rest).1
      rw [same]
      exact ⟨List.Sublist.refl _,List.Subset.refl _,Or.inl
        ((contains_membership path.val.2 held.rows middle paid present test).mp already)⟩
    · simp only [already] at rest
      have same := (pure_success _ _ _ _ rest).1
      rw [same]
      exact ⟨List.sublist_cons_self _ _,List.Subset.refl _,Or.inl List.mem_cons_self⟩
  · simp only [found] at tail
    have same := (pure_success _ _ _ _ tail).1
    rw [same]
    exact ⟨List.Sublist.refl _,List.subset_cons_of_subset _ (List.Subset.refl _),
      Or.inr ⟨List.mem_cons_self,fun member => found (anchorMember.mpr member)⟩⟩

private theorem fold_preserves {base paths} (worklist : List {edge // edge ∈ paths})
    (held output : Rows base paths) (before after : Nat)
    (ran : (worklist.foldlM add held).run before = (.ok output,after)) :
    List.Sublist held.rows output.rows ∧ held.waiting ⊆ output.waiting ∧
      ∀ path ∈ worklist, path.val.2 ∈ output.rows ∨ (path ∈ output.waiting ∧ path.val.1 ∉ held.rows) := by
  induction worklist generalizing held before with
  | nil =>
    have same := (pure_success held output before after ran).1
    subst output
    exact ⟨List.Sublist.refl _,List.Subset.refl _,by simp⟩
  | cons head tail ih =>
    obtain ⟨step,middle,first,last⟩ := bind_success _ _ _ _ _ ran
    obtain ⟨headExtends,headWaiting,headTarget⟩ := add_preserves held step head before middle first
    obtain ⟨tailExtends,tailWaiting,tailTargets⟩ := ih step middle last
    refine ⟨headExtends.trans tailExtends,List.Subset.trans headWaiting tailWaiting,?_⟩
    intro path member
    rcases List.mem_cons.mp member with same | later
    · subst path
      rcases headTarget with done | ⟨waiting,absent⟩
      · exact Or.inl (tailExtends.subset done)
      · exact Or.inr ⟨tailWaiting waiting,absent⟩
    · rcases tailTargets path later with done | ⟨waiting,absent⟩
      · exact Or.inl done
      · exact Or.inr ⟨waiting,fun member => absent (headExtends.subset member)⟩

/-- Once a target has been reached, its incoming edge can be retired.
Only edges with an absent anchor need another pass. -/
private def close {base paths} : Nat → Rows base paths → WorkM (Rows base paths) :=
  Nat.rec (fun _ => throw .limit) fun _ next held => do
    exactWork (Exact.charge (16*(held.waiting.length+held.rows.length+1)))
    let extended ← held.waiting.foldlM add {held with waiting := []}
    if extended.rows.length == held.rows.length then return extended
    next extended

private theorem close_closed {base paths} (fuel : Nat) (held output : Rows base paths)
    (before after : Nat) (ran : (close fuel held).run before = (.ok output,after)) :
    List.Sublist held.rows output.rows ∧
      ∀ path ∈ held.waiting, path.val.1 ∈ output.rows → path.val.2 ∈ output.rows := by
  induction fuel generalizing held before with
  | zero => cases ran
  | succ fuel ih =>
    obtain ⟨_,charged,_,rest⟩ := bind_success _ _ _ _ _ ran
    obtain ⟨extended,paid,folded,finish⟩ := bind_success _ _ _ _ _ rest
    obtain ⟨extension,_,targets⟩ :=
      fold_preserves held.waiting {held with waiting := []} extended charged paid folded
    by_cases stopped : (extended.rows.length == held.rows.length) = true
    · simp only [stopped,ite_true] at finish
      have same := (pure_success extended output paid after finish).1
      subst output
      have unchanged : held.rows = extended.rows := extension.eq_of_length (beq_iff_eq.mp stopped).symm
      refine ⟨extension,fun path member anchor => ?_⟩
      exact (targets path member).resolve_right (fun waiting => waiting.2 (unchanged.symm ▸ anchor))
    · simp only [stopped] at finish
      obtain ⟨later,closed⟩ := ih extended paid finish
      refine ⟨extension.trans later,fun path member anchor => ?_⟩
      rcases targets path member with done | ⟨waiting,_⟩
      · exact later.subset done
      · exact closed path waiting anchor

private def chosenEdges {sources} (catalogue : GenericCatalogue.Checked sources) (full : Bool) :=
  if full then edges catalogue else directEdges catalogue

private def closeOriginal {sources} (catalogue : GenericCatalogue.Checked sources) (full : Bool)
    (base : List Row) : WorkM (Rows base (chosenEdges catalogue full)) := do
  exactWork (Exact.charge (8*(catalogue.auxiliary.length+catalogue.records.length+1)))
  -- Bound both scans before constructing the edges. A separator has a
  -- fixed size. Comparing a row name with the owner costs at most the
  -- owner's byte count. Exact source byte comparisons are metered in add.
  for body in catalogue.records do
    if full then
      exactWork (Exact.charge (16*(body.definition.original.envelope.occurrence.body.length+1) +
        16*(body.owner.utf8ByteSize+1)*(body.outcome.rows.length+1)))
    else
      exactWork (Exact.charge (16*(body.outcome.rows.length+1)))
  for item in catalogue.auxiliary do
    if let .imported _ _ resolved _ := item then
      exactWork (Exact.charge (8*(resolved.visited.length+1)))
  close (sources.size+1) ⟨base,(fun _ member => .body member),(chosenEdges catalogue full).attach⟩

/-- The executable import walk returns exactly the rows reachable from the
original seeds. Multiplicity affects the work paid, not which rows qualify. -/
private theorem closeOriginal_exact {sources} (catalogue : GenericCatalogue.Checked sources) (full : Bool) (base : List Row)
    (output : Rows base (chosenEdges catalogue full)) (before after : Nat)
    (ran : (closeOriginal catalogue full base).run before = (.ok output,after)) (row : Row) :
    row ∈ output.rows ↔ Reachable base (chosenEdges catalogue full) row := by
  refine ⟨output.reachable row,?_⟩
  obtain ⟨_,charged,_,rest⟩ := bind_success _ _ _ _ _ ran
  obtain ⟨_,scanned,_,imports⟩ := bind_success _ _ _ _ _ rest
  obtain ⟨_,paid,_,closedRun⟩ := bind_success _ _ scanned _ _ imports
  obtain ⟨extension,closed⟩ :=
    close_closed (sources.size+1) ⟨base,(fun _ member => .body member),(chosenEdges catalogue full).attach⟩ output paid after closedRun
  intro original
  induction original with
  | body member => exact extension.subset member
  | imported member _ ih => exact closed ⟨_,member⟩ (List.mem_attach _ _) ih

private def selectRow (related kept : List Row) (row : Row) : WorkM (List Row) := do
  let includeRow ← SourceRows.contains row related
  return if includeRow then row :: kept else kept

private def selectRows (related original : List Row) : WorkM (List Row) := do
  let kept ← original.foldlM (selectRow related) []
  return kept.reverse

private theorem selectRows_fold (related original kept output : List Row) (before after : Nat)
    (ran : (original.foldlM (selectRow related) kept).run before = (.ok output,after)) (row : Row) :
    row ∈ output ↔ row ∈ kept ∨ (row ∈ original ∧ row ∈ related) := by
  induction original generalizing kept before with
  | nil =>
    have same := (pure_success kept output before after ran).1
    subst output
    simp
  | cons head tail ih =>
    obtain ⟨next,middle,step,rest⟩ := bind_success _ _ _ _ _ ran
    obtain ⟨includeRow,paid,compared,returned⟩ := bind_success _ _ _ _ _ step
    have headMembership := contains_membership head related before paid includeRow compared
    have update := (pure_success (if includeRow then head :: kept else kept) next paid middle returned).1
    subst next
    cases included : includeRow with
    | false =>
      have absent : head ∉ related := fun member => Bool.false_ne_true (included.symm.trans (headMembership.mpr member))
      simp only [included,Bool.false_eq_true,ite_false] at rest
      rw [ih kept middle rest]
      simp only [List.mem_cons]
      constructor
      · rintro (prior | ⟨later,linked⟩)
        · exact Or.inl prior
        · exact Or.inr ⟨Or.inr later,linked⟩
      · rintro (prior | ⟨same | later,linked⟩)
        · exact Or.inl prior
        · exact False.elim (absent (same ▸ linked))
        · exact Or.inr ⟨later,linked⟩
    | true =>
      have present := headMembership.mp included
      simp only [included,ite_true] at rest
      rw [ih (head :: kept) middle rest]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | prior) | ⟨later,linked⟩)
        · exact Or.inr ⟨Or.inl rfl,present⟩
        · exact Or.inl prior
        · exact Or.inr ⟨Or.inr later,linked⟩
      · rintro (prior | ⟨same | later,linked⟩)
        · exact Or.inl (Or.inr prior)
        · exact Or.inl (Or.inl same)
        · exact Or.inr ⟨later,linked⟩

private theorem selectRows_order (related original kept output : List Row) (before after : Nat)
    (ran : (original.foldlM (selectRow related) kept).run before = (.ok output,after)) :
    output.Sublist (original.reverse ++ kept) := by
  induction original generalizing kept before with
  | nil =>
    have same := (pure_success kept output before after ran).1
    subst output
    simp
  | cons head tail ih =>
    obtain ⟨next,middle,step,rest⟩ := bind_success _ _ _ _ _ ran
    obtain ⟨includeRow,paid,_,returned⟩ := bind_success _ _ _ _ _ step
    have update := (pure_success (if includeRow then head :: kept else kept) next paid middle returned).1
    have ordered := ih next middle rest
    subst next
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases includeRow
    · exact ordered.trans ((List.Sublist.cons head (List.Sublist.refl kept)).append_left tail.reverse)
    · exact ordered

private theorem selected_order (related original output : List Row) (before after : Nat)
    (ran : (selectRows related original).run before = (.ok output,after)) : output.Sublist original := by
  obtain ⟨kept,middle,folded,returned⟩ := bind_success _ _ _ _ _ ran
  have same := (pure_success kept.reverse output middle after returned).1
  subst output
  simpa using (selectRows_order related original [] kept before middle folded).reverse

private theorem selectRows_exact (related original output : List Row) (before after : Nat)
    (ran : (selectRows related original).run before = (.ok output,after)) (row : Row) :
    row ∈ output ↔ row ∈ original ∧ row ∈ related := by
  obtain ⟨kept,middle,folded,returned⟩ := bind_success _ _ _ _ _ ran
  have same := (pure_success kept.reverse output middle after returned).1
  subst output
  simpa only [List.mem_reverse,List.not_mem_nil,false_or] using
    selectRows_fold related original [] kept before middle folded row

/-- The graph only queries actual artifact rows. Retain their exact
intersection with the complete closure of the original discoveries. -/
structure Coverage (sources : Sources) (base : List Row) (paths : List Edge) where
  rows : List Row
  original : ∀ row, row ∈ rows ↔ row ∈ sources.toList ∧ Reachable base paths row

private def readRows {sources} (catalogue : GenericCatalogue.Checked sources) (full : Bool)
    (base : List Row) : WorkM {result : Coverage sources base (chosenEdges catalogue full) //
      result.rows.Sublist sources.toList} := do
  let closed ← NaturalAffine.witness (closeOriginal catalogue full base)
  -- Array traversal, output cells and the retained row count. Exact row
  -- comparisons pay in contains.
  exactWork (Exact.charge (8*(sources.size+1)))
  let selected ← NaturalAffine.witness (selectRows closed.val.rows sources.toList)
  have ordered : selected.val.Sublist sources.toList := by
    obtain ⟨c,d,selectedRun⟩ := selected.property
    exact selected_order _ _ _ c d selectedRun
  return ⟨⟨selected.val,by
    intro row
    obtain ⟨a,b,closedRun⟩ := closed.property
    obtain ⟨c,d,selectedRun⟩ := selected.property
    exact (selectRows_exact _ _ _ c d selectedRun row).trans
      (and_congr_right' (closeOriginal_exact _ _ _ _ a b closedRun row))⟩,ordered⟩

private theorem direct_reachable {sources base row} (catalogue : GenericCatalogue.Checked sources)
    (original : Reachable base (directEdges catalogue) row) : Reachable base (edges catalogue) row := by
  induction original with
  | body member => exact .body member
  | imported edge _ ih => exact .imported (List.mem_append_left _ edge) ih

/-- If the direct import and prelude walk already covers the entire
original array, no qualified path can add a row to its intersection.
Otherwise pay for the full walk on the same remaining budget. -/
def read {sources} (catalogue : GenericCatalogue.Checked sources)
    (base : List Row) : WorkM (Coverage sources base (edges catalogue)) := do
  let direct ← readRows catalogue false base
  if complete : direct.val.rows.length = sources.size then
    return ⟨direct.val.rows,by
      intro row
      have same : direct.val.rows = sources.toList :=
        direct.property.eq_of_length (complete.trans Array.length_toList.symm)
      constructor
      · intro member
        have found := (direct.val.original row).mp member
        exact ⟨found.1,direct_reachable catalogue found.2⟩
      · intro member
        exact same.symm ▸ member.1⟩
  else
    return (← readRows catalogue true base).val

#print axioms added_edge_checked
#print axioms path_edge_checked
#print axioms read

end QleisliKernel.Qirf.RuntimeCatalogueImports
