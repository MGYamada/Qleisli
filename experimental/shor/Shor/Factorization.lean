import Shor.Postprocess

/-! Partial correctness of Shor postprocessing on finite measurement records.
The specification mentions neither an algorithm nor a chosen ordering of primes. -/
namespace Shor

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsFactorization (N : Nat) (L : List Nat) : Prop :=
  L.prod = N ∧ ∀ p ∈ L, Prime p

abbrev Factorization (N : Nat) := { L : List Nat // IsFactorization N L }

abbrev Split (N : Nat) :=
  { de : Nat × Nat // ProperFactor N de.1 ∧ ProperFactor N de.2 ∧ de.1 * de.2 = N }

/-- Both arguments of a recursive call are strictly smaller, including the quotient. -/
theorem split_sound {N a y Q bound d e : Nat}
    (h : factorFromMeasurement N a y Q bound = some (d,e)) :
    ProperFactor N d ∧ ProperFactor N e ∧ d*e = N := by
  obtain ⟨hd,he,hm⟩ := factorFromMeasurement_sound N a y Q bound d e h
  have hlt := Nat.mul_lt_mul_of_pos_right hd.1 (show 0 < e by omega)
  rw [Nat.one_mul, hm] at hlt
  exact ⟨hd, ⟨he, hlt, ⟨d, hm.symm.trans (Nat.mul_comm d e)⟩⟩, hm⟩

def checkedSplit (N a y Q bound : Nat) : Option (Split N) :=
  match h : factorFromMeasurement N a y Q bound with
  | none => none
  | some (d,e) => some ⟨(d,e), split_sound h⟩

theorem checkedSplit_erase (N a y Q bound : Nat) :
    (checkedSplit N a y Q bound).map Subtype.val = factorFromMeasurement N a y Q bound := by
  unfold checkedSplit
  split <;> rename_i h <;> exact h.symm

/-- A simple finite primality test for terminal nodes only. -/
def checkPrime (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all fun d => decide (d ∣ p → d = 1)

theorem checkPrime_iff (p : Nat) : checkPrime p = true ↔ Prime p := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Prime]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases he : d = p
    · exact .inr he
    · exact .inl (h d (by omega) hd)
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun d hlt hd => (h d hd).resolve_right (by omega)⟩

theorem IsFactorization.combine {d e N : Nat} {L R : List Nat}
    (left : IsFactorization d L) (right : IsFactorization e R) (hm : d*e = N) :
    IsFactorization N (L ++ R) := by
  refine ⟨by rw [List.prod_append, left.1, right.1, hm], ?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (left.2 p) (right.2 p)

/-- Compositional interface for callers with their own primality evidence. -/
def Factorization.ofPrime {p : Nat} (hp : Prime p) : Factorization p :=
  ⟨[p], List.prod_singleton, by simpa using hp⟩

def Factorization.join {N : Nat} (s : Split N)
    (left : Factorization s.val.1) (right : Factorization s.val.2) : Factorization N :=
  ⟨left.val ++ right.val, left.property.combine right.property s.property.2.2⟩

/-- A finite transcript contains bases and measured words, never claimed factors.
No probabilistic assumption is made about how it was obtained. -/
inductive Trace where
  | leaf
  | split (a y Q bound : Nat) (left right : Trace)

/-- Replay each recorded split through the original Shor decoder. -/
def run : Nat → Trace → Option (List Nat)
  | N, .leaf => if N = 1 then some [] else if checkPrime N then some [N] else none
  | N, .split a y Q bound left right =>
    (factorFromMeasurement N a y Q bound).bind fun de =>
      (run de.1 left).bind fun L =>
        (run de.2 right).map fun R => L ++ R

theorem run_sound {N : Nat} {t : Trace} {L : List Nat}
    (h : run N t = some L) : IsFactorization N L := by
  induction t generalizing N L with
  | leaf =>
    rw [run] at h
    split at h
    · rename_i hn
      cases h
      exact ⟨hn.symm, by simp⟩
    · split at h
      · rename_i hp
        cases h
        exact ⟨List.prod_singleton, by simpa using (checkPrime_iff N).mp hp⟩
      · contradiction
  | split a y Q bound left right ihl ihr =>
    rw [run] at h
    obtain ⟨⟨d,e⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (ihl hx).combine (ihr hy) (split_sound hs).2.2

/-- The dependent return type packages the actual successful output. -/
def certified (N : Nat) (t : Trace) : Option (Factorization N) :=
  match h : run N t with
  | none => none
  | some L => some ⟨L, run_sound h⟩

theorem certified_erase (N : Nat) (t : Trace) :
    (certified N t).map Subtype.val = run N t := by
  unfold certified
  split <;> rename_i h <;> exact h.symm

theorem certified_of_success {N : Nat} {t : Trace} {L : List Nat}
    (h : run N t = some L) :
    ∃ f : Factorization N, certified N t = some f ∧ f.val = L :=
  Option.map_eq_some_iff.mp ((certified_erase N t).trans h)

#print axioms split_sound
#print axioms checkedSplit_erase
#print axioms checkPrime_iff
#print axioms Factorization.ofPrime
#print axioms Factorization.join
#print axioms run_sound
#print axioms certified
#print axioms certified_erase
#print axioms certified_of_success
end Shor
