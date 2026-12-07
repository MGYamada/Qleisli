import Shor.RealOrder
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
namespace Shor.Cyclo
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Q : Nat}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- Integral Chebyshev recurrence for twice the real coordinate.
This reference algorithm is exponential in the level, not the proof method. -/
def cheb (n : Nat) : Nat → Coord n × Coord n
  | 0 => (Coord.lit n 2,Coord.gen n)
  | k+1 =>
    let p := cheb n k
    (p.2,Coord.plus n (Coord.times n (Coord.gen n) p.2) (Coord.neg n p.1))

def twiceC (n k : Nat) : Coord n := (cheb n k).1

theorem twice_step (n k : Nat) :
    twiceC n (k+2) = Coord.plus n (Coord.times n (Coord.gen n) (twiceC n (k+1)))
      (Coord.neg n (twiceC n k)) := rfl

variable (T : Tower R) (z : Phase R Q) {n : Nat}

theorem twiceC_spec (hz : 2*z.c 1 = T.t n) (k : Nat) :
    Coord.eval T n (twiceC n k) = 2*z.c k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show twiceC n 0 = Coord.lit n 2 from rfl,Coord.lit_eval,Int.natCast_zero,z.c0,Semiring.mul_one]
      exact Ring.intCast_ofNat 2
    | 1 => rw [show twiceC n 1 = Coord.gen n from rfl,Coord.gen_eval,Int.natCast_one,hz]
    | j+2 =>
      rw [twice_step,Coord.plus_eval,Coord.times_eval,Coord.neg_eval,Coord.gen_eval,← hz,
        ih (j+1) (by omega),ih j (by omega)]
      have hc := z.ca ((j+1:Nat):Int) (-1)
      rw [z.cn,z.sn,show ((j+1:Nat):Int)+ -1 = (j:Int) by omega] at hc
      rw [show ((j+2:Nat):Int) = ((j+1:Nat):Int)+1 by omega, z.ca]
      grind

theorem twice_abs (hz : 2*z.c 1 = T.t n) (t : Int) :
    Coord.eval T n (twiceC n t.natAbs) = 2*z.c t := by
  rw [twiceC_spec T z hz]
  by_cases h : t < 0
  · rw [show (t.natAbs:Int) = -t by omega,z.cn]
  · rw [show (t.natAbs:Int) = t by omega]

def csum (n : Nat) (f : Nat → Coord n) : List Nat → Coord n
  | [] => Coord.lit n 0
  | i::is => Coord.plus n (f i) (csum n f is)

theorem csum_spec (f : Nat → Coord n) (xs : List Nat) :
    Coord.eval T n (csum n f xs) = total (fun i => Coord.eval T n (f i)) xs := by
  induction xs with
  | nil => rw [csum,Coord.lit_eval, Ring.intCast_zero, total]
  | cons i is ih => rw [csum,Coord.plus_eval,ih,total]

def energyWord (n L : Nat) (t : Nat → Int) :=
  csum n (fun i => csum n (fun j =>
    twiceC n (t i + -t j).natAbs) (List.range L)) (List.range L)

theorem energyWord_spec (hz : 2*z.c 1 = T.t n) (L : Nat) (t : Nat → Int) :
    Coord.eval T n (energyWord n L t) = 2*energy z L t := by
  simp only [energyWord,csum_spec,twice_abs T z hz,total_scale,energy_expand]

def massWord (n Q r y : Nat) : Coord n :=
  csum n (fun j => energyWord n (len Q r j) (fun k => 2*(r:Int)*y*k)) (List.range r)

def successWord (n Q N a r : Nat) : Coord n :=
  csum n (massWord n Q r) (recoveredBins N a Q r)

theorem successWord_spec (hz : 2*z.c 1 = T.t n) (N a r : Nat) :
    Coord.eval T n (successWord n Q N a r) = 2*successMass z N a r := by
  simp only [successWord,massWord,csum_spec,energyWord_spec T z hz,total_scale,
    successMass]
  rfl

/-- Raw dyadic word for the actual probability, including 1/(2 Q²). -/
def probabilityWord (m N a r : Nat) : RealWord :=
  ⟨m,successWord m (2^(m+1)) N a r,1+(m+1)+(m+1)⟩

theorem probabilityWord_spec {m : Nat} (w : Phase R (2^(m+1))) (hw : 2*w.c 1 = T.t m)
    (N a r : Nat) :
    RealWord.value T (probabilityWord m N a r) = successProb w (T.half^(m+1)) N a r := by
  unfold probabilityWord RealWord.value
  dsimp only
  rw [successWord_spec T w hw,Semiring.pow_add T.half,Semiring.pow_add T.half,Semiring.pow_succ T.half 0,
      Semiring.pow_zero,Semiring.one_mul,successProb,prob_sum]
  unfold successMass
  have hh := T.dyadic
  rw [show (T.half^(m+1))^2 = T.half^(m+1)*T.half^(m+1) by grind]
  grind

/-- Compare φ(r) to 16 r P in integer coordinates at the same level. -/
def checkBound (m N a r : Nat) : Bool :=
  let q := 2^(m+1)
  Coord.le m (Coord.lit m ((phi r*q*q:Nat):Int))
    (Coord.times m (Coord.lit m ((8*r:Nat):Int)) (successWord m q N a r))

theorem checkBound_ok {m N a r : Nat} (h : IsOrder N a r)
    (hs : r^2 < 2^(m+1)) (h2 : 2*r ≤ 2^(m+1)) (T' : Tower R) :
    checkBound m N a r = true := by
  obtain ⟨w,hw⟩ := T'.phase m
  unfold checkBound
  dsimp only
  rw [Coord.le_spec T',Coord.lit_eval,Coord.times_eval,Coord.lit_eval,successWord_spec T' w hw,
      Ring.intCast_natCast,Ring.intCast_natCast, Semiring.natCast_mul,Semiring.natCast_mul,
      Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 8]
  have hh := success_bound w rfl h hs h2
  grind

#print axioms probabilityWord_spec
#print axioms checkBound_ok
end Shor.Cyclo
