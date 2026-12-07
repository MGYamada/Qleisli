import Shor.Reduction
import Shor.Factorization

/-! Sufficient conditions for a measured word to yield a split, and, if both
children are prime, a full factorization. No assumption about the distribution. -/
namespace Shor

def orderFactor (N a r : Nat) : Nat := Nat.gcd (orbit N a (r/2)-1) N

theorem factorFromMeasurement_of_order {N a r y Q bound : Nat}
    (hN : 1 < N) (h : IsOrder N a r) (heven : r%2 = 0)
    (hm1 : orbit N a (r/2) ≠ N-1) (hc : r ∈ measuredCandidates y Q bound) :
    factorFromMeasurement N a y Q bound = some (orderFactor N a r, N / orderFactor N a r) := by
  unfold factorFromMeasurement
  rw [pickPeriod_eq_order N a r _ h hc]
  simp [bind, Option.bind, recoverFactor_of_order hN h heven hm1, orderFactor]

theorem run_prime {p : Nat} (hp : Prime p) : run p .leaf = some [p] := by
  have h := hp.1
  simp [run, show p ≠ 1 by omega, (checkPrime_iff p).mpr hp]

theorem run_of_split {N a y Q bound d e : Nat} {left right : Trace} {L R : List Nat}
    (hs : factorFromMeasurement N a y Q bound = some (d,e))
    (hl : run d left = some L) (hr : run e right = some R) :
    run N (.split a y Q bound left right) = some (L ++ R) := by
  simp [run, hs, hl, hr]

theorem certified_of_order_primes {N a r y Q bound : Nat}
    (hN : 1 < N) (h : IsOrder N a r) (heven : r%2 = 0)
    (hm1 : orbit N a (r/2) ≠ N-1) (hc : r ∈ measuredCandidates y Q bound)
    (hd : Prime (orderFactor N a r)) (he : Prime (N / orderFactor N a r)) :
    ∃ f : Factorization N, certified N (.split a y Q bound .leaf .leaf) = some f ∧
      f.val = [orderFactor N a r, N / orderFactor N a r] := by
  exact certified_of_success
    (run_of_split (factorFromMeasurement_of_order hN h heven hm1 hc) (run_prime hd) (run_prime he))

#print axioms factorFromMeasurement_of_order
#print axioms certified_of_order_primes
end Shor

namespace Shor
/-- A concrete use of the conditional theorem, including the candidate premise. -/
theorem example15 :
    ∃ f : Factorization 15, certified 15 (.split 2 64 256 14 .leaf .leaf) = some f ∧
      f.val = [3,5] := by
  exact certified_of_order_primes (r := 4) (by decide)
    ((checkOrder_iff 15 2 4).mp (by decide)) (by decide) (by decide) (by decide)
    ((checkPrime_iff _).mp (by decide)) ((checkPrime_iff _).mp (by decide))
#print axioms example15
end Shor
