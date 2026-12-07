import Shor.GatePowers

/-! Equality before and after arbitrary common mixing of the exponent register.
No analytic or unitarity law is assumed for the mixing function. -/
namespace Shor.Gates

variable {n m N a inv : Nat} {R : Type}

/-- A profile puts the amplitude at k entirely in the work state target k. -/
def profile (zero : R) (v : Fin (2^m) → R) (target : Fin (2^m) → State n)
    (z : Reg m n) : R := if z.2 = target z.1 then v z.1 else zero

def push (g : Rev (Reg m n)) (ψ : Reg m n → R) (z : Reg m n) : R := ψ (g.back z)

theorem push_inverse (g : Rev (Reg m n)) (ψ : Reg m n → R) :
    push g.inv (push g ψ) = ψ := by
  funext z
  simp only [push, Rev.inv, Rev.left]

theorem gateProfile_eq (hN : N ≤ 2^n) (hn : 1 < N) (hi : inv*a%N = 1)
    (zero : R) (v : Fin (2^m) → R) :
    push (fullExp m n N a inv) (profile zero v (fun _ => state n 1 0 false)) =
      profile zero v (fun k => state n (orbit N a k.val) 0 false) := by
  funext z
  obtain ⟨k,z⟩ := z
  let g := modExpG n N a inv k.val m
  have he : g.run (state n 1 0 false) = state n (orbit N a k.val) 0 false := by
    simpa only [Nat.mul_one,orbit] using modExpG_apply hN hn hi k.isLt
  have iff : g.back z = state n 1 0 false ↔ z = state n (orbit N a k.val) 0 false := by
    rw [← he]
    constructor
    · intro h
      exact (g.right z).symm.trans (congrArg g.run h)
    · intro h
      exact (congrArg g.back h).trans (g.left _)
  change (if g.back z = state n 1 0 false then v k else zero) =
    if z = state n (orbit N a k.val) 0 false then v k else zero
  simp only [iff]

/-- Mix the exponent coordinate alone, e.g. by the same Fourier transform.
The coefficient model is a parameter, so this does not prove QFT unitarity. -/
def mix (F : (Fin (2^m) → R) → Fin (2^m) → R) (ψ : Reg m n → R) (z : Reg m n) :=
  F (fun k => ψ (k,z.2)) z.1

theorem gateFinal_eq (hN : N ≤ 2^n) (hn : 1 < N) (hi : inv*a%N = 1)
    (zero : R) (v : Fin (2^m) → R) (F : (Fin (2^m) → R) → Fin (2^m) → R) :
    mix F (push (fullExp m n N a inv) (profile zero v (fun _ => state n 1 0 false))) =
    mix F (profile zero v (fun k => state n (orbit N a k.val) 0 false)) :=
  congrArg (mix F) (gateProfile_eq hN hn hi zero v)

theorem gateFinal_clean (hN : N ≤ 2^n) (hn : 1 < N) (hi : inv*a%N = 1)
    (zero : R) (v : Fin (2^m) → R) (F : (Fin (2^m) → R) → Fin (2^m) → R)
    (hF : ∀ k, F (fun _ => zero) k = zero) (y : Fin (2^m)) (x : Word n) (z : Cell n)
    (hz : z ≠ cell n 0 false) :
    mix F (push (fullExp m n N a inv) (profile zero v (fun _ => state n 1 0 false)))
      (y,x,z) = zero := by
  rw [gateFinal_eq hN hn hi]
  have he : (fun k : Fin (2^m) =>
      profile zero v (fun j => state n (orbit N a j.val) 0 false) (k,x,z)) =
      (fun _ => zero) := by
    funext k
    simp [profile, state, hz]
  exact (congrArg (fun u => F u y) he).trans (hF y)

#print axioms push_inverse
#print axioms gateFinal_eq
#print axioms gateFinal_clean
end Shor.Gates
