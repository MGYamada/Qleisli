import Shor.OrderBounds
/-! D3 over finite words. k is an unchanged control parameter. All operations
below have explicit inverses on the entire space, including dirty inputs. -/
namespace Shor.Gates

structure Rev (α : Type) where
  run : α → α
  back : α → α
  left : ∀ x, back (run x) = x
  right : ∀ x, run (back x) = x

variable {α : Type}
def Rev.seq (a b : Rev α) : Rev α where
  run x := b.run (a.run x)
  back x := a.back (b.back x)
  left x := by rw [b.left, a.left]
  right x := by rw [a.right, b.right]

def Rev.inv (a : Rev α) : Rev α := ⟨a.back,a.run,a.right,a.left⟩
def Rev.id (α : Type) : Rev α := ⟨fun x => x, fun x => x,fun _ => rfl,fun _ => rfl⟩
infixr:60 " >>>> " => Rev.seq

def W (n : Nat) := 2 * 2^n
theorem wpos (n : Nat) : 0 < W n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
abbrev Word (n : Nat) := Fin (W n)
abbrev Cell (n : Nat) := Word n × Bool
def word (n x : Nat) : Word n := ⟨x % W n, Nat.mod_lt _ (wpos n)⟩
def cell (n b : Nat) (f : Bool) : Cell n := (word n b, f)

variable {n : Nat}
theorem word_val (x : Word n) : word n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

def shift (n : Nat) (d : Bool → Nat) (z : Cell n) : Cell n :=
  cell n (z.1.val + d z.2) z.2

theorem shift_cell (n : Nat) (d : Bool → Nat) (b : Nat) (f : Bool) :
    shift n d (cell n b f) = cell n (b + d f) f :=
  Prod.ext (Fin.ext (Nat.mod_add_mod b (W n) (d f))) rfl

private theorem shift_cancel (d e : Bool → Nat) (h : ∀ f, (d f + e f) % W n = 0)
    (z : Cell n) : shift n e (shift n d z) = z := by
  obtain ⟨x,f⟩ := z
  have hz : (x,f) = cell n x.val f := by simp only [cell, word_val]
  rw [hz, shift_cell, shift_cell, Nat.add_assoc]
  change cell n _ f = (word n x.val, f)
  rw [word_val]
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change (x.val + (d f + e f)) % W n = x.val
  rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]

private theorem undo (n x : Nat) : (x + (W n - x % W n)) % W n = 0 := by
  rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (wpos n))), Nat.mod_self]

def add (n : Nat) (d : Bool → Nat) : Rev (Cell n) where
  run := shift n d
  back := shift n (fun f => W n - d f % W n)
  left := shift_cancel _ _ (fun f => undo n (d f))
  right := shift_cancel _ _ (fun f => (congrArg (· % W n) (Nat.add_comm _ _)).trans (undo n (d f)))

def flipMSB (n : Nat) (z : Cell n) : Cell n :=
  (z.1, z.2 ^^ decide (2^n ≤ z.1.val))

theorem flip_twice (z : Cell n) : flipMSB n (flipMSB n z) = z := by
  obtain ⟨x,f⟩ := z
  unfold flipMSB
  dsimp only
  cases f <;> cases decide (2^n ≤ x.val) <;> rfl

def cnot (n : Nat) : Rev (Cell n) :=
  ⟨flipMSB n, flipMSB n, flip_twice, flip_twice⟩

theorem flip_cell (n b : Nat) (f : Bool) :
    flipMSB n (cell n b f) = cell n b (f ^^ decide (2^n ≤ b % W n)) := rfl

/-- The control value is constant throughout the nine gates. -/
def modAdd (n N a : Nat) (on : Bool) : Rev (Cell n) :=
  let t := if on then a else 0
  add n (fun _ => t) >>>> add n (fun _ => W n - N) >>>> cnot n >>>>
  add n (fun f => if f then N else 0) >>>> add n (fun _ => W n - t) >>>>
  add n (fun _ => 2^n) >>>> cnot n >>>> add n (fun _ => 2^n) >>>> add n (fun _ => t)

private theorem red {x w r k : Nat} (h : x = r + k*w) (hr : r < w) :
    x % w = r := by rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem cell_congr {x y : Nat} {f : Bool} (h : x % W n = y % W n) :
    cell n x f = cell n y f := Prod.ext (Fin.ext h) rfl

theorem modAdd_apply {N a b : Nat} (on : Bool) (hN : N ≤ 2^n) (ha : a < N) (hb : b < N) :
    (modAdd n N a on).run (cell n b false) = cell n ((b + if on then a else 0) % N) false := by
  have ht : (if on then a else 0) < N := by split <;> omega
  simp only [modAdd, Rev.seq, add, cnot, shift_cell, flip_cell, Bool.false_xor]
  generalize (if on then a else 0) = t at ht ⊢
  unfold W
  by_cases hge : N ≤ b+t
  · have h1 : (b+t+(2*2^n-N))%(2*2^n) = b+t-N := red (k:=1) (by omega) (by omega)
    have hd1 : decide (2^n ≤ b+t-N) = false := by simp; omega
    rw [h1, hd1]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Bool.false_xor]
    have h2 : (b+t+(2*2^n-N)+(2*2^n-t)+2^n)%(2*2^n) = b+2^n-N :=
      red (k:=2) (by omega) (by omega)
    have hd2 : decide (2^n ≤ b+2^n-N) = false := by simp; omega
    rw [h2, hd2, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show b+t-N < N by omega)]
    apply cell_congr
    unfold W
    rw [Nat.mod_eq_of_lt (show b+t-N < 2*2^n by omega)]
    exact red (k:=3) (by omega) (by omega)
  · have h1 : (b+t+(2*2^n-N))%(2*2^n) = b+t+(2*2^n-N) := Nat.mod_eq_of_lt (by omega)
    have hd1 : decide (2^n ≤ b+t+(2*2^n-N)) = true := by simp; omega
    rw [h1, hd1]
    simp only [ite_true]
    have h2 : (b+t+(2*2^n-N)+N+(2*2^n-t)+2^n)%(2*2^n) = b+2^n :=
      red (k:=2) (by omega) (by omega)
    have hd2 : decide (2^n ≤ b+2^n) = true := by simp
    rw [h2, hd2, Nat.mod_eq_of_lt (show b+t < N by omega)]
    apply cell_congr
    unfold W
    rw [Nat.mod_eq_of_lt (show b+t < 2*2^n by omega)]
    exact red (k:=3) (by omega) (by omega)

theorem modAdd_flag_dirty {N b : Nat} (a : Nat) (hb : N ≤ b) (hp : b < 2^n) :
    ((modAdd n N a false).run (cell n b false)).2 = true := by
  simp only [modAdd, Rev.seq, add, cnot, shift_cell, flip_cell, Bool.false_xor,
    Bool.false_eq_true, ite_false, Nat.add_zero, Nat.sub_zero]
  unfold W
  have h1 : (b+(2*2^n-N))%(2*2^n) = b-N := red (k:=1) (by omega) (by omega)
  have hd : decide (2^n ≤ b-N) = false := by simp; omega
  rw [h1, hd]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Bool.false_xor]
  have h2 : (b+(2*2^n-N)+2*2^n+2^n)%(2*2^n) = b-N+2^n :=
    red (k:=2) (by omega) (by omega)
  rw [h2]
  simp [cell]

/-- Low i bits of the work register act as individual controls. -/
def accum (n N c x : Nat) (on : Bool) : Nat → Rev (Cell n)
  | 0 => Rev.id _
  | i+1 => accum n N c x on i >>>> modAdd n N (c*2^i % N) (on && x.testBit i)

theorem bit_step (x i : Nat) :
    x % 2^(i+1) = x % 2^i + 2^i*(x.testBit i).toNat := by
  rw [Nat.toNat_testBit, Nat.pow_succ]
  have h : x = x%2^i + 2^i*(x/2^i%2) + (x/2^i/2)*(2^i*2) := by
    calc
      _ = x%2^i + 2^i*(x/2^i) := (Nat.mod_add_div _ _).symm
      _ = x%2^i + 2^i*(x/2^i%2 + 2*(x/2^i/2)) :=
        congrArg (fun y => x%2^i + 2^i*y) (Nat.mod_add_div (x/2^i) 2).symm
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  apply red h
  have h1 := Nat.mod_lt x (show 0 < 2^i from Nat.pow_pos (by decide))
  have h2 := Nat.mod_lt (x/2^i) (by decide : 0 < 2)
  have h3 := Nat.mul_le_mul_left (2^i) (show x/2^i%2 ≤ 1 by omega)
  rw [Nat.mul_one] at h3
  omega

theorem accum_apply {N b : Nat} (c x : Nat) (on : Bool) (hN : N ≤ 2^n)
    (hb : b < N) (i : Nat) :
    (accum n N c x on i).run (cell n b false) =
      cell n ((b + if on then c*(x % 2^i) else 0) % N) false := by
  have hn : 0 < N := by omega
  induction i with
  | zero => cases on <;> simp [accum, Rev.id, Nat.mod_one, Nat.mod_eq_of_lt hb]
  | succ i ih =>
    simp only [accum, Rev.seq, ih]
    rw [modAdd_apply _ hN (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)]
    have hh : x % 2^(i+1) = x % 2^i + 2^i*(x.testBit i).toNat := by
      exact bit_step x i
    rw [hh]
    cases on <;> cases x.testBit i <;>
      simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add, Nat.add_assoc]

abbrev State (n : Nat) := Word n × Cell n
def state (n x b : Nat) (f : Bool) : State n := (word n x,cell n b f)

def cmult (n N c : Nat) (on : Bool) : Rev (State n) where
  run z := (z.1,(accum n N c z.1.val on n).run z.2)
  back z := (z.1,(accum n N c z.1.val on n).back z.2)
  left z := by simp only [Rev.left]
  right z := by simp only [Rev.right]

theorem cmult_apply {N b : Nat} (c : Nat) (x : Word n) (on : Bool)
    (hN : N ≤ 2^n) (hb : b < N) :
    (cmult n N c on).run (x,cell n b false) =
    (x,cell n ((b + if on then c*(x.val % 2^n) else 0) % N) false) :=
  Prod.ext rfl (accum_apply c x.val on hN hb n)

def swapRun (on : Bool) (z : State n) : State n :=
  if on then (z.2.1,z.1,z.2.2) else z

def cswap (n : Nat) (on : Bool) : Rev (State n) :=
  ⟨swapRun on, swapRun on, by intro z; cases on <;> rfl, by intro z; cases on <;> rfl⟩

def inPlaceG (n N c d : Nat) (on : Bool) : Rev (State n) :=
  cmult n N c on >>>> cswap n on >>>> (cmult n N d on).inv

theorem word_small {x : Nat} (hx : x < 2^n) : (word n x).val = x :=
  Nat.mod_eq_of_lt (show x < 2*2^n by omega)

theorem cmult_zero {N x : Nat} (c : Nat) (on : Bool) (hN : N ≤ 2^n)
    (hx : x < N) :
    (cmult n N c on).run (state n x 0 false) =
      state n x (if on then c*x%N else 0) false := by
  unfold state
  rw [cmult_apply _ _ _ hN (by omega), word_small (show x < 2^n by omega),
    Nat.mod_eq_of_lt (show x < 2^n by omega)]
  cases on <;> simp

theorem inPlaceG_apply {N x c d : Nat} (on : Bool) (hN : N ≤ 2^n)
    (hx : x < N) (hi : d*c%N = 1) :
    (inPlaceG n N c d on).run (state n x 0 false) =
    state n (if on then c*x%N else x) 0 false := by
  have hn : 0 < N := by omega
  have he : d*(c*x%N)%N = x := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hi, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt hx]
  simp only [inPlaceG, Rev.seq, Rev.inv, cmult_zero c on hN hx]
  have swapEq : (cswap n on).run (state n x (if on then c*x%N else 0) false) =
      (cmult n N d on).run (state n (if on then c*x%N else x) 0 false) := by
    cases on
    · simp only [Bool.false_eq_true, ite_false, cmult_zero d false hN hx]
      rfl
    · simp only [ite_true, cmult_zero d true hN (Nat.mod_lt (c*x) hn), he]
      rfl
  rw [swapEq, Rev.left]

#print axioms modAdd_apply
#print axioms modAdd_flag_dirty
#print axioms cmult_apply
#print axioms inPlaceG_apply
end Shor.Gates
