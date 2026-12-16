import Growth
import Ruliology.CellularAutomata.Rule30Diagonals

/-!
# A permanent advance on the single seed

The left-edge packed recurrence and the 501 → 509 return through index 399
are also used in the kit's Rule30EdgeLocation. Here the diagonal recurrence
transports that return from tick 501, then a check of the eight phases fixes
the white cell used by DamagePyramid.advance at every tick.
-/

namespace Ride
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals DamagePyramid

private def leftRow : Nat → Nat
  | 0 => 1
  | t + 1 =>
    let a := leftRow t
    (a <<< 2) ^^^ ((a <<< 1) ||| a)

private theorem bit_left (t j : Nat) : (leftRow t).testBit j = D j t := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [leftRow,D,cell,Nat.testBit_succ] <;> omega
  | succ t ih =>
    rw [leftRow]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
    match j with
    | 0 => simp [ih,D_zero]
    | 1 => simp [ih,D_zero,D_one]
    | i+2 => simp [ih,D_step]

set_option maxRecDepth 8192 in
private theorem checked : leftRow 509 % 2^400 = leftRow 501 % 2^400 ∧
    (∀ k : Fin 8, (leftRow (501+k.val)).testBit 399 = false) ∧
    (leftRow 800).testBit 401 = true := by decide +kernel

theorem returns (t : Nat) (ht : 501 ≤ t) (j : Nat) (hj : j ≤ 399) :
    D j (t+8) = D j t := by
  induction ht generalizing j with
  | refl =>
    have h := congrArg (fun a : Nat => a.testBit j) checked.1
    simp only [Nat.testBit_mod_two_pow,show j < 400 by omega,decide_true,
      Bool.true_and,bit_left] at h
    exact h
  | @step t _ ih =>
    rw [show t+1+8=t+8+1 by omega]
    match j with
    | 0 => rw [D_zero,D_zero]
    | 1 => rw [D_one,D_one]
    | i+2 => rw [D_step i (t+8),D_step i t,ih i (by omega),ih (i+1) (by omega),ih (i+2) hj]

theorem white (t : Nat) (ht : 501 ≤ t) : D 399 t = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 509
    · have q := checked.2.1 ⟨t-501,by omega⟩
      change (leftRow (501+(t-501))).testBit 399 = false at q
      rwa [show 501+(t-501)=t by omega,bit_left] at q
    · have e := returns (t-8) (by omega) 399 (by omega)
      rw [show t-8+8=t by omega] at e
      exact e.trans (ih _ (by omega) (by omega))

/-- The undisturbed row in the moving right-edge frame. -/
def seed (n j : Nat) := R j (800+n)

private def toggle (a : Nat → Bool) (j : Nat) := if j = 1200 then !a j else a j

private theorem initial (a : Nat → Bool) (hb : a 1199 = true) :
    Front a (toggle a) 1200 ∧ a 1199 = true ∧ toggle a 1199 = true := by
  refine ⟨⟨?_,?_⟩,hb,hb⟩
  · intro i hi
    simp [toggle,Nat.ne_of_gt hi]
  · change a 1200 ≠ !a 1200
    cases a 1200 <;> decide

private theorem black_initial : seed 0 1199 = true := by
  have h := checked.2.2
  rw [bit_left] at h
  unfold seed R
  unfold D at h
  rw [show ((800+0 : Nat) : Int) - ((1199:Nat):Int) =
      ((401:Nat):Int) - ((800:Nat):Int) by omega]
  exact h

/-- Flip just site −400 at age 800, then tick both rows with the same rule. -/
def perturbed : Nat → Nat → Bool
  | 0 => toggle (seed 0)
  | n+1 => child (perturbed n)

theorem seed_next (n : Nat) : seed (n+1) = child (seed n) := by
  funext j
  unfold seed
  rw [← Nat.add_assoc]
  match j with
  | 0 =>
    change R 0 (800+n+1) = rule (R 0 (800+n)) false false
    rw [R_zero,R_zero]
    rfl
  | 1 =>
    change R 1 (800+n+1) = rule (R 1 (800+n)) (R 0 (800+n)) false
    rw [R_one_succ,R_zero]
    cases R 1 (800+n) <;> rfl
  | j+2 => exact R_step j _

theorem control (n : Nat) : seed n (1200+2*n+1) = false := by
  unfold seed R
  rw [show ((800+n : Nat) : Int) - (1200+2*n+1 : Nat) = 399 - ((800+n : Nat) : Int) by omega]
  exact white (800+n) (by omega)

private theorem black_child (a : Nat → Bool) (j : Nat)
    (h : a (j+2) = false) (e : a j = true) : child a (j+2) = true := by
  rw [child_two,h,e]
  cases a (j+1) <;> rfl

/-- The leading difference moves one site west every tick. The adjacent
digit just east of it stays black in both copies. -/
theorem ride (n : Nat) :
    Front (seed n) (perturbed n) (1200+2*n) ∧
      seed n (1199+2*n) = true ∧ perturbed n (1199+2*n) = true := by
  induction n with
  | zero => exact initial _ black_initial
  | succ n ih =>
    have h := control n
    have e : perturbed n (1200+2*n+1) = false :=
      (ih.1.1 _ (by omega)).symm.trans h
    rw [seed_next,perturbed,show 1200+2*(n+1)=1200+2*n+2 by omega,
      show 1199+2*(n+1)=1199+2*n+2 by omega]
    rw [show 1200+2*n+1=1199+2*n+2 by omega] at e
    refine ⟨(advance ih.1 h).1,black_child _ _ ?_ ih.2.1,black_child _ _ e ih.2.2⟩
    rwa [show 1199+2*n+2=1200+2*n+1 by omega]

/-- A shared second digit leaves strictly less than half the leading term
available for cancellation. -/
theorem lower {a b : Nat → Bool} {j n : Nat}
    (hf : Front a b (j+1)) (he : a j = b j) (hn : j+1 < n) :
    2^j < (read b n - read a n).natAbs := by
  have hs := read_agree_split a b (j+1) hf.1 (n-(j+1)-1)
  rw [show j+1+1+(n-(j+1)-1)=n by omega] at hs
  have eq (x : Nat → Bool) : read x (j+1) = read x j + (-2)^j * bit (x j) := rfl
  rw [eq a,eq b,he] at hs
  have hd := diff_lt a b j
  have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
  rcases top_cases a b (j+1) hf.2 with ht|ht <;>
    rw [ht,Int.pow_succ] at hs <;> omega

def damage (n : Nat) : Int :=
  read (perturbed n) (1601+2*n) - read (seed n) (1601+2*n)

/-- Pointwise bounds, including the initial flip. -/
theorem growth (n : Nat) :
    2^(1199+2*n) < (damage n).natAbs ∧ (damage n).natAbs < 2^(1201+2*n) := by
  obtain ⟨f,a,b⟩ := ride n
  unfold damage
  constructor
  · rw [show 1200+2*n=1199+2*n+1 by omega] at f
    exact lower f (a.trans b.symm) (by omega)
  · rw [show 1201+2*n=1200+2*n+1 by omega]
    exact one_row_bound (by omega) f

end Ride
