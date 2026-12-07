import ForestPacketBridge
import Ruliology.CellularAutomata.Rule30Window

namespace RowForest.FiniteCheck
open Ruliology.CellularAutomata Rule30Jen Rule30RowForest Rule30Window
open RowForest.PacketBridge

/-- Pack the current row eastward from the next cell. On black only the
spatial origin advances. On white the next row and the next spatial origin
give bit i as old i XOR (old i+1 OR old i+2). -/
def walk : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | k+1, b, t =>
    if b.testBit 0 then walk k (b >>> 1) t
    else walk k (b ^^^ ((b >>> 1) ||| (b >>> 2))) (t+1)

theorem walk_cut (k b t : Nat) (x : Int)
    (ok : ∀ i < 2*k, b.testBit i = cell t (x+i)) : walk k b t = cut t x k := by
  induction k generalizing b t x with
  | zero => rfl
  | succ k ih =>
    have first := ok 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at first
    have tail := cut_continue (v:=t) (x:=x) (a:=1) (u:=advance x t) (y:=x+1) (b:=0)
      (by simp) (by simp [cut]) k
    rw [show 1+k = k+1 by omega, Nat.zero_add] at tail
    rw [tail, walk]
    cases bit : b.testBit 0
    · have white := bit.symm.trans first
      simp only [Bool.false_eq_true, ↓reduceIte, advance, ←white]
      apply ih
      intro i hi
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
          ok i (by omega), ok (1+i) (by omega), ok (2+i) (by omega)]
      change _ = rule (cell t (x+1+i-1)) (cell t (x+1+i)) (cell t (x+1+i+1))
      simp only [rule]
      rw [show x+1+(i:Int)-1 = x+i by omega, show x+1+(i:Int) = x+(1+i:Nat) by omega,
          show x+(1+i:Nat)+1 = x+(2+i:Nat) by omega]
    · have black := bit.symm.trans first
      simp only [↓reduceIte, advance, ←black]
      apply ih
      intro i hi
      rw [Nat.testBit_shiftRight, ok _ (by omega)]
      congr 1
      omega

/-- The next k physical cuts depend on at most 2k bits of the initial row. -/
theorem physical_chunk (K t offset k : Nat) (h : t ≤ K) :
    cut t ((offset:Int)-K) k =
    walk k (((row K t) >>> offset) % 2^(2*k)) t := by
  symm
  apply walk_cut
  intro i hi
  simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_shiftRight, row_testBit K t h]
  congr 1
  omega

def stepRows : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => stepRows k (stepRow a)

theorem rows_more (K t n : Nat) : row K (t+n) = stepRows n (row K t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [show t+(n+1) = (t+1)+n by omega, ih (t+1)]
    rfl

theorem extend_cut {v t d k : Nat} {x y : Int} (a : cut v x d = t) (b : x+d=y)
    (u : Nat) (h : cut t y k = u) : cut v x (d+k) = u :=
  (cut_continue (a:=d) (b:=0) (sameSite:=by simpa using b) (sameAge:=a) k).trans
    (by simpa using h)

/-- Equal endpoints of a monotone family force every intermediate packet to vanish. -/
theorem clearance_mono {a b : Nat} (ab : a ≤ b) : clearance a ≤ clearance b := by
  induction ab with
  | refl => exact Nat.le_refl _
  | step h ih =>
    refine Nat.le_trans ih ?_
    unfold clearance
    rw [cut_eq_waits, cut_eq_waits]
    exact RowForest.Clock.adjacent_order singletonWheel _ _

theorem same_plateau {a b s : Nat} (left : a ≤ s-1) (right : s ≤ b)
    (same : clearance a = clearance b) : clearance (s-1) = clearance s := by
  have h₁ := clearance_mono left
  have h₂ := clearance_mono right
  have h₃ := clearance_mono (show s-1 ≤ s by omega)
  omega

end RowForest.FiniteCheck
