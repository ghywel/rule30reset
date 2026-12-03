import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization

/-! The moving western half of Rule 30, its two freely prescribable traces,
and the response to inserting one new bit next to that half. -/
namespace WestRails
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

def rail (q : Nat → Bool) : Nat → Nat → Bool
  | 0, i => q i
  | t+1, i => rule (rail q t (i+2)) (rail q t (i+1)) (rail q t i)

theorem physical (x : Int → Bool) (L : Int) (t i : Nat) :
    rail (fun k => x (L-1-k)) t i = evol x t (L-t-1-i) := by
  induction t generalizing i with
  | zero => simp [rail, evol]
  | succ t ih =>
    rw [rail, ih, ih, ih, evol]
    congr 2 <;> omega

def rebuild (b c : Nat → Bool) : Nat → Nat → Bool
  | 0, t => b t
  | 1, t => c t
  | i+2, t => xor (rebuild b c i (t+1)) (rebuild b c (i+1) t || rebuild b c i t)

theorem realizes (b c : Nat → Bool) (t i : Nat) :
    rail (fun k => rebuild b c k 0) t i = rebuild b c i t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [rail, ih, ih, ih, rebuild]
    cases rebuild b c i (t+1) <;> cases rebuild b c (i+1) t <;> cases rebuild b c i t <;> rfl

theorem recovers (q : Nat → Bool) : ∀ i t : Nat,
    rebuild (fun s => rail q s 0) (fun s => rail q s 1) i t = rail q t i
  | 0, _ => rfl
  | 1, _ => rfl
  | i+2, t => by
    rw [rebuild, recovers q i (t+1), recovers q (i+1) t, recovers q i t, rail]
    cases rail q t (i+2) <;> cases rail q t (i+1) <;> cases rail q t i <;> rfl

def prepend (e : Bool) (q : Nat → Bool) : Nat → Bool
  | 0 => e
  | i+1 => q i

theorem prepend_rest (q : Nat → Bool) (e : Bool) (t i : Nat) :
    rail (prepend e q) t (i+1) = rail q t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change rule _ _ _ = rule _ _ _
    rw [ih (i+2), ih (i+1), ih i]

theorem prepend_step (q : Nat → Bool) (e : Bool) (t : Nat) :
    rail (prepend e q) (t+1) 0 =
      rule (rail q t 1) (rail q t 0) (rail (prepend e q) t 0) := by
  rw [rail, prepend_rest q e t 1, prepend_rest q e t 0]

theorem flip_visible (q : Nat → Bool) (t : Nat) :
    (rail (prepend true q) t 0 ≠ rail (prepend false q) t 0) ↔
    ∀ s, s<t → rail q s 0=false := by
  induction t with
  | zero => simp [rail, prepend]
  | succ t ih =>
    rw [prepend_step, prepend_step]
    have local_law (a b u v : Bool) : rule a b u ≠ rule a b v ↔ b=false ∧ u≠v := by
      cases a <;> cases b <;> cases u <;> cases v <;> decide
    rw [local_law, ih]
    exact ⟨fun ⟨last,early⟩ s hs => if eq : s=t then eq ▸ last else early s (by omega),
      fun all => ⟨all t (by omega), fun s hs => all s (by omega)⟩⟩

/-- Over the common denominator 3^(n+1), add the n-th signed term 2^n/3^(n+1). -/
def numerator (positive : Nat → Bool) : Nat → Int
  | 0 => if positive 0 then 1 else -1
  | n+1 => 3 * numerator positive n +
      (if positive (n+1) then (2:Int)^(n+1) else -((2:Int)^(n+1)))

private theorem two_power_mod_three (n : Nat) :
    (2:Int)^n%3=1 ∨ (2:Int)^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem denominator_keeps_three (positive : Nat → Bool) (n : Nat) :
    ¬(3 : Int) ∣ numerator positive n := by
  rw [Int.dvd_iff_emod_eq_zero]
  cases n with
  | zero => simp only [numerator]; split <;> decide
  | succ n =>
    have := two_power_mod_three (n+1)
    simp only [numerator]
    split <;> omega

end WestRails
