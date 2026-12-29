module
public import Ruliology.CellularAutomata.Rule30Prize

/-! A false history at a clamped white wall, with all times quantified.
    Position j runs east from the moving west edge. The parent at the
    same physical position as child j has index j - 1. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Wall
open Rule30Jen

def phase (t : Nat) := decide (t % 2 = 1)

def tile (p : Bool) (j : Nat) : Bool :=
  if j < 44 then Nat.testBit (if p then 45788341463379 else 32157648703163) j
  else decide (j % 2 = if p then 1 else 0)

def row (t j : Nat) : Bool := if j < 47+t then tile (phase t) j else false

def pad (x : Nat → Bool) (j : Nat) := if j = 0 then false else x (j-1)

def advance (x : Nat → Bool) (j : Nat) :=
  rule (pad (pad x) j) (pad x j) (x j)

def int (b : Bool) : Int := if b then 1 else 0

def err (p : Bool) (j : Nat) := int (tile (!p) j) - int (advance (tile p) j)

def clean (p : Bool) (j : Nat) : Bool :=
  (pad (tile p) j || decide (tile (!p) j = advance (tile p) j)) &&
    !(pad (tile p) j && tile (!p) j && tile p j && tile (!p) (j+1))

theorem boundary (t : Nat) : row t 0 = true ∧ row t (46+t) = true ∧
    ∀ j, 47+t ≤ j → row t j = false := by
  constructor
  · have a : 0 < 47+t := by omega
    simp only [row, ite_eq_left a]
    cases phase t <;> decide
  constructor
  · have a : 46+t < 47+t := by omega
    have b : ¬ 46+t < 44 := by omega
    simp only [row, tile, ite_eq_left a, ite_eq_right b, decide_eq_true_eq]
    unfold phase
    split <;> simp_all <;> omega
  intro j hj
  simp [row, Nat.not_lt.mpr hj]

theorem cut (t j : Nat) (hj : j ≤ 47+t) : row t j = tile (phase t) j := by
  unfold row
  split
  · rfl
  · have he : j = 47+t := by omega
    subst j
    have b : ¬ 47+t < 44 := by omega
    simp only [tile, ite_eq_right b, eq_comm (a := false), decide_eq_false_iff_not]
    unfold phase
    split <;> simp_all <;> omega

theorem atStep (t j : Nat) (hj : j < 48+t) :
    row (t+1) j = tile (!(phase t)) j ∧
    advance (row t) j = advance (tile (phase t)) j ∧
    pad (row t) j = pad (tile (phase t)) j := by
  have a : phase (t+1) = !(phase t) := by
    unfold phase
    cases ht : decide (t % 2 = 1) <;> simp_all <;> omega
  rw [cut (t+1) j (by omega), a]
  have r := cut t j (by omega)
  have s := cut t (j-1) (by omega)
  have u := cut t (j-1-1) (by omega)
  simp only [advance, pad, r, s, u, and_self]

theorem beyond (p : Bool) (j : Nat) (hj : 46 ≤ j) :
    err p j = 0 ∧ clean p j = true := by
  have a : ¬ j = 0 := by omega
  have b : ¬ j-1 = 0 := by omega
  have c : ¬ j < 44 := by omega
  have d : ¬ j-1 < 44 := by omega
  have e : ¬ j-1-1 < 44 := by omega
  have f : ¬ j+1 < 44 := by omega
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
  · have g : (j-1)%2 = 1 := by omega
    have i : (j-1-1)%2 = 0 := by omega
    have k : (j+1)%2 = 1 := by omega
    cases p <;> simp [err, clean, advance, pad, tile, rule, a,b,c,d,e,f,g,h,i,k]
  · have g : (j-1)%2 = 0 := by omega
    have i : (j-1-1)%2 = 1 := by omega
    have k : (j+1)%2 = 0 := by omega
    cases p <;> simp [err, clean, advance, pad, tile, rule, a,b,c,d,e,f,g,h,i,k]

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem finite : ∀ p : Bool, ∀ j : Fin 46, clean p j = true := by decide +kernel

theorem events (t j : Nat) (hj : j < 48+t) :
    (pad (row t) j = false → row (t+1) j = advance (row t) j) ∧
    (j+1 < 48+t → ¬ (pad (row t) j = true ∧ row (t+1) j = true ∧
      row t j = true ∧ row (t+1) (j+1) = true)) := by
  have b : clean (phase t) j = true := by
    by_cases h : j < 46
    · exact finite _ ⟨j,h⟩
    · exact (beyond _ _ (by omega)).2
  simp only [clean, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff] at b
  obtain ⟨g,h,k⟩ := atStep t j hj
  rw [g,h,k,cut t j (by omega)]
  constructor
  · intro u
    exact b.1.resolve_left (by simp [u])
  intro a
  rw [(atStep t (j+1) a).1]
  intro bad
  simp [bad.1,bad.2.1,bad.2.2.1,bad.2.2.2] at b

def sum (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum v n + v n

def balance (p : Bool) (w : Nat → Int) (n : Nat) := sum (fun j => err p j * w j) n

def cls (r : Fin 6) (j : Nat) : Int := if j%6 = r.val then 1 else 0

theorem checked : ∀ p : Bool, balance p Int.ofNat 46 = 0 ∧
    (∀ r : Fin 6, balance p (cls r) 46 = 0) ∧
    (err p 6 ≠ 0 ∨ err p 12 ≠ 0) := by decide +kernel

theorem extend (p : Bool) (w : Nat → Int) (b : balance p w 46 = 0)
    (n : Nat) (h : 46 ≤ n) : balance p w n = 0 := by
  induction h with
  | refl => exact b
  | @step n hn ih =>
    unfold balance at *
    rw [sum, (beyond p n hn).1, Int.zero_mul, Int.add_zero, ih]

def residual (t j : Nat) := int (row (t+1) j) - int (advance (row t) j)
def check (t : Nat) (w : Nat → Int) := sum (fun j => residual t j * w j) (48+t)

theorem actual (t : Nat) (w : Nat → Int) : check t w = balance (phase t) w (48+t) := by
  suffices h : ∀ n, n ≤ 48+t →
      sum (fun j => residual t j * w j) n = balance (phase t) w n from h _ (by omega)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have ht := atStep t n (by omega)
    have hh := ih (by omega)
    unfold balance at *
    simp only [sum, hh]
    simp only [residual, err, ht.1, ht.2.1]

theorem every (t : Nat) : check t Int.ofNat = 0 ∧
    (∀ r : Fin 6, check t (cls r) = 0) ∧
    (residual t 6 ≠ 0 ∨ residual t 12 ≠ 0) := by
  obtain ⟨b,c,d⟩ := checked (phase t)
  refine ⟨(actual t _).trans (extend _ _ b _ (by omega)), ?_, ?_⟩
  · intro r
    exact (actual t _).trans (extend _ _ (c r) _ (by omega))
  · have h := atStep t 6 (by omega)
    have k := atStep t 12 (by omega)
    simpa only [residual, err, h.1, h.2.1, k.1, k.2.1] using d

end Ruliology.CellularAutomata.Rule30Wall
