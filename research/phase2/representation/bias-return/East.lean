import SecondReading

/-!
# Bounding the ordinary digit count from the next two columns

At each tick read sites 1 and 2, named y and z. Two rows suffice for a
signed enclosure. A third row identifies the exact length-three runs.
The bounds telescope on every even prefix of the actual single seed.
-/

namespace East
open Ruliology.CellularAutomata Rule30Jen SecondReading

def y (t : Nat) := cell t 1
def z (t : Nat) := cell t 2
def odd (t : Nat) := decide (t % 2 = 1)

/-- The two-row test. Positive ticks pass exactly when the first three eastern cells are white. -/
def possible (t : Nat) := !y t && !z t && !z (t+1)

/-- The third row separates length three from lengths at least four. -/
def three (t : Nat) := possible t && xor (y (t+1)) (z (t+2))

/-- Correction for a long odd run. At tick zero the eastern run has no closing
black cell, and a correction is needed because the seed itself is black. -/
def exceptionAt (t : Nat) :=
  decide (t = 0 ∨ (3 ≤ runLen t 0 ∧ runLen t 0 % 2 = 1))

private theorem atSite {t : Nat} (ht : 0 < t) (k : Nat) (hk : k ≤ runLen t 0) :
    cell t (0 + k + 1) = decide (runLen t 0 = k) := by
  by_cases h : runLen t 0 = k
  · subst k
    rw [decide_eq_true rfl]
    exact runLen_black (by omega)
  · rw [decide_eq_false h]
    exact runLen_white (by omega)

theorem two_rows {t : Nat} (ht : 0 < t) :
    possible t = decide (3 ≤ runLen t 0) := by
  change (!cell t 1 && !cell t 2 && !rule (cell t 1) (cell t 2) (cell t 3)) = _
  have a : cell t 1 = decide (runLen t 0 = 0) := atSite ht 0 (by omega)
  by_cases h : runLen t 0 = 0
  · rw [a,decide_eq_true h, decide_eq_false (by omega)]
    rfl
  have b : cell t 2 = decide (runLen t 0 = 1) := atSite ht 1 (by omega)
  rw [a,decide_eq_false h,b]
  by_cases j : runLen t 0 = 1
  · rw [decide_eq_true j, decide_eq_false (by omega)]
    rfl
  have c : cell t 3 = decide (runLen t 0 = 2) := atSite ht 2 (by omega)
  rw [decide_eq_false j,c]
  by_cases l : runLen t 0 = 2
  · rw [decide_eq_true l, decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false l, decide_eq_true (by omega)]
    rfl

theorem three_rows {t : Nat} (ht : 0 < t) :
    three t = decide (runLen t 0 = 3) := by
  unfold three
  rw [two_rows ht]
  by_cases h : 3 ≤ runLen t 0
  · rw [decide_eq_true h]
    have a : cell t 1 = false := runLen_white (i := 0) (k := 0) (by omega)
    have b : cell t 2 = false := runLen_white (i := 0) (k := 1) (by omega)
    have c : cell t 3 = false := runLen_white (i := 0) (k := 2) (by omega)
    have d : cell t 4 = decide (runLen t 0 = 3) := atSite ht 3 (by omega)
    change (true && xor (y (t+1)) (rule (y (t+1))
      (rule (cell t 1) (cell t 2) (cell t 3)) (rule (cell t 2) (cell t 3) (cell t 4)))) = _
    rw [a,b,c,d]
    cases y (t+1) <;> cases decide (runLen t 0 = 3) <;> rfl
  · rw [decide_eq_false h,decide_eq_false (by omega)]
    rfl

private theorem change_at_one {t : Nat} (ht : 0 < t) :
    xor (y t) (y (t+1)) = xor (cell t 0) (decide (runLen t 0 = 1)) := by
  change xor (cell t 1) (rule (cell t 0) (cell t 1) (cell t 2)) = _
  have a : cell t 1 = decide (runLen t 0 = 0) := atSite ht 0 (by omega)
  by_cases h : runLen t 0 = 0
  · rw [a,decide_eq_true h,decide_eq_false (by omega)]
    cases cell t 0 <;> cases cell t 2 <;> rfl
  · have b : cell t 2 = decide (runLen t 0 = 1) := atSite ht 1 (by omega)
    rw [a,decide_eq_false h,b]
    cases cell t 0 <;> cases decide (runLen t 0 = 1) <;> rfl

/-- An exact predictor using only the change at site 1 and the rare correction. -/
theorem ordinary (t : Nat) :
    binaryDigit 0 t = xor (xor (!odd t) (xor (y t) (y (t+1)))) (exceptionAt t) := by
  by_cases ht : t = 0
  · subst t
    decide +kernel
  rw [binaryDigit_eq (by omega) (by omega), change_at_one (by omega)]
  unfold binaryReading eastDepthOdd odd exceptionAt
  cases cell t 0 <;>
    cases h : decide (((t:Int)-0-1-runLen t 0)%2=1) <;>
    cases i : decide (t%2=1) <;>
    cases j : decide (runLen t 0=1) <;>
    cases k : decide (t = 0 ∨ (3 ≤ runLen t 0 ∧ runLen t 0 % 2 = 1)) <;>
    simp at h i j k ⊢ <;> omega

/-- On even ticks the correction adds a one iff the next site-1 bit is black.
On odd ticks its sign is reversed. -/
def positive (t : Nat) := xor (odd t) (y (t+1))
def signed (plus hit : Bool) : Int := if plus then bit hit else -bit hit
def edge (t : Nat) := signed (!odd t) (y t)
def kick (t : Nat) := signed (!odd t) (y t && y (t+1))
def actual (t : Nat) := signed (positive t) (exceptionAt t)
def low (sharp : Bool) (t : Nat) : Int :=
  if positive t then bit (sharp && three t) else -bit (possible t)
def high (sharp : Bool) (t : Nat) : Int :=
  if positive t then bit (possible t) else -bit (sharp && three t)

private theorem flags (t : Nat) :
    (exceptionAt t = true → y t = false ∧ possible t = true) ∧
    (three t = true → exceptionAt t = true) := by
  by_cases h : t = 0
  · subst t
    decide +kernel
  rw [two_rows (by omega), three_rows (by omega)]
  unfold exceptionAt
  constructor
  · intro e
    simp at e
    exact ⟨runLen_white (i := 0) (k := 0) (by omega),decide_eq_true (by omega)⟩
  · intro e
    simp at e
    exact decide_eq_true (by omega)

/-- With sharp=false these bounds read only two ticks. With sharp=true
they also read site 2 on the third tick. -/
theorem enclose (sharp : Bool) (t : Nat) :
    low sharp t ≤ actual t ∧ actual t ≤ high sharp t := by
  have f := flags t
  unfold actual low high
  have table : ∀ p s a b c : Bool, (a = true → b = true) → (c = true → a = true) →
      (if p then bit (s && c) else -bit b) ≤ signed p a ∧
      signed p a ≤ (if p then bit b else -bit (s && c)) := by decide +kernel
  exact table _ _ _ _ _ (fun h => (f.1 h).2) f.2

private theorem flip (t : Nat) : (!odd (t+1)) = odd t := by
  unfold odd
  cases a : decide ((t+1)%2=1) <;> cases b : decide (t%2=1) <;> simp at a b ⊢ <;> omega

/-- The difference of consecutive edge terms will cancel in a prefix. -/
theorem step (t : Nat) :
    bit (binaryDigit 0 t) =
      bit (!odd t) + 2 * kick t + actual t + edge (t+1) - edge t := by
  rw [ordinary]
  unfold edge kick actual positive
  rw [flip]
  have table : ∀ p a b e : Bool, (e = true → a = false) →
      bit (xor (xor (!p) (xor a b)) e) =
      bit (!p) + 2 * signed (!p) (a && b) + signed (xor p b) e +
        signed p b - signed (!p) a := by decide +kernel
  exact table _ _ _ _ (fun h => ((flags t).1 h).1)

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n
def ones := total (fun t => bit (binaryDigit 0 t))

/-- All counts start at the seed and end immediately before tick 2n. -/
theorem exact_prefix (n : Nat) :
    ones (2*n) = (n : Int) + 2 * total kick (2*n) + total actual (2*n) + bit (y (2*n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    unfold ones at *
    rw [total,total,step,step]
    have a : odd (2*n) = false := decide_eq_false (by omega)
    have b : odd (2*n+1) = true := decide_eq_true (by omega)
    have c : odd (2*n+1+1) = false := decide_eq_false (by omega)
    simp only [total,edge,a,b,c]
    simp [signed,show bit true = 1 from rfl,show bit false = 0 from rfl]
    omega

theorem bounds (sharp : Bool) (n : Nat) :
    (n : Int) + 2 * total kick (2*n) + total (low sharp) (2*n) + bit (y (2*n)) ≤ ones (2*n) ∧
    ones (2*n) ≤ (n : Int) + 2 * total kick (2*n) + total (high sharp) (2*n) + bit (y (2*n)) := by
  have h (m : Nat) :
      total (low sharp) m ≤ total actual m ∧ total actual m ≤ total (high sharp) m := by
    induction m with
    | zero => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | succ m ih =>
      have := enclose sharp m
      simp only [total]
      omega
  rw [exact_prefix]
  have := h (2*n)
  omega

/-- An additive inward margin at both two-fifths and three-fifths.
Taking a margin proportional to n makes this a subsequence criterion. -/
theorem interior (sharp : Bool) (n margin : Nat)
    (lo : (margin : Int) - n ≤
      5 * (2 * total kick (2*n) + total (low sharp) (2*n) + bit (y (2*n))))
    (hi : 5 * (2 * total kick (2*n) + total (high sharp) (2*n) + bit (y (2*n))) ≤
      (n : Int) - margin) :
    4 * (n : Int) + margin ≤ 5 * ones (2*n) ∧ 5 * ones (2*n) + margin ≤ 6 * (n : Int) := by
  have := bounds sharp n
  omega

end East
