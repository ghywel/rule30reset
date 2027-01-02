import Ruliology.CellularAutomata.Rule30RingEdges
import Ruliology.CellularAutomata.Rule30FiniteRightSide

section RingEdges
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30RingEdges Ruliology.CellularAutomata.Rule30WestwardChains
open Ruliology.CellularAutomata.Rule30Realization
#print axioms edge
#print axioms edge_of_ring
#print axioms alone_or_edge
#print axioms column_iff
#print axioms clock
#print axioms unbounded
-- a prime period: the row of the 11-tick clock returns after 11 ticks and not sooner
example : ∃ e y : Rule30Settling.Row, evol e 11 = e ∧ (∀ k, 0 < k → k < 11 → evol e k ≠ e) ∧ Edit e y ∧ (∀ t, evol y t 0 = decide (t % 11 ≠ 10)) := by
  obtain ⟨e, y, n, hn, pe, ret, share, edit, col, west⟩ := clock (P := 11) (by decide)
  refine ⟨e, y, ret, fun k hk lt h => share k h ?_, edit, col⟩
  have : ∀ k, k < 11 → 0 < k → Nat.gcd k 11 = 1 := by decide
  exact this k lt hk
-- the 10-tick clock: the chain repeats with 155 columns from the first column on, and not with its proper divisors 5 and 31
example : ∀ r, r < 10 → (table (1 + 155)).1.getD r false = (table 1).1.getD r false ∧ (table (2 + 155)).1.getD r false = (table 2).1.getD r false := by
  decide +kernel
example : ¬ ∀ r, r < 10 → (table (1 + 31)).1.getD r false = (table 1).1.getD r false := by decide +kernel
example : ¬ ∀ r, r < 10 → (table (1 + 5)).1.getD r false = (table 1).1.getD r false := by decide +kernel
-- control: an edit is never empty
example (e : Rule30Settling.Row) : ¬ Edit e e := fun h => h.1 rfl
end RingEdges

section FiniteRightSide
open Ruliology.CellularAutomata Rule30Jen Rule30DrivenLeft Rule30FiniteRightSide

-- A ring of three cells hung on the half-line: cell 1 reads the last cell of the half-line, the ring closes 3 -> 1.
-- Everything exists together: the half-line and the ring run from one black cell.
namespace Check
def x30 (a b c : Bool) : Bool := xor a (b || c)
/-- the joint run: cells `p < 0`, and three ring cells -/
def ringStep (v : BitVec 3) (e : Bool) : BitVec 3 :=
  (if x30 e (v.getLsbD 0) (v.getLsbD 1) then 1#3 else 0#3) ||| (if x30 (v.getLsbD 0) (v.getLsbD 1) (v.getLsbD 2) then 2#3 else 0#3) |||
  (if x30 (v.getLsbD 1) (v.getLsbD 2) (v.getLsbD 0) then 4#3 else 0#3)
def ringOut (v : BitVec 3) : Bool := v.getLsbD 0
def start (p : Int) : Bool := decide (p = -1)
/-- rows are functions; the machine's state is carried along -/
def joint : Nat → (Int → Bool) × BitVec 3
  | 0 => (start, 0#3)
  | t + 1 => let r := joint t
    (fun p => x30 (r.1 (p - 1)) (r.1 p) (if p = -1 then ringOut r.2 else r.1 (p + 1)), ringStep r.2 (r.1 (-1)))
theorem joint_eq (t : Nat) : ∀ p : Int, p < 0 → L (fun t => ringOut (joint t).2) start t p = (joint t).1 p := by
  induction t with
  | zero => intro p hp; rw [L_zero hp]; rfl
  | succ t ih =>
    intro p hp
    rw [L_succ hp, ih _ (by omega), ih p hp]
    show rule _ _ _ = x30 _ _ _
    by_cases h : p = -1
    · subst h; rw [show (-1 : Int) + 1 = 0 by omega, L_col0]; rfl
    · rw [ih (p + 1) (by omega)]; simp only [h, ite_false]; rfl
/-- So for this ring no column of the half-line repeats. -/
example (j : Int) (hj : j < 0) : ¬ EventuallyPeriodic fun t => (joint t).1 j := by
  have := cells_no_periodic_column (W := 3) (M := 1) (s := start) (step := ringStep) (out := ringOut) (q := fun t => (joint t).2)
    (c := fun t => ringOut (joint t).2) (fun p hp => by simp [start]; omega)
    (fun t => by rw [joint_eq t (-1) (by omega)]; rfl) (fun _ => rfl) (Or.inl ⟨-1, by omega, by simp [start]⟩) hj
  intro h; apply this
  obtain ⟨T, P, hP, h⟩ := h
  exact ⟨T, P, hP, fun t ht => by show L _ _ _ _ = L _ _ _ _; rw [joint_eq _ _ hj, joint_eq _ _ hj]; exact h t ht⟩
/-- The bound with the clock: a window of `b` ticks with a white cell needs at least `(b + 2 - m) / 2` states. -/
example (b m : Nat) (c : Nat → Bool) (s : Int → Bool) (hm : 0 < m) (h0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (h1 : s (-(m : Int)) = true) (hw : ∀ t, L c s t (-1) = false) (S : Type) (step : S → Bool → S) (out : S → Bool) (q : Nat → S)
    (hr : Runs step out c s q 0 b) (l : List S) (hl : ∀ t, 0 ≤ t → t ≤ b → q t ∈ l) : b + 2 ≤ 2 * l.length + m := by
  have := states_bound hr (P := 1) (by decide) hm h0 h1 l hl (fun t _ _ => by rw [hw, hw]); omega
end Check
#print axioms no_periodic_column
#print axioms states_bound
#print axioms clock
#print axioms cells_no_periodic_column
#print axioms cells_bound
#print axioms not_periodic_of_slow_memory
#print axioms news
-- The single seed: if its centre had period 2 from tick `a` on, then a black cell 4 would stand beside a white cell 3 at least once among the ticks a, …, 2 a + 32.
example (a : Nat) (hper : ∀ t, a ≤ t → cell (t + 2) 0 = cell t 0) :
    ∃ t, a ≤ t ∧ t ≤ 2 * a + 32 ∧ cell t 3 = false ∧ cell t 4 = true := by
  obtain ⟨t, h1, h2, h3, h4⟩ := news (F := cell) (fun _ _ => rfl) (m := 0) (W := 3) (P := 2) (a := a) (b := 2 * a + 32) (by decide) (by decide)
    (fun x hx => by simp [cell]; omega) (by rfl) (fun t h _ => hper t h) (by omega) (fun _ _ => false)
  exact ⟨t, h1, h2, by simpa using h3, by simpa using h4⟩
end FiniteRightSide
