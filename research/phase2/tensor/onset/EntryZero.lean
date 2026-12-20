module
public import EntryStreams
public import Ruliology.CellularAutomata.Rule30CenterRuns

/-!
# Runs in the first channel

Three consecutive zeros force the centre to hold at the first tick.
Five consecutive ones can occur, but six cannot, on any Rule 30 row.
Consequently both readings recur with an explicit bound on the seed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EntryZero
open Rule30Jen Rule30Realization Rule30EntryStreams

private def val (c u v e : Bool) := c ^^ u ^^ (e && v)

private theorem valAux (d w c e f : Bool) :
    let u := rule w c e
    let v := rule (rule d w c) u (rule c e f)
    (if e then d else w) = val c u v e := by
  cases d <;> cases w <;> cases c <;> cases e <;> cases f <;> rfl

private theorem form (x : Row) (t : Nat) :
    reading false (evol x t) = val (evol x t 0) (evol x (t+1) 0) (evol x (t+2) 0)
      (evol x t 1) := by
  simp only [reading,Bool.xor_false]
  exact valAux (evol x t (-2)) (evol x t (-1)) (evol x t 0) (evol x t 1) (evol x t 2)

private theorem zeroAux (c u v w z e f g : Bool) :
    (e = true → f = (!c)) → (f = true → g = (!u)) →
    val c u v e = false → val u v w f = false → val v w z g = false → c = u := by
  cases c <;> cases u <;> cases v <;> cases w <;> cases z <;> cases e <;>
    cases f <;> cases g <;> decide

private theorem pin (x : Row) (t : Nat) (h : evol x t 1 = true) :
    evol x (t+1) 1 = (!evol x t 0) := by
  change rule (evol x t 0) (evol x t 1) (evol x t 2) = _
  rw [h]
  cases evol x t 0 <;> rfl

theorem three (x : Row) (t : Nat)
    (a : reading false (evol x t) = false)
    (b : reading false (evol x (t+1)) = false)
    (c : reading false (evol x (t+2)) = false) :
    evol x t 0 = evol x (t+1) 0 := by
  rw [form] at a b c
  exact zeroAux _ _ _ _ _ _ _ _ (pin x t) (pin x (t+1)) a b c

private def rank (c e f u : Bool) : Nat :=
  [0,4,3,1,0,3,3,1,5,0,2,1,2,0,2,1].getD
    (c.toNat+2*e.toNat+4*f.toNat+8*u.toNat) 0

private theorem bound (c e f u : Bool) : rank c e f u ≤ 5 := by
  cases c <;> cases e <;> cases f <;> cases u <;> decide

private theorem decrease (c e f u g v : Bool) (h : val c u v e = true) :
    rank u (rule c e f) (rule e f g) v < rank c e f u := by
  revert h
  cases c <;> cases e <;> cases f <;> cases u <;> cases g <;> cases v <;> decide

private def score (x : Row) (t : Nat) :=
  rank (evol x t 0) (evol x t 1) (evol x t 2) (evol x (t+1) 0)

private theorem drops (x : Row) (t : Nat) (h : reading false (evol x t) = true) :
    score x (t+1) < score x t := by
  rw [form] at h
  exact decrease _ _ (evol x t 2) _ (evol x t 3) _ h

theorem six (x : Row) (t : Nat) :
    ∃ i < 6, reading false (evol x (t+i)) = false := by
  apply Classical.byContradiction
  intro no
  have step (i : Nat) (hi : i < 6) : score x (t+i+1) < score x (t+i) := by
    apply drops
    cases h : reading false (evol x (t+i))
    · exact False.elim (no ⟨i,hi,h⟩)
    rfl
  have g : score x t ≤ 5 := bound _ _ _ _
  have m (i : Nat) (hi : i ≤ 6) : score x (t+i)+i ≤ 5 := by
    induction i with
    | zero => exact g
    | succ i ih =>
      have lt := step i hi
      rw [Nat.add_assoc] at lt
      have := ih (by omega)
      omega
  have := m 6 (by decide)
  omega

theorem five : ∃ x : Row, ∀ i < 5, reading false (evol x i) = true := by
  refine ⟨fun j => decide (j = -5 ∨ j = -4 ∨ j = -3 ∨ j = -1),?_⟩
  intro i hi
  have dis : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases dis with a|a|a|a|a <;> subst i <;> rfl

private theorem fromCell (t : Nat) : evol seed t = cell t := by
  induction t with
  | zero => rfl
  | succ t ih => funext j; rw [evol, ih]; rfl

/-- Both colours occur in the first channel inside [s,2s+1] for s≥4. -/
theorem both {s : Nat} (hs : 4 ≤ s) (b : Bool) :
    ∃ t, s ≤ t ∧ t ≤ 2*s+1 ∧ channel false t = b := by
  cases b with
  | false =>
    obtain ⟨i,hi,h⟩ := six seed s
    rw [fromCell] at h
    exact ⟨s+i,by omega,by omega,h⟩
  | true =>
    apply Classical.byContradiction
    intro no
    have z (i : Nat) (hi : i ≤ s+1) : reading false (evol seed (s+i)) = false := by
      rw [fromCell]
      change channel false (s+i) = false
      cases h : channel false (s+i)
      · rfl
      exact False.elim (no ⟨s+i,by omega,by omega,h⟩)
    have hold (i : Nat) (hi : i < s+1) : cell (s+i) 0 = cell s 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have h := three seed (s+i) (z i (by omega)) (z (i+1) (by omega)) (z (i+2) (by omega))
        rw [fromCell,fromCell] at h
        exact h.symm.trans (ih (by omega))
    cases h : cell s 0
    · have k := Rule30CenterRuns.white_run_le' s (s+1) (by omega)
        (fun i hi => (hold i hi).trans h)
      omega
    · have k := Rule30CenterRuns.black_run_le s (s+1) (by omega)
        (fun i hi => (hold i hi).trans h)
      omega

end Ruliology.CellularAutomata.Rule30EntryZero
