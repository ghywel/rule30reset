import RestartMismatch

/-! At a black restart the prescribed west begins with two explicit bits. A first
difference at one of those two sites, at arbitrarily late restarts, is equivalent
to excluding period two. The restart can be translated forward by an even number
of ticks from a longer mismatch. -/

namespace PhaseTwo.ShallowRestart

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open PhaseTwo.RestartMismatch

/-- The actual row disagrees with the prescribed west at depth one or two. -/
def RowWitness (T : Nat) : Prop :=
  cell T (-1) = false ∨ cell T (-2) = (cell T 1 || cell T 2)

private theorem bits (a b c e f : Bool)
    (black : c = true) (white : rule b c e = false)
    (next : rule (rule a b c) (rule b c e) (rule c e f) = true) :
    b = true ∧ a = !(e || f) := by
  revert black white next
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide

/-- Every prescribed west begins with black, then the complement of the OR of
the two nearest cells of the actual east. -/
theorem prescribed_prefix {T : Nat} {P : Int → Bool} (h : Prescribed T P) :
    P (-1) = true ∧ P (-2) = !(cell T 1 || cell T 2) := by
  have black : P 0 = true := h.2 0
  have white : rule (P (-1)) (P 0) (P 1) = false := h.2 1
  have next : rule (rule (P (-2)) (P (-1)) (P 0)) (rule (P (-1)) (P 0) (P 1))
    (rule (P 0) (P 1) (P 2)) = true := h.2 2
  simpa only [h.1 1 (by decide), h.1 2 (by decide)] using bits _ _ _ _ _ black white next

/-- Exactly which spatial observation gives the first mismatch at one or two. -/
theorem shallow_iff_row {T : Nat} {P : Int → Bool} (h : Prescribed T P) :
    ((P (-1) ≠ cell T (-1)) ∨
     (P (-1) = cell T (-1) ∧ P (-2) ≠ cell T (-2))) ↔ RowWitness T := by
  obtain ⟨west, second⟩ := prescribed_prefix h
  rw [west, second]
  unfold RowWitness
  cases cell T (-1) <;> cases cell T (-2) <;> cases (cell T 1 || cell T 2) <;> decide

private theorem temporal_bits (a b c e f : Bool) (black : c = true) :
    (b = false ∨ a = (e || f)) ↔
      (rule b c e = true ∨ rule (rule a b c) (rule b c e) (rule c e f) = false) := by
  revert black
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide

/-- At a black restart this test catches exactly the temporal prefixes 11 and 100. -/
theorem row_iff_break {T : Nat} (black : cell T 0 = true) :
    RowWitness T ↔ cell (T+1) 0 = true ∨ cell (T+2) 0 = false :=
  temporal_bits (cell T (-2)) (cell T (-1)) (cell T 0) (cell T 1) (cell T 2) black

/-- Advance by even ticks to the last black phase before a first break. -/
theorem shallow_before_break {T d : Nat} (pos : 0 < d)
    (before : ∀ j, j < d → cell (T+j) 0 = alt j)
    (atBreak : cell (T+d) 0 = !alt d) :
    ∃ S, T ≤ S ∧ cell S 0 = true ∧ RowWitness S ∧
      ((S+1 = T+d ∧ cell (S+1) 0 = true) ∨
       (S+2 = T+d ∧ cell (S+1) 0 = false ∧ cell (S+2) 0 = false)) := by
  let j := 2*((d-1)/2)
  have even : j % 2 = 0 := by dsimp [j]; omega
  have lt : j < d := by dsimp [j]; omega
  have black : cell (T+j) 0 = true := by rw [before j lt]; simp [alt, even]
  refine ⟨T+j, by omega, black, ?_⟩
  rcases (show d = j+1 ∨ d = j+2 by dsimp [j]; omega) with eq | eq
  · have hb : cell (T+j+1) 0 = true := by
      rw [show T+j+1 = T+d by omega, atBreak]
      simp [alt, show d%2 = 1 by omega]
    exact ⟨(row_iff_break black).2 (Or.inl hb), Or.inl ⟨by omega, hb⟩⟩
  · have hw : cell (T+j+1) 0 = false := by
      rw [show T+j+1 = T+(j+1) by omega, before _ (by omega)]
      simp [alt, show (j+1)%2=1 by omega]
    have hw2 : cell (T+j+2) 0 = false := by
      rw [show T+j+2 = T+d by omega, atBreak]
      simp [alt, show d%2 = 0 by omega]
    exact ⟨(row_iff_break black).2 (Or.inr hw2), Or.inr ⟨by omega, hw, hw2⟩⟩

/-- The two western cells and two eastern cells at black restarts suffice. -/
theorem no_period_two_iff_shallow_row :
    (¬ ∃ T0, ∀ t, T0 ≤ t → cell (t+2) 0 = cell t 0) ↔
    ∀ T0, ∃ T, T0 ≤ T ∧ cell T 0 = true ∧ RowWitness T := by
  constructor
  · intro no T0
    obtain ⟨T, late, black, mismatch⟩ := no_period_two_iff_cofinal_mismatch.mp no T0
    obtain ⟨P, pres⟩ := prescribed_exists black
    rcases prescribed_eq_or_break pres with eq | ⟨d, pos, _, _, before, atBreak⟩
    · obtain ⟨d, _, different⟩ := mismatch P pres
      exact (different (eq _)).elim
    · obtain ⟨S, since, hb, witness, _⟩ := shallow_before_break pos before atBreak
      exact ⟨S, by omega, hb, witness⟩
  · intro often
    apply no_period_two_iff_cofinal_mismatch.mpr
    intro T0
    obtain ⟨T, late, black, witness⟩ := often T0
    refine ⟨T, late, black, fun P pres => ?_⟩
    rcases (shallow_iff_row pres).2 witness with one | ⟨_, two⟩
    · exact ⟨1, by decide, one⟩
    · exact ⟨2, by decide, two⟩

end PhaseTwo.ShallowRestart
