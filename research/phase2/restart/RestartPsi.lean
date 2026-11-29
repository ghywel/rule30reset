import RestartMismatch
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-! The kit's sideways row at a restart of the single seed. -/

namespace PhaseTwo.RestartMismatch
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30PeriodTwoSideways

/-- The actual east at age `T`. Its coordinate zero is ignored by the driven half-line. -/
def seedEast (T : Nat) (p : Nat) : Bool := cell T (p : Int)

/-- Gluing the kit's sideways row to the actual east gives a prescribed row. -/
theorem prescribed_glue_Psi {T : Nat} (black : cell T 0 = true) :
    Prescribed T (glue (Psi (seedEast T)) (seedEast T)) := by
  constructor
  · intro q hq
    by_cases hz : q = 0
    · subst q
      simpa [glue] using black.symm
    · simp [glue, show ¬ q < 0 by omega, hz, seedEast, Int.toNat_of_nonneg hq]
  · intro j
    rw [evol_glue _ _ (Psi_inX _) (Psi_free _) j 0, gluedRun_zero]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Rule30PeriodTwoCoupled.altCol, alt, h]

/-- Every prescribed row reads the kit's `Psi` at every positive western depth. -/
theorem prescribed_at_depth {T : Nat} {P : Int → Bool} (h : Prescribed T P)
    (d : Nat) (hd : 0 < d) : P (-(d:Int)) = Psi (seedEast T) d := by
  have black : cell T 0 = true := (h.1 0 (by omega)).symm.trans (h.2 0)
  rw [prescribed_unique h (prescribed_glue_Psi black)]
  unfold glue
  rw [ite_eq_left (show -(d:Int) < 0 by omega)]
  simp

/-- An exact singleton criterion in terms of the existing kit function alone. -/
theorem no_period_two_iff_cofinal_Psi :
    (¬ ∃ T0, ∀ t, T0 ≤ t → cell (t+2) 0 = cell t 0) ↔
    ∀ B, ∃ T, B ≤ T ∧ cell T 0 = true ∧
      ∃ d : Nat, 0 < d ∧ Psi (seedEast T) d ≠ cell T (-(d:Int)) := by
  rw [no_period_two_iff_cofinal_mismatch]
  constructor
  · intro often B
    obtain ⟨T, hT, black, h⟩ := often B
    have pres := prescribed_glue_Psi black
    obtain ⟨d, hd, hdiff⟩ := h _ pres
    exact ⟨T, hT, black, d, hd, (prescribed_at_depth pres d hd) ▸ hdiff⟩
  · intro often B
    obtain ⟨T, hT, black, d, hd, hdiff⟩ := often B
    refine ⟨T, hT, black, fun P pres => ⟨d, hd, ?_⟩⟩
    rwa [prescribed_at_depth pres d hd]

/-- At a restart with a periodic driven gate, the prescribed west and actual west
disagree arbitrarily far beyond the support. Earlier disagreements may occur. -/
theorem mismatch_beyond_of_periodic_gate {T : Nat}
    (periodic : EventuallyPeriodic (u (seedEast T))) (B : Nat) :
    ∃ d : Nat, max T B < d ∧ Psi (seedEast T) d ≠ cell T (-(d:Int)) := by
  apply Classical.byContradiction
  intro none
  apply not_finSupp_Psi_of_eventuallyPeriodic (seedEast T) periodic
  refine ⟨max T B, fun d hd => ?_⟩
  have eq : Psi (seedEast T) d = cell T (-(d:Int)) :=
    Classical.byContradiction fun ne => none ⟨d, hd, ne⟩
  exact eq.trans (Rule30ZeroBoundary.leftRow_fin T d (by omega))

/-- It suffices for the actual eastern halves at cofinally many black ages to
have eventually periodic gates when driven by the proposed alternating centre. -/
theorem no_period_two_of_cofinal_periodic_gate
    (often : ∀ B, ∃ T, B ≤ T ∧ cell T 0 = true ∧ EventuallyPeriodic (u (seedEast T))) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → cell (t+2) 0 = cell t 0 := by
  apply no_period_two_iff_cofinal_Psi.mpr
  intro B
  obtain ⟨T, hT, black, periodic⟩ := often B
  obtain ⟨d, hd, hdiff⟩ := mismatch_beyond_of_periodic_gate periodic B
  exact ⟨T, hT, black, d, by omega, hdiff⟩

open Rule30PeriodTwoCoupled (etherLeft etherLeft3_eq_Theta)
open Rule30ZeroBoundary (Theta_dep zrow_zero_of_pos)

/-- A finite gate segment fixes one spatial bit. For the phase with first
sample white, the prescribed west is black except at depths 2 modulo 7. -/
theorem Psi_of_alternating_gate_prefix (R : Nat → Bool) {d : Nat} (hd : 0 < d)
    (gate : ∀ s, 2*s+2 ≤ d → u R s = (s % 2 == 1)) :
    Psi R d = decide (d % 7 ≠ 2) := by
  have agree := Theta_dep (fun s => !u R s) (fun s => s % 2 == 0) d (by
    intro s hs
    rw [gate s hs]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h])
  unfold Psi
  rw [agree, ← etherLeft3_eq_Theta, zrow_zero_of_pos _ hd, etherLeft, ite_eq_right (by omega)]
  obtain ⟨r, hr, eq⟩ : ∃ r : Fin 7, r.val = d % 7 ∧ (3+6*d)%7 = (3+6*r.val)%7 :=
    ⟨⟨d % 7, by omega⟩, rfl, by
      change (3+6*d)%7 = (3+6*(d%7))%7
      simp [Nat.add_mod, Nat.mul_mod]⟩
  unfold Rule30Ether.ether
  rw [eq, ← hr]
  have table : ∀ r : Fin 7,
      (Rule30Ether.etherTable.getD ((3+6*r.val)%7) []).getD (3%4) false = decide (r.val ≠ 2) := by decide
  exact table r

/-- If a western finite prefix already differs from the prescribed row,
the actual centre has left the proposed clock at some positive offset within it. -/
theorem break_by_depth {T d : Nat} (black : cell T 0 = true) (hd : 0 < d)
    (diff : Psi (seedEast T) d ≠ cell T (-(d:Int))) :
    ∃ j, 0 < j ∧ j ≤ d ∧ cell (T+j) 0 ≠ alt j := by
  have pres := prescribed_glue_Psi black
  obtain eq | ⟨j, hj, _, earlier, _, br⟩ := prescribed_eq_or_break pres
  · exact (diff ((prescribed_at_depth pres d hd).symm.trans (eq _))).elim
  · refine ⟨j, hj, ?_, ?_⟩
    · apply Nat.le_of_not_gt
      intro h
      exact diff ((prescribed_at_depth pres d hd).symm.trans (earlier d h))
    · rw [br]
      cases alt j <;> decide

/-- This gate test requires only the first floor((T+2)/2) white samples.
A west of support at most T is white at T+1 and T+2, while this gate
forces a black cell at one of those depths. -/
theorem break_by_width_add_two_of_alternating_gate {T : Nat} (black : cell T 0 = true)
    (gate : ∀ s, 2*s+2 ≤ T+2 → u (seedEast T) s = (s % 2 == 1)) :
    ∃ j, 0 < j ∧ j ≤ T+2 ∧ cell (T+j) 0 ≠ alt j := by
  obtain ⟨d, hd, hu, hc⟩ : ∃ d : Nat, T < d ∧ d ≤ T+2 ∧ d % 7 ≠ 2 := by
    by_cases h : (T+1)%7 = 2
    · exact ⟨T+2, by omega, by omega, by omega⟩
    · exact ⟨T+1, by omega, by omega, h⟩
  have west := Rule30ZeroBoundary.leftRow_fin T d hd
  change cell T (-(d:Int)) = false at west
  obtain ⟨j, hj, hle, br⟩ := break_by_depth black (d := d) (by omega) (by
    rw [Psi_of_alternating_gate_prefix _ (by omega) (fun s hs => gate s (by omega)), west]
    simp [hc])
  exact ⟨j, hj, by omega, br⟩

/-- The gate condition holds at age one, and its first break has offset three. -/
theorem age_one_attains_width_add_two :
    cell 1 0 = true ∧
    (∀ s, 2*s+2 ≤ 1+2 → u (seedEast 1) s = (s % 2 == 1)) ∧
    (∀ j, j < 3 → cell (1+j) 0 = alt j) ∧ cell (1+3) 0 ≠ alt 3 := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro s hs
    obtain rfl : s = 0 := by omega
    decide
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

end PhaseTwo.RestartMismatch
