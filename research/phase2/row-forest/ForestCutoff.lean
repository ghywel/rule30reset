import ForestCarrier

namespace M269.Carrier

open Ruliology.CellularAutomata Rule30RowForest Rule30CompletePacket
open RowForest.Clock RowForest.PacketBridge

/-- The endpoint convention includes the earlier clearance and excludes the later one. -/
def carries (m t : Nat) : Prop := clearance (m-1) ≤ t ∧ t < clearance m

theorem clearance_mono {i j : Nat} (h : i≤j) : clearance i ≤ clearance j := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero h; subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; exact Nat.le_refl _
    · apply Nat.le_trans (ih (by omega))
      unfold clearance
      rw [cut_eq_waits,cut_eq_waits]
      exact adjacent_order singletonWheel j (j+1)

/-- These intervals cover all times. Empty roots create no ambiguity. -/
theorem every_tick_has_root (t : Nat) : ∃ m, carries m t := by
  have aux (n : Nat) (past : t < clearance n) : ∃ m, carries m t := by
    induction n with
    | zero => have : clearance 0 = 0 := rfl; omega
    | succ n ih =>
      by_cases h : t < clearance n
      · exact ih h
      · exact ⟨n+1, (show clearance n ≤ t by omega), past⟩
  apply aux (t+1)
  unfold clearance
  rw [cut_eq_waits]
  omega

theorem root_unique {m n t : Nat} (a : carries m t) (b : carries n t) : m=n := by
  unfold carries at a b
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := clearance_mono (show m ≤ n-1 by omega); omega
  · exact h
  · have := clearance_mono (show n ≤ m-1 by omega); omega

/-- Earlier work eliminates the other fifteen phases modulo sixteen. -/
private theorem must_be_one_mod_sixteen {m t : Nat} (late : 1040 ≤ m) (carried : carries m t) :
    m%16=1 := by
  let j := (m+15)%16
  let s := m-j
  apply Classical.byContradiction
  intro wrong
  have h0 : j>0 := by dsimp [j]; omega
  have h1 : j≤15 := by dsimp [j]; omega
  have hs : 1025≤s := by dsimp [s]; omega
  have phase : s%16=1 := by dsimp [s,j]; omega
  have before := fifteen_empty s hs phase (j-1) (by omega)
  have after := fifteen_empty s hs phase j h1
  rw [show s+(j-1)=m-1 by dsimp [s]; omega] at before
  rw [show s+j=m by dsimp [s]; omega] at after
  unfold carries at carried
  omega

theorem late_root_phase {m t : Nat} (late : 92353 ≤ m) (carried : carries m t) :
    m%32 = 17 := by
  have := must_be_one_mod_sixteen (by omega) carried
  apply Classical.byContradiction
  intro other
  have e := late_empty late (show m%32 = 1 by omega)
  unfold carries at carried
  omega

/-- The finite boundary check needed for the sharp root and tick cutoffs. -/
def boundaryClears : Prop :=
  clearance (91809-1) = 130265 ∧ clearance 91809 = 130370 ∧
  ∀ m, 91809 < m → m < 92353 → m%32 = 1 → clearance (m-1) = clearance m

theorem last_exception (boundary : boundaryClears) :
    (∀ t, carries 91809 t ↔ 130265 ≤ t ∧ t < 130370) ∧
    (∀ m t, 91809 < m → carries m t → m%32=17) ∧
    (∀ m t, 130370 ≤ t → carries m t → m%32=17) := by
  obtain ⟨older,last,finite⟩ := boundary
  have tail {m t : Nat} (past : 91809 < m) (hc : carries m t) : m%32=17 := by
    by_cases large : 92353 ≤ m
    · exact late_root_phase large hc
    have := must_be_one_mod_sixteen (by omega) hc
    apply Classical.byContradiction
    intro wrong
    have e := finite m past (by omega) (by omega)
    unfold carries at hc; omega
  refine ⟨fun t => by simp only [carries,older,last], fun _ _ h c => tail h c, ?_⟩
  intro m t late hc
  apply tail _ hc
  apply Classical.byContradiction
  intro small
  have := clearance_mono (show m ≤ 91809 by omega)
  unfold carries at hc; omega

end M269.Carrier
