module
public import FiniteGap
public import EntryResidual

/-! A compulsory occurrence at +1 closes the old test backwards. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ResetWindow
open Rule30Jen Rule30GapFive Rule30EntryResidual

theorem reset {s j : Nat} {a : Nat → Bool} (le : s ≤ j)
    (hit : Triple false true false j)
    (passes : ∀ i, s ≤ i → i ≤ j+2 → Pass a i) :
    cell s 0 = a s := by
  apply Classical.byContradiction
  intro bad
  have h := obstruction le passes bad hit.2.1 hit.2.2
  have e := h.2.2.1
  rw [hit.1] at e
  contradiction

theorem inside {s : Nat} (r : Reads s) : Triple false true false (s+5) := by
  have h (i : Nat) (hi : i < 16) : some (cell (s+i) 1) = marker[i]? := by
    unfold Reads at r
    rw [← r,List.getElem?_map,List.getElem?_range hi]
    rfl
  exact ⟨Option.some.inj (h 5 (by decide)),Option.some.inj (h 6 (by decide)),
    Option.some.inj (h 7 (by decide))⟩

/-- Any wrong trial passing this far forces a double at the centre.
No periodicity or excluded word is assumed for the trial. -/
theorem double_of_wrong {s : Nat} {a : Nat → Bool} (wrong : cell s 0 ≠ a s)
    (passes : ∀ i, s ≤ i → i < 2*s+176 → Pass a i) :
    ∃ t, s ≤ t ∧ t+1 < 2*s+184 ∧ cell (t+1) 0 = cell t 0 := by
  rcases alternative s with double | ⟨r,l,u,h⟩
  · exact double
  exact False.elim (wrong (reset (by omega) (inside h) (fun i j k => passes i j (by omega))))

/-- If the actual centre eventually alternates, the original one-row
test is exact for every trial, even across the transient. -/
theorem exact_of_alt {s T : Nat} {a : Nat → Bool} (alt : Rule30PeriodTwoWidth13.AltFrom T)
    (passes : ∀ i, s ≤ i → Pass a i) : ∀ i, s ≤ i → cell i 0 = a i := by
  intro i hi
  obtain ⟨b,_,all⟩ := triples_deadline alt
  obtain ⟨r,l,_,h⟩ := all (i+b) (by omega) false true false (by decide)
  exact reset (by omega) h (fun j u _ => passes j (by omega))

end Ruliology.CellularAutomata.Rule30ResetWindow
