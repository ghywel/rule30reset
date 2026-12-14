import Ruliology.CellularAutomata.Rule30Prize

/-!
On a black-white-black stretch at the centre, the next reading at +1 is
the indicator of a black-to-white change between the two black-phase
samples of +2. This gives a test for extending the centre by two ticks.
-/

namespace PhaseTwo.EastRead
open Ruliology.CellularAutomata.Rule30Jen

/-- A drop between times t and t+2 at site +2. -/
def drop2 (t : Nat) : Bool := cell t 2 && !cell (t+2) 2

private theorem local_read (a b c d : Bool) :
    let x := rule true a b
    let y := rule a b c
    let z := rule b c d
    let v := rule x y z
    rule true (rule false x y) v = (b && !v) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The four eastern cells at t suffice for the readout. The calculation
does not use the centre at t+3 or any hypothesis of indefinite alternation. -/
theorem read {t : Nat} (h0 : cell t 0 = true) (h1 : cell (t+1) 0 = false)
    (h2 : cell (t+2) 0 = true) : cell (t+3) 1 = drop2 t := by
  change rule (cell (t+2) 0) (rule (cell (t+1) 0) (rule (cell t 0) (cell t 1)
    (cell t 2)) (cell (t+1) 2)) (cell (t+2) 2) = drop2 t
  unfold drop2
  change rule _ _ (rule (rule (cell t 0) (cell t 1) (cell t 2)) (cell (t+1) 2)
    (cell (t+1) 3)) = (_ && !rule (rule (cell t 0) (cell t 1) (cell t 2))
    (cell (t+1) 2) (cell (t+1) 3))
  rw [h0,h1,h2]
  exact local_read (cell t 1) (cell t 2) (cell t 3) (cell t 4)

private theorem flip (a b : Bool) : rule a true b = !a := by
  cases a <;> rfl

/-- With one further white, a repeat at that white occurs exactly when
the western site misses the eastern drop. -/
theorem next {t : Nat} (h0 : cell t 0 = true) (h1 : cell (t+1) 0 = false)
    (h2 : cell (t+2) 0 = true) (h3 : cell (t+3) 0 = false) :
    cell (t+4) 0 = (cell (t+2) (-2) == drop2 t) := by
  change rule (rule (cell (t+2) (-2)) (cell (t+2) (-1)) (cell (t+2) 0))
    (cell (t+3) 0) (cell (t+3) 1) = _
  rw [read h0 h1 h2,h2,h3]
  cases cell (t+2) (-2) <;> cases cell (t+2) (-1) <;> cases drop2 t <;> rfl

/-- Starting with black-white-black, both western conditions are required
and together suffice for the next white-black. -/
theorem continue_iff {t : Nat} (h0 : cell t 0 = true) (h1 : cell (t+1) 0 = false)
    (h2 : cell (t+2) 0 = true) :
    (cell (t+3) 0 = false ∧ cell (t+4) 0 = true) ↔
      (cell (t+2) (-1) = true ∧ cell (t+2) (-2) = drop2 t) := by
  have left : cell (t+3) 0 = false ↔ cell (t+2) (-1) = true := by
    change rule (cell (t+2) (-1)) (cell (t+2) 0) (cell (t+2) 1) = false ↔ _
    rw [h2,flip]
    cases cell (t+2) (-1) <;> decide
  constructor
  · rintro ⟨h3,h4⟩
    rw [next h0 h1 h2 h3] at h4
    exact ⟨left.mp h3, eq_of_beq h4⟩
  · rintro ⟨hw,he⟩
    have h3 := left.mpr hw
    exact ⟨h3, by rw [next h0 h1 h2 h3,he]; simp⟩

/-- One bit determines three readings on both sides of an alternating centre. -/
theorem links {t : Nat} (h0 : cell t 0 = true) (h1 : cell (t+1) 0 = false)
    (h2 : cell (t+2) 0 = true) (h3 : cell (t+3) 0 = false) (h4 : cell (t+4) 0 = true) :
    cell (t+2) (-2) = drop2 t ∧ cell (t+3) (-1) = !(drop2 t) ∧
    cell (t+3) 1 = drop2 t := by
  have hw := ((continue_iff h0 h1 h2).mp ⟨h3,h4⟩).2
  refine ⟨hw, ?_, read h0 h1 h2⟩
  change rule (cell (t+2) (-2)) (cell (t+2) (-1)) (cell (t+2) 0) = _
  rw [h2,hw]
  cases drop2 t <;> cases cell (t+2) (-1) <;> rfl

end PhaseTwo.EastRead
