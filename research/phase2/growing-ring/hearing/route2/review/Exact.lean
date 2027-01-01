module

public import Genesis
public import Rows

/-! The exact motions on the pattern of 28 cells, from the general theorem on first disagreements. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Realization Rule30Fronts

variable {y : Int → Bool} {z : Int}

theorem cell_tile (z : Int) (t : Nat) (i : Int) : fourteen.cell z t i = tile z t i := by
  have check : ∀ k : Nat, k < 28 → fourteen.bit k = Q (k:Int) := by decide +kernel
  unfold Wheel.cell
  rw [check _ (Wheel.place_lt fourteen_sound t i)]
  have e : fourteen.place z t i = ((z+6*t-1*i)%28).toNat := rfl
  exact phase (by rw [e]; omega)

/-- **Three ways.** A row that is the pattern far to the west is the pattern everywhere, or its first disagreement
moves six cells a tick, or three and nine in turn, from tick 0 on, or from some tick on it moves west for good. Nothing
is assumed about the cells to the east. -/
theorem three_ways {b : Int} (west : ∀ i, i < b → y i = tile z 0 i) :
    Copies (evol y) z ∨ ∃ s e, West fourteen z y s e := by
  have same : fourteen.cell z = tile z := by funext t i; exact cell_tile z t i
  have hx : Full (evol y) := fun _ _ => rfl
  by_cases ne : ∃ i, y i ≠ tile z 0 i
  · obtain ⟨d,f⟩ := exists_first west ne
    have f : Rule30Fronts.First (evol y) (fourteen.cell z) 0 d := by rw [same]; exact f
    by_cases c : ∃ s e, West fourteen z y s e
    · exact Or.inr c
    · refine Or.inl (Front.of_west (c := d-10) hx fun t i hi => ?_)
      rcases east_or_west fourteen_sound f t with ⟨s,e,_,_,r⟩|⟨e,g,le⟩
      · exact False.elim (c ⟨s,e,r⟩)
      · rw [← cell_tile]
        have a : fourteen.unit = 1 := rfl
        have b : fourteen.lead = 6 := rfl
        have s : fourteen.slack false = 9 := by decide +kernel
        rw [a,b,s] at le
        exact g.1 i (by omega)
  · refine Or.inl (Or.inl fun t => ?_)
    have eq : y = tile z 0 := by
      funext i
      exact Classical.byContradiction fun c => ne ⟨i,c⟩
    induction t with
    | zero => intro i; rw [eq]; rfl
    | succ t ih => intro i; rw [hx,ih,ih,ih,tile_ok]

end Ruliology.CellularAutomata.Rule30ShortPair
