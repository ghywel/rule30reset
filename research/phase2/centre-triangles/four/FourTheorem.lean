import FourBands
import FourData

/-! Four consecutive white cells recur at a fixed spatial base location inside
every seventeen-site band of every row with a leftmost black cell. -/
namespace TriangleFourPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates

/-- Each four-cell substrip may have its own cutoff. Working directly with
those cutoffs yields one *fixed* base location, as well as cofinal occurrences. -/
theorem fixed_four
    (x : Int → Bool) (lo i:Int) (edge:x lo=true) (left:∀ p<lo,x p=false) :
    ∃ j : Fin 14,∀ T,∃ t≥T,Four x t (i+j.val) := by
  classical
  apply Classical.byContradiction
  intro absent
  apply TriangleFour.four_impossible (row x i)
  · intro j fit
    let z : Fin 14 := ⟨j,by omega⟩
    have miss : ¬∀ T,∃ t≥T,Four x t (i+z.val) := fun h => absent ⟨z,h⟩
    obtain ⟨T,h⟩ := Classical.not_forall.mp miss
    refine ⟨T,fun t ht => ⟨?_,bounded x i 4 j t⟩⟩
    apply Nat.pos_of_ne_zero
    exact fun e => h ⟨t,ht,zero_four x i j t e⟩
  · intro w j t _ _; exact steps x i w j t
  · intro w j t _ _; exact split x i w j t
  · intro w j hw _ T P hp
    exact jen x lo i edge left w j (by omega) T P hp

/-- For the symmetric singleton band the fixed base begins between −8 and +5.
Its two interior columns are white on both the base row and the next row. -/
theorem symmetric_four :
    ∃ s:Int, -8≤s ∧ s≤5 ∧ ∀ T,∃ t≥T,Four seed t s := by
  have edge : seed 0=true := by decide
  have left (j:Int) (hj:j<0) : seed j=false := by simp [seed,show j≠0 by omega]
  obtain ⟨j,h⟩ := fixed_four seed 0 (-8) edge left
  exact ⟨-8+j.val,by omega,by have := j.isLt;omega,h⟩

end TriangleFourPhysical
