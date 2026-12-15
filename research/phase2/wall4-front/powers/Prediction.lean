import Ruliology.CellularAutomata.Rule30Prize

/-!
For any proposed centre sequence, the left neighbour predicted by that
sequence and the real right neighbour is eventually correct iff the
sequence itself is. No search for the first matching time is needed.
-/
namespace PhaseTwo.Prediction
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

def guess (q : Nat → Bool) (t : Nat) :=
  xor (q (t+1)) (q t || cell t 1)

theorem tail (q : Nat → Bool) :
    (∃ T, ∀ t, T ≤ t → cell t (-1)=guess q t) ↔
    (∃ T, ∀ t, T ≤ t → center t=q t) := by
  have key (t : Nat) : cell t (-1) = guess center t := cell_left t 0
  constructor
  · rintro ⟨T,h⟩
    have ev (t : Nat) (lo : T≤t) (ok : cell t 1=true ∨ center t=q t) :
        center (t+1)=q (t+1) := by
      have e := (key t).symm.trans (h t lo)
      unfold guess at e
      have a : (center t || cell t 1) = (q t || cell t 1) := by
        rcases ok with o|o <;> simp [o]
      rw [a] at e
      revert e
      cases center (t+1) <;> cases q (t+1) <;> cases q t || cell t 1 <;> decide
    have one : ∃ s, T≤s ∧ cell s 1=true := by
      apply Classical.byContradiction
      intro no
      apply no_column_eventually_constant 1
      refine ⟨T,false,fun s lo => ?_⟩
      cases e : cell s 1
      · rfl
      · exact False.elim (no ⟨s,lo,e⟩)
    obtain ⟨s,lo,yes⟩ := one
    refine ⟨s+1,fun t ht => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => exact ev _ lo (Or.inl yes)
    | succ d ih => exact ev (s+1+d) (by omega) (Or.inr ih)
  · rintro ⟨T,h⟩
    refine ⟨T,fun t ht => ?_⟩
    rw [key]
    unfold guess
    rw [h t ht,h (t+1) (by omega)]

end PhaseTwo.Prediction
