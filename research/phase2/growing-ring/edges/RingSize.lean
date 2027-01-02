import Ruliology.CellularAutomata.Rule30JenPeriodicRows
import Ruliology.CellularAutomata.Rule30RingEdges

/-!
# How small can the ring of an excluded word be?

With S75's theorem (at most one column repeats after a finite change of a row of spatial period 1 to 6, 8 or 10, kit pull request #996):
the ring at whose edge an excluded word stands has 7 or 9 cells, or at least 11. The word `11111110` has a ring of 7 cells.
-/

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30RightHalfReach Rule30RingEdges Rule30TwoColumns
open Rule30InverseSpatialPeriod (Period)

/-- A finite change of a row that repeats in space with `n` cells, with a column that is not constant in the end and every column to its west
repeating: then `n` is 7, 9 or at least 11. -/
theorem size_of_edge {c : Nat → Bool} (moves : ∀ T v, ∃ t, T ≤ t ∧ c t ≠ v) {e y : Rule30Settling.Row} {n : Nat} (hn : 0 < n)
    (pe : Period e n) (edit : Edit e y) (col : ∀ t, evol y t 0 = c t) (west : ∀ i, i ≤ 0 → EventuallyPeriodic fun t => evol y t i) :
    n = 7 ∨ n = 9 ∨ 11 ≤ n := by
  apply Classical.byContradiction
  intro small
  have div : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10 := by
    have : n < 11 := by omega
    have all : ∀ n, n < 11 → 0 < n → n ≠ 7 → n ≠ 9 → (n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) := by decide
    exact all n this hn (by omega) (by omega)
  obtain ⟨ne, a, b, out⟩ := edit
  have ne : ∃ i, y i ≠ e i := Classical.byContradiction fun h => ne (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
  have both := Rule30JenPeriodicRows.one_column div pe (a := a) (b := b) (fun i hi => out i (.inl hi)) (fun i hi => out i (.inr hi)) ne
  by_cases free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i
  · exact both.1 free ⟨0, -1, by decide, west 0 (by decide), west (-1) (by decide)⟩
  · obtain ⟨T, hT⟩ := Classical.not_forall.mp free
    have board : ∃ T, ∀ i, evol e T (i + 1) = !evol e T i := ⟨T, fun i => by
      have := fun h => hT ⟨i, h⟩
      revert this; cases evol e T (i + 1) <;> cases evol e T i <;> simp⟩
    obtain ⟨S, v, h⟩ := both.2 board 0
    obtain ⟨t, le, ne⟩ := moves S v
    exact ne ((col t).symm.trans (h t le))

/-- **The ring of an excluded word has 7 or 9 cells, or at least 11.** -/
theorem size_of_ring {c : Nat → Bool} (hc : EventuallyPeriodic c) (moves : ∀ T v, ∃ t, T ≤ t ∧ c t ≠ v) (h : RightHalfForces c) :
    ∃ (e y : Rule30Settling.Row) (n : Nat), (n = 7 ∨ n = 9 ∨ 11 ≤ n) ∧ Period e n ∧ (∀ m, 0 < m → Period e m → m = 7 ∨ m = 9 ∨ 11 ≤ m) ∧
      Edit e y ∧ (∀ t, evol y t 0 = c t) ∧ ∀ i, i ≤ 0 → EventuallyPeriodic fun t => evol y t i := by
  obtain ⟨e, y, n, hn, pe, edit, col, west⟩ := edge_of_ring hc h
  exact ⟨e, y, n, size_of_edge moves hn pe edit col west, pe, fun m hm pm => size_of_edge moves hm pm edit col west, edit, col, west⟩

#print axioms size_of_ring
