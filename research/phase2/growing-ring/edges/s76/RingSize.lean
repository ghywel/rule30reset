import Ruliology.CellularAutomata.Rule30JenPeriodicRows
import Ruliology.CellularAutomata.Rule30RingEdges

/-!
# How small can the ring of an excluded word be?

On top of S76's `Rule30RingEdges` and S75's `Rule30JenPeriodicRows` (kit pull request #996): the ring at whose edge an excluded word
stands has 7 cells, 9, or at least 11, unless the word becomes constant. The word `01111111` has a ring of 7 cells. To be added to
`Rule30RingEdges` when #996 is merged.
-/

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30RightHalfReach Rule30RingEdges
open Rule30InverseSpatialPeriod (Period)

/-- Every spatial period of a ring beside a column that does not become constant is 7, 9 or at least 11. -/
theorem size_of_edge {c : Nat → Bool} {e y : Rule30Settling.Row} {T P : Nat} (h : AtEdge c e y T P) (moves : ∀ N b, ∃ t, N ≤ t ∧ c t ≠ b)
    {n : Nat} (hn : 0 < n) (pe : Period e n) : n = 7 ∨ n = 9 ∨ 11 ≤ n := by
  apply Classical.byContradiction
  intro small
  have div : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10 := by
    have all : ∀ n, n < 11 → 0 < n → n ≠ 7 → n ≠ 9 → (n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) := by decide
    exact all n (by omega) hn (by omega) (by omega)
  obtain ⟨ne, b, east⟩ := h.change
  obtain ⟨a, west⟩ := h.west
  have ne : ∃ i, y i ≠ e i := Classical.byContradiction fun h => ne (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
  have both := Rule30JenPeriodicRows.one_column div pe (a := a) (b := b) (fun i hi => (west i (by omega) 0 : y i = e i)) (fun i hi => east i hi) ne
  have repeats (i : Int) (hi : i ≤ 0) : EventuallyPeriodic fun t => evol y t i := ⟨T, P, h.pos, fun t ht => h.beat i hi t ht⟩
  by_cases free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i
  · exact both.1 free ⟨0, -1, by decide, repeats 0 (by decide), repeats (-1) (by decide)⟩
  · obtain ⟨T, hT⟩ := Classical.not_forall.mp free
    have board : ∃ T, ∀ i, evol e T (i + 1) = !evol e T i := ⟨T, fun i => by
      have := fun h => hT ⟨i, h⟩
      revert this; cases evol e T (i + 1) <;> cases evol e T i <;> simp⟩
    obtain ⟨S, v, h'⟩ := both.2 board 0
    obtain ⟨t, le, ne⟩ := moves S v
    exact ne ((h.column t).symm.trans (h' t le))

/-- **The ring of an excluded word that does not become constant has 7 cells, 9, or at least 11.** -/
theorem size_of_ring {c : Nat → Bool} (hc : EventuallyPeriodic c) (moves : ∀ N b, ∃ t, N ≤ t ∧ c t ≠ b) (h : RightHalfForces c) :
    ∃ e y T P, AtEdge c e y T P ∧ ∀ n, 0 < n → Period e n → n = 7 ∨ n = 9 ∨ 11 ≤ n := by
  obtain ⟨e, y, T, P, edge, -⟩ := excluded_at_edge hc h (fun _ => false) 0
  exact ⟨e, y, T, P, edge, fun n hn pe => size_of_edge edge moves hn pe⟩

#print axioms size_of_ring
