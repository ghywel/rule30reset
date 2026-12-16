/-! ## Headlines

A `Row` is read from its right edge, the cell at depth `j` as bit `j`, padded white to the east.
`run a t` is the row after `t` ticks in a frame whose right edge moves one site east per tick.
`mark a j` holds when depths `j`, `j-1` and `j-2` read black, white, black: the row's 101 map.
`damage a b n t` is the base −2 difference of the two rows at tick `t`, read to depth `n + 2*t`,
which covers every difference once the rows agree from depth `n` westward. -/

section Headlines
open DamagePyramid DamagePyramid.Discount

/-- Six whole 101 maps, at ticks 0 to 5, expose any single changed cell, whatever lies west. -/
theorem six_maps_expose_a_flip {a b : Row} {j : Nat} (same : ∀ i, i ≠ j → a i = b i)
    (ne : a j ≠ b j) : ∃ t, t < 6 ∧ mark (run a t) ≠ mark (run b t) :=
  Six.six same ne

/-- Five maps can miss one: the row `100000` and the same row with its depth-zero cell black. -/
theorem five_maps_can_miss_a_flip :
    (∀ i, i ≠ 0 → Nat.testBit 32 i = Nat.testBit 33 i) ∧ Nat.testBit 32 0 ≠ Nat.testBit 33 0 ∧
    ∀ t, t < 5 → mark (run (Nat.testBit 32) t) = mark (run (Nat.testBit 33) t) := by
  refine ⟨fun i hi => ?_, by decide, Five.same_masks⟩
  cases i with
  | zero => exact absurd rfl hi
  | succ i => exact Five.single_flip.2.2 i

/-- Nine whole maps, at ticks 0 to 8, determine a row, whatever lies west. -/
theorem nine_maps_determine_a_row (a b : Row)
    (h : ∀ t, t < 9 → mark (run a t) = mark (run b t)) : a = b :=
  Nine.nine a b h

/-- The cell at depth `j` is fixed by depths `0` to `j + 7` of the same nine maps. -/
theorem nine_maps_read_each_depth (a b : Row) (j : Nat)
    (h : ∀ t, t < 9 → ∀ i, i < j + 8 → mark (run a t) i = mark (run b t) i) : a j = b j :=
  Nine.prefix_nine a b j h

/-- Eight maps can miss a difference: two finite rows that first differ at depth 13. -/
theorem eight_maps_can_miss_a_difference :
    Nat.testBit 1481606295 ≠ Nat.testBit 1481188503 ∧
    ∀ t, t < 8 → mark (run (Nat.testBit 1481606295) t) = mark (run (Nat.testBit 1481188503) t) :=
  ⟨Eight.distinct, Eight.same_masks⟩

/-- A single flip's signed difference fails to triple on one of its first six ticks. -/
theorem one_flip_triples_at_most_five_times {a b : Row} {j n : Nat}
    (same : ∀ i, i ≠ j → a i = b i) (ne : a j ≠ b j) (hj : j < n) :
    ∃ t, t < 6 ∧ damage a b n (t+1) ≠ 3 * damage a b n t :=
  Six.no_six same ne hj

theorem run_shift (a : Row) (s t : Nat) : run (run a s) t = run a (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

/-- No nonzero finite difference triples on nine consecutive ticks, from any starting tick. -/
theorem no_nine_triplings_in_a_row {a b : Row} {n : Nat} (ne : a ≠ b)
    (ag : ∀ j, n ≤ j → a j = b j) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s + 9 ∧ damage a b n (t+1) ≠ 3 * damage a b n t := by
  obtain ⟨k, hk⟩ := tracks_exist ne ag
  obtain ⟨hlt, hf⟩ := hk s
  have ne' : run a s ≠ run b s := fun h => hf.2 (congrFun h (k s))
  have ag' : ∀ j, n + 2*s ≤ j → run a s j = run b s j := fun j hj => hf.1 j (by omega)
  obtain ⟨t, ht, hd⟩ := Nine.no_nine ne' ag'
  have e : ∀ i, damage (run a s) (run b s) (n + 2*s) i = damage a b n (s + i) := by
    intro i
    unfold damage
    rw [run_shift, run_shift, show n + 2*s + 2*i = n + 2*(s+i) by omega]
  rw [e, e] at hd
  exact ⟨s + t, by omega, by omega, hd⟩

/-- Both bounds are attained, by the two pairs above. -/
theorem triplings_attained :
    (∀ t, t ≤ 5 → damage (Nat.testBit 32) (Nat.testBit 33) 6 t = 3^t) ∧
    (∀ t, t ≤ 8 → damage (Nat.testBit 1481606295) (Nat.testBit 1481188503) 31 t =
      3^t * (-106496)) :=
  ⟨Five.exact_damage, Eight.exact_damage⟩

end Headlines
