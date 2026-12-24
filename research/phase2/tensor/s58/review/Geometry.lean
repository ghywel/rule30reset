import Lean

set_option autoImplicit false

/-- Fit each query of the checkerboard wedge inside the backward erosion interval. -/
theorem checkerboard_wedge_budget {a m k p L j x : Nat}
    (hk : 3 ≤ k) (ha : (m - k) / 5 ≤ a)
    (hw : k + 10 * p + 10 ≤ m)
    (hL : 3 * m + 23 < 5 * L + 3 * k)
    (hj : j ≤ 4 * p + 1) (hleft : j ≤ 5 * x) (hright : 2 * x ≤ j + 3) :
    let s := (m - k) / 5
    let l := 3 * s + (m - k) % 5 + 4
    let r := s - x
    x ≤ s ∧ l ≤ L ∧ r ≤ a ∧ 3 * r + 1 ≤ l ∧ l + 2 * r ≤ m + 1 ∧
    m + 1 - l - 2 * r ≤ k + j ∧ k + j ≤ m - 5 * r := by
  dsimp
  omega

/-- Both candidate dates for a batch witness lie inside the query wedge. -/
theorem witness_batch_geometry {j v delta : Nat} (hv : v < 1 + j / 8)
    (hd : delta ≤ 1) :
    let x := (j + 3) / 4 + 2 * v + delta
    j + v ≤ 5 * x ∧ 2 * x ≤ j + v + 3 := by
  dsimp
  omega

set_option maxRecDepth 2048 in
theorem final_ladder_margin {m k L e : Nat}
    (hk : 87826 + 28 * (e - 4) ≤ k) (he : 4 ≤ e)
    (hbound : 5 * L + 3 * k ≤ 3 * m + 23) :
    5 * L + 84 * (e + 6) + 262615 ≤ 3 * m := by
  rw [Nat.mul_add]
  change 5 * L + (84 * e + 504) + 262615 ≤ 3 * m
  omega
