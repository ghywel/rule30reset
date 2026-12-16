import Discount

/-!
# Eight complete 101 masks do not determine a Rule 30 row

These witnesses from `masks.txt` are ordinary natural numbers used as bit
vectors. Depth zero is the least significant bit. The conversion lemmas apply
at every natural depth, including the white padding. No finite crop or
machine-word overflow enters the comparison.
-/

namespace DamagePyramid.Eight
open Discount

def a : Row := Nat.testBit 1481606295
def b : Row := Nat.testBit 1481188503

private def update (x : Nat) := x ^^^ ((x <<< 1) ||| (x <<< 2))

-- The middle bit removes exactly the 111 sites from the 1?1 sites.
private def holes (x : Nat) :=
  let h := x &&& (x <<< 2)
  h ^^^ (h &&& (x <<< 1))

private def iterate (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => update (iterate x t)

private theorem shift_one (x j : Nat) :
    (x <<< 1).testBit j = prev x.testBit j := by
  rw [Nat.testBit_shiftLeft]
  cases j <;> simp [prev]

private theorem shift_two (x j : Nat) :
    (x <<< 2).testBit j = prev (prev x.testBit) j := by
  rw [Nat.testBit_shiftLeft]
  rcases j with _ | _ | j <;> simp [prev]

private theorem update_eq (x : Nat) : (update x).testBit = child x.testBit := by
  funext j
  rw [update, Nat.testBit_xor, Nat.testBit_or, shift_one, shift_two]
  rfl

private theorem holes_eq (x : Nat) : (holes x).testBit = mark x.testBit := by
  funext j
  simp only [holes, Nat.testBit_xor, Nat.testBit_and, shift_one, shift_two]
  exact (show ∀ p q r : Bool, ((p && r) ^^ (p && r && q)) = hole p q r by decide)
    (x.testBit j) (prev x.testBit j) (prev (prev x.testBit) j)

private theorem iterate_eq (x t : Nat) : (iterate x t).testBit = run x.testBit t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate, update_eq, ih]; rfl

private theorem mask_eq (x t : Nat) :
    (holes (iterate x t)).testBit = mark (run x.testBit t) := by
  rw [holes_eq, iterate_eq]

/-- The first different bit is at depth 13. -/
theorem first_difference : (∀ j : Fin 13, a j = b j) ∧ a 13 ≠ b 13 := by decide

theorem distinct : a ≠ b := fun h => first_difference.2 (congrFun h 13)

/-- At ticks 0 through 7 the masks agree at **all** depths. -/
theorem same_masks (t : Nat) (ht : t < 8) : mark (run a t) = mark (run b t) := by
  have certificate : ∀ i : Fin 8,
      holes (iterate 1481606295 i) = holes (iterate 1481188503 i) := by decide
  unfold a b
  rw [← mask_eq, ← mask_eq, certificate ⟨t, ht⟩]

/-- The ninth mask separates this pair. -/
theorem ninth_differs : mark (run a 8) ≠ mark (run b 8) := by
  unfold a b
  rw [← mask_eq, ← mask_eq]
  intro h
  have ht : holes (iterate 1481606295 8) = holes (iterate 1481188503 8) :=
    Nat.eq_of_testBit_eq (fun j => congrFun h j)
  exact (by decide : holes (iterate 1481606295 8) ≠ holes (iterate 1481188503 8)) ht

theorem initial_damage : damage a b 31 0 = -106496 := by
  decide

private theorem padded {x : Nat} (hx : x < 2^31) (t : Nat) :
    ∀ j, 31 + 2*t ≤ j → run x.testBit t j = false := by
  induction t with
  | zero =>
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 31 ≤ j)))
  | succ t ih =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    rw [run, child_two, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
    rfl

private theorem extend (x : Row) (n : Nat) (h : x n = false) (g : x (n+1) = false) :
    read x (n+2) = read x n := by
  simp [read, h, g, bit]

private theorem damage_law (t : Nat) :
    damage a b 31 (t+1) = 3 * damage a b 31 t - 2 * change a b 31 t := by
  let n := 31 + 2*t
  have ha : ∀ j, n ≤ j → run a t j = false := padded (by decide : 1481606295 < 2^31) t
  have hb : ∀ j, n ≤ j → run b t j = false := padded (by decide : 1481188503 < 2^31) t
  have hd := damage_tick (run a t) (run b t) n
    (ha n (by omega)) (ha (n+1) (by omega)) (hb n (by omega)) (hb (n+1) (by omega))
  rw [extend (run a t) n (ha n (by omega)) (ha (n+1) (by omega)),
      extend (run b t) n (hb n (by omega)) (hb (n+1) (by omega))] at hd
  unfold damage
  rw [show 31 + 2*(t+1) = n+2 by unfold n; omega]
  exact hd

/-- Each of the first eight transitions triples the whole signed damage. -/
theorem eight_triplings (t : Nat) (ht : t < 8) :
    damage a b 31 (t+1) = 3 * damage a b 31 t := by
  rw [damage_law]
  simp [change, diff, same_masks t ht]

/-- Negative sign throughout and exact growth by a factor 3^t. -/
theorem exact_damage (t : Nat) (ht : t ≤ 8) :
    damage a b 31 t = 3^t * (-106496) := by
  induction t with
  | zero => simpa using initial_damage
  | succ t ih =>
    rw [eight_triplings t (by omega), ih (by omega), Int.pow_succ]
    grind

theorem eighth_damage : damage a b 31 8 = -698720256 := by
  rw [exact_damage 8 (by decide)]
  decide

/-- The ninth transition needs a nonzero 101 correction. -/
theorem ninth_not_triple : damage a b 31 9 ≠ 3 * damage a b 31 8 := by
  have hw : ∃ j, mark (run a 8) j ≠ mark (run b 8) j := by
    apply Classical.byContradiction
    intro h
    exact ninth_differs (funext fun j => Classical.byContradiction fun he => h ⟨j, he⟩)
  obtain ⟨j,hj⟩ := hw
  have hlt : j < 31 + 2*8 + 2 := by
    apply Nat.lt_of_not_ge
    intro h
    have ha : run a 8 j = false := padded (by decide : 1481606295 < 2^31) 8 j (by omega)
    have hb : run b 8 j = false := padded (by decide : 1481188503 < 2^31) 8 j (by omega)
    exact hj (by simp [mark, hole, ha, hb])
  have ht : 2^j < 2 * (change a b 31 8).natAbs := mark_bound _ _ j hj _ hlt
  rw [damage_law 8]
  have hp : 0 < (2 : Nat)^j := Nat.pow_pos (by decide)
  omega

end DamagePyramid.Eight
