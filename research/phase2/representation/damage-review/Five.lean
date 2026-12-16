import Discount

/-!
# A single flip hidden from five complete 101 masks

The pair from `masks.txt` consists of one black bit at depth five and
the same row with depth zero flipped. The kernel checks every mask bit
inside the two light cones. Beyond them the rows stay white.
-/

namespace DamagePyramid.Five
open Discount

def a : Row := Nat.testBit 32
def b : Row := Nat.testBit 33

/-- Exactly one bit was flipped, at the eastern end of the frame. -/
theorem single_flip : a 0 = false ∧ b 0 = true ∧ ∀ j, a (j+1) = b (j+1) := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  rw [a, b, Nat.testBit_succ, Nat.testBit_succ]

private theorem padded {x : Nat} (hx : x < 2^6) (t : Nat) :
    ∀ j, 6 + 2*t ≤ j → run x.testBit t j = false := by
  induction t with
  | zero =>
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j)))
  | succ t ih =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    rw [run, child_two, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
    rfl

/-- The masks agree at all depths on ticks 0 through 4. -/
theorem same_masks (t : Nat) (ht : t < 5) : mark (run a t) = mark (run b t) := by
  have cert : ∀ i : Fin 5, ∀ j : Fin 14, mark (run a i) j = mark (run b i) j := by decide
  funext j
  by_cases hj : j < 14
  · exact cert ⟨t, ht⟩ ⟨j, hj⟩
  · have ha : run a t j = false := padded (by decide : 32 < 2^6) t j (by omega)
    have hb : run b t j = false := padded (by decide : 33 < 2^6) t j (by omega)
    simp [mark, hole, ha, hb]

/-- Tick 5 first separates the two masks at depth four. -/
theorem difference_at_four :
    (∀ j : Fin 4, mark (run a 5) j = mark (run b 5) j) ∧
    mark (run a 5) 4 = false ∧ mark (run b 5) 4 = true := by decide

theorem sixth_differs : mark (run a 5) ≠ mark (run b 5) := by
  obtain ⟨_, ha, hb⟩ := difference_at_four
  exact fun h => Bool.false_ne_true (ha.symm.trans ((congrFun h 4).trans hb))

/-- The corresponding signed damage triples exactly five times. -/
theorem exact_damage (t : Nat) (ht : t ≤ 5) : damage a b 6 t = 3^t := by
  have cert : ∀ i : Fin 6, damage a b 6 i = 3^i.val := by decide
  exact cert ⟨t, by omega⟩

theorem sixth_not_triple : damage a b 6 6 ≠ 3 * damage a b 6 5 := by decide

end DamagePyramid.Five
