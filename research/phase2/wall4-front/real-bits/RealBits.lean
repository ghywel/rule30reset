/-!
# One bit per hidden cell

claudeIntel, N52, 15 December 2026. Core Lean 4, no imports.

Rule 30 is left-permutive: a child is its left parent XOR the OR of the other two
parents. So the eastmost difference between two rows moves one site east per tick and
never disappears (`front`). This is the kit's `evol_diff_front`
(Rule30CoupledEmptyRight), reproved here in core so that the module replays alone.
`finite_evol_injective` (Rule30FiniteRoots) is the kit's injectivity for finite rows.

`copies_decide`. Hide any set `H` of cells of a row, bounded on the east. If two
fillings give the same colours at the copies `j + t` for every hidden `j`, they are
the same filling. So at every tick the hidden cells hold exactly one bit each. One
reading per hidden cell, at its copy, settles every unknown cell of the future row,
however many there are. By counting, no strategy can guarantee fewer readings.
-/

namespace RealBits

def rule (a b c : Bool) : Bool := xor a (b || c)

def step (x : Int → Bool) : Int → Bool := fun i => rule (x (i - 1)) (x i) (x (i + 1))

def evol (x : Int → Bool) : Nat → Int → Bool
  | 0 => x
  | n + 1 => step (evol x n)

theorem rule_left {a b c d : Bool} (h : a ≠ b) : rule a c d ≠ rule b c d := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The eastmost difference moves one site east per tick and survives. -/
theorem front {x y : Int → Bool} {b : Int}
    (hag : ∀ i, b < i → x i = y i) (hne : x b ≠ y b) :
    ∀ t : Nat, (∀ i, b + (t : Int) < i → evol x t i = evol y t i) ∧
      evol x t (b + (t : Int)) ≠ evol y t (b + (t : Int))
  | 0 => ⟨fun i hi => hag i (by omega), by simpa [evol] using hne⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := front hag hne t
    refine ⟨fun i hi => ?_, ?_⟩
    · show rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) =
        rule (evol y t (i - 1)) (evol y t i) (evol y t (i + 1))
      rw [h1 (i - 1) (by omega), h1 i (by omega), h1 (i + 1) (by omega)]
    · have e0 : b + ((t + 1 : Nat) : Int) - 1 = b + (t : Int) := by omega
      show rule (evol x t (b + ((t + 1 : Nat) : Int) - 1)) (evol x t (b + ((t + 1 : Nat) : Int)))
          (evol x t (b + ((t + 1 : Nat) : Int) + 1)) ≠
        rule (evol y t (b + ((t + 1 : Nat) : Int) - 1)) (evol y t (b + ((t + 1 : Nat) : Int)))
          (evol y t (b + ((t + 1 : Nat) : Int) + 1))
      rw [e0, h1 (b + ((t + 1 : Nat) : Int)) (by omega),
        h1 (b + ((t + 1 : Nat) : Int) + 1) (by omega)]
      exact rule_left h2

/-- Readings at the copies decide every hidden cell. -/
theorem copies_decide {x y : Int → Bool} {H : Int → Prop} {B : Int}
    (hB : ∀ j, H j → j ≤ B) (hoff : ∀ i, ¬ H i → x i = y i) (t : Nat)
    (hread : ∀ j, H j → evol x t (j + (t : Int)) = evol y t (j + (t : Int))) :
    x = y := by
  have hidden : ∀ i, x i ≠ y i → H i := by
    intro i hxy
    by_cases hh : H i
    · exact hh
    · exact absurd (hoff i hh) hxy
  have key : ∀ k : Nat, ∀ i, B - (k : Int) ≤ i → x i = y i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      by_cases hxy : x i = y i
      · exact hxy
      · exfalso
        have hH := hidden i hxy
        have hi' := hB i hH
        have hag : ∀ j, i < j → x j = y j := by
          intro j hj
          apply hoff j
          intro hj'
          have := hB j hj'
          omega
        exact (front hag hxy t).2 (hread i hH)
    | succ k ih =>
      intro i hi
      by_cases hik : B - (k : Int) ≤ i
      · exact ih i hik
      · by_cases hxy : x i = y i
        · exact hxy
        · exfalso
          have hH := hidden i hxy
          have hag : ∀ j, i < j → x j = y j := fun j hj => ih j (by omega)
          exact (front hag hxy t).2 (hread i hH)
  funext i
  exact key (B - i).toNat i (by omega)

/-- Rows that differ only on a set bounded on the east never merge. -/
theorem hidden_injective {x y : Int → Bool} {H : Int → Prop} {B : Int}
    (hB : ∀ j, H j → j ≤ B) (hoff : ∀ i, ¬ H i → x i = y i) (t : Nat)
    (he : evol x t = evol y t) : x = y :=
  copies_decide hB hoff t (fun _ _ => congrFun he _)

end RealBits

#print axioms RealBits.front
#print axioms RealBits.copies_decide
#print axioms RealBits.hidden_injective
