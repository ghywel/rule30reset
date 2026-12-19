module

public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# Distinct recording starts in a nonperiodic stream

The nonperiodic direction of Bugeaud and Kim, Theorem 2.3, specialised
to binary words. A repeat of length n at i < j extends by one letter
whenever there is a repeat of length n+1 at k < l with j ≤ l ≤ n+1.
The proof counts black cells in prefixes of the two repeats.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen

private def ones (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => ones f t + (f t).toNat

private theorem nextCount (f : Nat → Bool) (t : Nat) :
    ones f (t+1) = ones f t + (f t).toNat := rfl

private theorem countEq {f : Nat → Bool} {i j n : Nat}
    (same : ∀ r < n, f (i+r) = f (j+r)) (a : Nat) (ha : a ≤ n) :
    ones f (i+a) + ones f j = ones f (j+a) + ones f i := by
  induction a with
  | zero => exact Nat.add_comm _ _
  | succ a ih =>
    have h := ih (by omega)
    rw [Nat.add_succ, Nat.add_succ j, nextCount, nextCount, same a (by omega)]
    omega

-- The counts on the first repeat agree through n and n+1−(l−k).
-- The second repeat translates both latter endpoints forward by l−k.
-- Subtraction isolates the two letters immediately after the first repeat.
private theorem extendRepeat {f : Nat → Bool} {i j k l n : Nat}
    (hij : i < j) (hkl : k < l) (hjl : j ≤ l) (hl : l ≤ n+1)
    (u : ∀ a < n, f (i+a) = f (j+a)) (v : ∀ a < n+1, f (k+a) = f (l+a)) :
    f (i+n) = f (j+n) := by
  let d := n+1-(l-k)
  have a := countEq u n (by omega)
  have b := countEq u d (by unfold d; omega)
  have c := countEq v (i+n+1-l) (by omega)
  have e := countEq v (j+n+1-l) (by omega)
  rw [show k+(i+n+1-l) = i+d by unfold d; omega,
      show l+(i+n+1-l) = i+n+1 by omega, nextCount f (i+n)] at c
  rw [show k+(j+n+1-l) = j+d by unfold d; omega,
      show l+(j+n+1-l) = j+n+1 by omega, nextCount f (j+n)] at e
  have inj : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
  exact inj _ _ (by omega)

private theorem leastIndex {p : Nat → Prop} (ex : ∃ j, p j) :
    ∃ j, p j ∧ ∀ l, p l → j ≤ l := by
  obtain ⟨j, hj⟩ := ex
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∃ l < j, p l
    · obtain ⟨l, hl, u⟩ := h
      exact ih l hl u
    · exact ⟨j, hj, fun l u => Nat.le_of_not_gt (fun v => h ⟨l, v, u⟩)⟩

/-- At arbitrarily large N, an (N−1)-tick recording identifies its start
among the first N possible starts of any non-eventually periodic stream. -/
theorem ages (f : Nat → Bool) (h : ¬ EventuallyPeriodic f) (M : Nat) :
    ∃ N ≥ M, ∀ i < N, ∀ j < N, (∀ k, k+1 < N → f (i+k) = f (j+k)) → i = j := by
  apply Classical.byContradiction
  intro bad
  have repeats (n : Nat) (hn : M ≤ n) :
      ∃ j, j ≤ n ∧ ∃ i < j, ∀ a < n, f (i+a) = f (j+a) := by
    apply Classical.byContradiction
    intro none
    refine bad ⟨n+1, by omega, fun i hi j hj u => ?_⟩
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact none ⟨j, by omega, i, lt, fun a ha => u a (by omega)⟩
    · exact none ⟨i, by omega, j, gt, fun a ha => (u a (by omega)).symm⟩
  obtain ⟨j, ⟨hj, i, hij, u⟩, first⟩ := leastIndex (repeats M (Nat.le_refl M))
  have forever (s : Nat) : ∀ a < M+s, f (i+a) = f (j+a) := by
    induction s with
    | zero => exact u
    | succ s ih =>
      obtain ⟨l, hl, k, hkl, v⟩ := repeats (M+s+1) (by omega)
      have hjl : j ≤ l := by
        by_cases le : l ≤ M
        · exact first l ⟨le, k, hkl, fun a ha => v a (by omega)⟩
        · omega
      intro a ha
      by_cases lt : a < M+s
      · exact ih a lt
      · rw [show a = M+s by omega]
        exact extendRepeat hij hkl hjl hl ih v
  apply h
  refine ⟨i, j-i, by omega, fun t ht => ?_⟩
  have z := forever (t+1) (t-i) (by omega)
  rw [show i+(t-i) = t by omega, show j+(t-i) = t+(j-i) by omega] at z
  exact z.symm

end Ruliology.CellularAutomata.Rule30Entry
