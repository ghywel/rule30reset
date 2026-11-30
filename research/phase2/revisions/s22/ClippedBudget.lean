import Mathlib.Tactic
import Ruliology.CellularAutomata.Rule30Prize

/-! The finite real-inequality step in the western census. Indices start at
zero in this file, so j denotes the newly read cell at depth j+1. -/
namespace Rule30ClippedBudget

open Finset

private theorem clipped_decreasing (b : ℕ → ℝ) (rate K : ℝ) (w : ℕ)
    (anti : ∀ j, b (j+1) ≤ b j)
    (cap : ∀ n ≤ w, ∑ j ∈ range n, b j ≤ K + n*rate) :
    ∑ j ∈ range w, max (b j-rate) 0 ≤ K := by
  induction w with
  | zero => simpa using cap 0 le_rfl
  | succ w ih =>
    by_cases negligible : b w ≤ rate
    · rw [sum_range_succ, max_eq_right (sub_nonpos.mpr negligible), add_zero]
      exact ih (fun k hk => cap k (by omega))
    · have decreasing := antitone_nat_of_succ_le anti
      have eq : ∀ j ∈ range (w+1), max (b j-rate) 0 = b j-rate := by
        intro j hj
        exact max_eq_left (sub_nonneg.mpr ((le_of_not_ge negligible).trans
          (decreasing (Nat.le_of_lt_succ (mem_range.mp hj)))))
      rw [sum_congr rfl eq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      linarith [cap (w+1) le_rfl]

/-- Pay the total information about phase only once. Negative departures
from the hearing rate at other depths do not pay for positive departures. -/
theorem clipped_budget (h g : ℕ → ℝ) (rate phase capCost err : ℝ) (w : ℕ)
    (err_nonneg : 0 ≤ err)
    (refinement : ∀ j<w, g j ≤ h j)
    (information : ∑ j ∈ range w, (h j-g j) ≤ phase)
    (step : ∀ j, g (j+1) ≤ g j + err)
    (cap : ∀ n ≤ w, ∑ j ∈ range n, g j ≤ capCost + n*rate) :
    ∑ j ∈ range w, max (h j-rate) 0 ≤
      phase + capCost + (∑ j ∈ range w, (j:ℝ))*err := by
  let b (j : ℕ) := g j - j*err
  have anti (j : ℕ) : b (j+1) ≤ b j := by
    dsimp [b]; push_cast; linarith [step j]
  have bounded (n : ℕ) (hn : n≤w) : ∑ j ∈ range n, b j ≤ capCost + n*rate := by
    apply le_trans _ (cap n hn)
    exact sum_le_sum fun j _ => sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) err_nonneg)
  have correction := clipped_decreasing b rate capCost w anti bounded
  have term (j : ℕ) (hj : j<w) : max (h j-rate) 0 ≤
      (h j-g j) + max (b j-rate) 0 + j*err := by
    apply max_le
    · have z := le_max_left (b j-rate) (0:ℝ)
      dsimp [b] at z
      linarith
    · linarith [refinement j hj, le_max_right (b j-rate) (0:ℝ),
        mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) err_nonneg]
  calc
    _ ≤ ∑ j ∈ range w, ((h j-g j) + max (b j-rate) 0 + j*err) :=
      sum_le_sum fun j hj => term j (mem_range.mp hj)
    _ ≤ _ := by rw [sum_add_distrib,sum_add_distrib,←sum_mul]; linarith

/-- A controller may make errors. If its cumulative one-step information
loss up to depth j is loss j, restoring it costs the sum of these losses.
The capCost may also include the cost of specifying a nonperiodic clock word. -/
theorem clipped_with_losses (h g loss : ℕ → ℝ) (rate phase capCost err : ℝ) (w : ℕ)
    (err_nonneg : 0 ≤ err) (loss_nonneg : ∀ j, 0 ≤ loss j)
    (refinement : ∀ j<w, g j ≤ h j)
    (information : ∑ j ∈ range w, (h j-g j) ≤ phase)
    (step : ∀ j, g (j+1) ≤ g j + (loss (j+1)-loss j) + err)
    (cap : ∀ n ≤ w, ∑ j ∈ range n, g j ≤ capCost + n*rate) :
    ∑ j ∈ range w, max (h j-rate) 0 ≤
      phase + capCost + (∑ j ∈ range w, (j:ℝ))*err + ∑ j ∈ range w, loss j := by
  have shifted := clipped_budget (fun j => h j-loss j) (fun j => g j-loss j)
    rate phase capCost err w err_nonneg
    (fun j hj => by linarith [refinement j hj])
    (by simpa only [sub_sub_sub_cancel_right] using information)
    (fun j => by linarith [step j])
    (fun n hn => le_trans (sum_le_sum fun j _ => sub_le_self _ (loss_nonneg j)) (cap n hn))
  calc
    _ ≤ ∑ j ∈ range w, (max (h j-loss j-rate) 0 + loss j) := by
      apply sum_le_sum
      intro j _
      apply max_le
      · linarith [le_max_left (h j-loss j-rate) (0:ℝ)]
      · linarith [le_max_right (h j-loss j-rate) (0:ℝ), loss_nonneg j]
    _ ≤ _ := by rw [sum_add_distrib]; linarith

end Rule30ClippedBudget
