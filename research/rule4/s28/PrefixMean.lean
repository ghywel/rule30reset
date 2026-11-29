import InversePrefix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The tail-sum formula for the shortest forcing prefix in a fair output. -/
namespace Rule30InversePrefix

open Filter Topology

noncomputable def tail (n : ℕ) : ℝ := (count 12 n : ℝ) / 2^n
private noncomputable def residual (n : ℕ) : ℝ := (remaining 12 n : ℝ) / 2^n

private theorem step_identity (n : ℕ) : tail n = residual n - residual (n+1) := by
  have h := telescope 12 (by decide) n
  have realEq : 2*(remaining 12 n : ℝ) = 2*(count 12 n : ℝ) + remaining 12 (n+1) := by
    exact_mod_cast h
  unfold tail residual
  rw [pow_succ]
  field_simp
  nlinarith

private theorem bound (k : ℕ) (r : Fin 3) : tail (3*k+r.val) ≤ (3/4 : ℝ)^k := by
  induction k with
  | zero =>
    have tab : ∀ j : Fin 3, count 12 j.val = 2^j.val := by decide
    simp [tail,tab r]
  | succ k ih =>
    let n := 3*k+r.val
    have h : (count 12 (n+3) : ℝ) ≤ 6*(count 12 n : ℝ) := by
      exact_mod_cast three_more n 12 (by decide)
    have step : tail (n+3) ≤ (3/4 : ℝ) * tail n := by
      unfold tail
      rw [pow_add]
      field_simp
      nlinarith
    rw [show 3*(k+1)+r.val=n+3 by dsimp [n]; omega,pow_succ,mul_comm]
    exact step.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- At length n each word has probability 2⁻ⁿ. The sum of the resulting
undecided probabilities is the expected first forcing length. -/
theorem mean_eight : HasSum tail 8 := by
  have zero : Tendsto residual atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by unfold residual; positivity)
      (fun n => calc
        residual n ≤ 8*tail n := by
          have h : (remaining 12 n : ℝ) ≤ 8*(count 12 n : ℝ) := by
            exact_mod_cast remaining_le 12 (by decide) n
          unfold residual tail
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right h (by positivity)
        _ ≤ 8*(3/4 : ℝ)^(n/3) := by
          have b := bound (n/3) ⟨n%3, Nat.mod_lt _ (by decide)⟩
          change tail (3*(n/3)+n%3) ≤ _ at b
          rw [Nat.add_comm, Nat.mod_add_div] at b
          exact mul_le_mul_of_nonneg_left b (by norm_num))
    have div3 : Tendsto (fun n : ℕ => n / 3) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_atTop.2 ⟨3*b,fun n hn => by omega⟩
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4)
      (by norm_num : (3/4:ℝ)<1)).comp div3).const_mul 8)
  have sums (n : ℕ) : ∑ k ∈ Finset.range n, tail k = 8 - residual n := by
    induction n with
    | zero => norm_num [residual,remaining,weight]
    | succ n ih => rw [Finset.sum_range_succ,ih,step_identity n]; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold tail; positivity) 8).mpr
  simp_rw [sums]
  simpa using (tendsto_const_nhds (x:=(8:ℝ))).sub zero

/-- Positive eigenvector of the live labelled graph, extended by zero
at forced masks. Complementary masks have the same weight. -/
private noncomputable def mass (x : ℝ) (m : Mask) : ℝ :=
  match m.val with
  | 3 | 12 => x
  | 1 | 14 => x^2/2
  | 2 | 13 => 1
  | _ => 0

private theorem mask_cases : ∀ m : Mask, live m →
    m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by decide

private theorem eigen {x : ℝ} (hx : x^3 = x^2+2) (m : Mask) (hm : live m) :
    mass x (advance m false) + mass x (advance m true) = x * mass x m := by
  rcases mask_cases m hm with h|h|h|h|h|h|h|h <;> subst m
  all_goals first
    | change (0:ℝ)+0 = x*0
    | change x^2/2+x^2/2 = x*x
    | change x^2/2+1 = x*(x^2/2)
    | change 0+x = x*1
  all_goals nlinarith

/-- Exact exponential growth rate, with constants uniform in the length.
Apply at the root of x³=x²+2 in [3/2,2]. -/
theorem cubic_bounds {x : ℝ} (hx : x^3 = x^2+2) (lo : 3/2 ≤ x) (hi : x ≤ 2) (n : ℕ) :
    x^(n+1)/2 ≤ count 12 n ∧ (count 12 n : ℝ) ≤ x^(n+1) := by
  have bounds (k : ℕ) (m : Mask) (hm : live m) :
      (count m k : ℝ) ≤ x^k * mass x m ∧ x^k * mass x m ≤ 2*(count m k : ℝ) := by
    induction k generalizing m with
    | zero =>
      rcases mask_cases m hm with h|h|h|h|h|h|h|h <;> subst m <;>
        norm_num [count,ambiguous,mass,Bool.toNat] <;>
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr lo) (by linarith : 0≤x+3/2),
          mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0≤2+x)]
    | succ k ih =>
      have transLive : ∀ q : Mask, live q → ∀ b, live (advance q b) := by decide +kernel
      have left := ih _ (transLive m hm false)
      have right := ih _ (transLive m hm true)
      have ident : x^(k+1) * mass x m =
          x^k*mass x (advance m false) + x^k*mass x (advance m true) := by
        rw [← mul_add,eigen hx m hm,pow_succ]; ring
      rw [ident,count,Nat.cast_add]
      constructor <;> linarith [left.1,left.2,right.1,right.2]
  have base := bounds n 12 (by decide)
  change (count 12 n : ℝ) ≤ x^n*x ∧ x^n*x ≤ 2*(count 12 n : ℝ) at base
  rw [pow_succ]
  exact ⟨by linarith [base.2],base.1⟩

end Rule30InversePrefix
