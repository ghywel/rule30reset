import FirstHitLower

/-! Several eastern sources can first reach the target on the same tick.
Each first arrival pairs two inputs with one forecast error between them
(`FirstHitLower.paired_errors`). Counting every error once for each arrival
it serves and applying Cauchy–Schwarz gives, for any predictor of the target
from its western past and any finite list of sources,

  (Σ D)² + 2·(Σ miss)·(Σ D) ≤ 4·(Σ miss)·(Σ D²),

where D counts the listed sources first arriving on an input. With one
source this is `FirstHitLower.finite_forecast_bound`. -/
namespace ArrivalMultiplicity

open FlipRecord (Row flip shifted)
open FirstHitLower (arrival misses occurred window paired_errors arrival_involution sum_flip)
open CubeBoundary (sumx total flipBit write)

/-- Upstream `flip_window` is private; the same three-line proof. -/
theorem flip_window (base : Row) {m j : Nat} (hj : j<m) (u : CubeBoundary.Row) :
    window base m (flipBit u j) = flip (window base m u) j := by
  funext p
  by_cases pos : 0≤p ∧ p<(m:Int)
  · by_cases target : p=(j:Int)
    · subst p; simp [window,flipBit,write,FlipRecord.flip,hj]
    · simp [window,flipBit,write,FlipRecord.flip,pos,target,
        show p.toNat≠j by omega]
  · have h : p ≠ (j:Int) := by omega
    simp [window,FlipRecord.flip,pos,h]

theorem occurred_le (x : Row) (t j : Nat) : occurred x t j ≤ 1 := by
  classical
  by_cases h : arrival (shifted x j) t j <;> simp [occurred, h]

theorem misses_le (x : Row) (t : Nat) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    misses x t F ≤ 1 := by
  unfold misses
  exact Bool.toNat_le _

theorem sumx_mul (n : Nat) (x : CubeBoundary.Row) (c : Nat) (f : CubeBoundary.Row → Nat) :
    sumx n x (fun u => c * f u) = c * sumx n x f := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [sumx, ih, Nat.mul_add]

theorem sumx_total (n : Nat) (x : CubeBoundary.Row) (k : Nat) (f : Nat → CubeBoundary.Row → Nat) :
    sumx n x (fun u => total k (fun i => f i u)) = total k (fun i => sumx n x (f i)) := by
  induction k with
  | zero =>
    show sumx n x (fun _ => 0) = 0
    rw [CubeBoundary.sumx_const]; simp
  | succ k ih =>
    show sumx n x (fun u => total k (fun i => f i u) + f k u) = total k (fun i => sumx n x (f i)) + sumx n x (f k)
    rw [CubeBoundary.sumx_add, ih]

theorem total_mul (k c : Nat) (f : Nat → Nat) : total k f * c = total k (fun i => f i * c) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.add_mul, ih]

theorem total_le (k : Nat) (f : Nat → Nat) (h : ∀ i, f i ≤ 1) : total k f ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total]; have := h k; omega

/-- One source: twice the errors it pairs equal its arrival count. -/
theorem pair_sum (base : Row) (m t j : Nat) (pos : 0<j) (hj : j<m) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    2 * sumx m x (fun u => occurred (window base m u) t j * misses (window base m u) t F) =
      sumx m x (fun u => occurred (window base m u) t j) := by
  classical
  have inv : ∀ u, occurred (window base m (flipBit u j)) t j = occurred (window base m u) t j := by
    intro u
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · have hit' : arrival (shifted (flip (window base m u) j) j) t j :=
        (arrival_involution _ t j pos).mpr hit
      simp [occurred, hit, hit']
    · have hit' : ¬ arrival (shifted (flip (window base m u) j) j) t j :=
        fun h => hit ((arrival_involution _ t j pos).mp h)
      simp [occurred, hit, hit']
  have pt : ∀ u, occurred (window base m u) t j * misses (window base m u) t F +
      occurred (window base m u) t j * misses (window base m (flipBit u j)) t F =
      occurred (window base m u) t j := by
    intro u
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · have pe := paired_errors pos F hit
      simp only [occurred, hit, ite_true, Nat.one_mul]
      exact pe
    · simp [occurred, hit]
  have swap : sumx m x (fun u => occurred (window base m u) t j * misses (window base m (flipBit u j)) t F) =
      sumx m x (fun u => occurred (window base m u) t j * misses (window base m u) t F) := by
    rw [← sum_flip m j hj x (fun u => occurred (window base m u) t j * misses (window base m u) t F)]
    apply CubeBoundary.sumx_congr
    intro u
    rw [inv u]
  have tot := CubeBoundary.sumx_congr m x pt
  rw [CubeBoundary.sumx_add, swap] at tot
  omega

/-- Pointwise inequality behind Cauchy–Schwarz for a zero-one weight. -/
theorem point_cs (p q d e : Nat) (he : e ≤ 1) :
    2 * p * q * (d * e) ≤ p * p * e + q * q * (d * d * e) := by
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · have : e = 0 := by omega
    subst this; simp
  · have : e = 1 := by omega
    subst this
    simp only [Nat.mul_one]
    -- 2·p·(q·d) ≤ p·p + (q·d)·(q·d)
    have key : ∀ a b : Nat, 2 * a * b ≤ a * a + b * b := by
      intro a b
      rcases Nat.le_total a b with hab | hab
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm c a]
        omega
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm c b]
        omega
    have := key p (q * d)
    calc 2 * p * q * d = 2 * p * (q * d) := by simp only [Nat.mul_assoc]
      _ ≤ p * p + q * d * (q * d) := this
      _ = p * p + q * q * (d * d) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm d q d]

/-- Cauchy–Schwarz on the cube for a zero-one weight e and a bounded d. -/
theorem cube_cs (n : Nat) (x : CubeBoundary.Row) (d e : CubeBoundary.Row → Nat) (K : Nat)
    (he : ∀ u, e u ≤ 1) (hd : ∀ u, d u ≤ K) :
    sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u) ≤
      sumx n x e * sumx n x (fun u => d u * d u * e u) := by
  have gen : ∀ p q : Nat, 2 * p * q * sumx n x (fun u => d u * e u) ≤
      p * p * sumx n x e + q * q * sumx n x (fun u => d u * d u * e u) := by
    intro p q
    rw [← sumx_mul, ← sumx_mul, ← sumx_mul, ← CubeBoundary.sumx_add]
    exact CubeBoundary.sumx_le n x (fun u => point_cs p q (d u) (e u) (he u))
  have h := gen (sumx n x (fun u => d u * e u)) (sumx n x e)
  rcases Nat.eq_zero_or_pos (sumx n x e) with h0 | hpos
  · have small : sumx n x (fun u => d u * e u) ≤ sumx n x (fun u => K * e u) :=
      CubeBoundary.sumx_le n x (fun u => Nat.mul_le_mul_right (e u) (hd u))
    rw [sumx_mul, h0, Nat.mul_zero] at small
    have z : sumx n x (fun u => d u * e u) = 0 := by omega
    rw [z]; simp
  · -- h : 2·S1·S0·S1 ≤ S1·S1·S0 + S0·S0·S2, so S0·(S1·S1) ≤ S0·(S0·S2)
    have h' : sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u)) ≤
        sumx n x e * (sumx n x e * sumx n x (fun u => d u * d u * e u)) := by
      have e1 : 2 * sumx n x (fun u => d u * e u) * sumx n x e * sumx n x (fun u => d u * e u) =
          2 * (sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u))) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have e2 : sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u) * sumx n x e =
          sumx n x e * (sumx n x (fun u => d u * e u) * sumx n x (fun u => d u * e u)) := by
        simp only [Nat.mul_comm]
      have e3 : sumx n x e * sumx n x e * sumx n x (fun u => d u * d u * e u) =
          sumx n x e * (sumx n x e * sumx n x (fun u => d u * d u * e u)) := by
        simp only [Nat.mul_assoc]
      rw [e1, e2, e3] at h
      omega
    exact Nat.le_of_mul_le_mul_left h' hpos

theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ i, i < k → f i = g i) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem two_total (k : Nat) (f : Nat → Nat) : 2 * total k f = total k (fun i => 2 * f i) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, Nat.mul_add, ih]

/-- **Multiplicity forecast bound.** For every exterior, every predictor of
the target from its whole western past and every list of k valid eastern
sources, with D the number of listed sources first arriving at tick t+1 and
e the predictor's error indicator, summed over the free cube:
(ΣD)² + 2·(Σe)·(ΣD) ≤ 4·(Σe)·(ΣD²). -/
theorem multiplicity_forecast_bound (base : Row) (m t k : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i<m) :
    sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) +
      2 * sumx m x (fun u => misses (window base m u) t F) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) ≤
      4 * sumx m x (fun u => misses (window base m u) t F) *
        sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
          total k (fun i => occurred (window base m u) t (source i))) := by
  -- names for the four sums
  have hD : ∀ u, total k (fun i => occurred (window base m u) t (source i)) ≤ k :=
    fun u => total_le k _ (fun i => occurred_le _ t _)
  have he : ∀ u, misses (window base m u) t F ≤ 1 := fun u => misses_le _ t F
  -- 2·Σ D·e = Σ D
  have half : 2 * sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      misses (window base m u) t F) =
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) := by
    have step1 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        misses (window base m u) t F) =
        total k (fun i => sumx m x (fun u => occurred (window base m u) t (source i) *
          misses (window base m u) t F)) := by
      rw [← sumx_total]
      apply CubeBoundary.sumx_congr
      intro u
      rw [total_mul]
    rw [step1, two_total, sumx_total]
    apply total_congr
    intro i hi
    exact pair_sum base m t (source i) (valid i hi).1 (valid i hi).2 x F
  -- Σ D²e + Σ D ≤ Σ D·e + Σ D²
  have shift : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        total k (fun i => occurred (window base m u) t (source i)) * misses (window base m u) t F) +
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) ≤
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        misses (window base m u) t F) +
      sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
        total k (fun i => occurred (window base m u) t (source i))) := by
    rw [← CubeBoundary.sumx_add, ← CubeBoundary.sumx_add]
    apply CubeBoundary.sumx_le
    intro u
    have hu := he u
    rcases Nat.lt_or_ge (misses (window base m u) t F) 1 with h0 | h1
    · have z : misses (window base m u) t F = 0 := by omega
      rw [z]
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.le_mul_self _
    · have o : misses (window base m u) t F = 1 := by omega
      rw [o]
      simp only [Nat.mul_one]
      omega
  have cs := cube_cs m x (fun u => total k (fun i => occurred (window base m u) t (source i)))
    (fun u => misses (window base m u) t F) k he hD
  -- abbreviations as plain numbers for the final arithmetic
  generalize hS0 : sumx m x (fun u => misses (window base m u) t F) = S0 at *
  generalize hS1 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      misses (window base m u) t F) = S1 at *
  generalize hS2 : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      total k (fun i => occurred (window base m u) t (source i)) * misses (window base m u) t F) = S2 at *
  generalize hSD : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i))) = SD at *
  generalize hSDD : sumx m x (fun u => total k (fun i => occurred (window base m u) t (source i)) *
      total k (fun i => occurred (window base m u) t (source i))) = SDD at *
  -- now: half : 2*S1 = SD; shift : S2 + SD ≤ S1 + SDD; cs : S1*S1 ≤ S0*S2
  subst half
  have a1 : 2 * S1 * (2 * S1) = 4 * (S1 * S1) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have a2 : 2 * S0 * (2 * S1) = 4 * (S0 * S1) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have a3 : 4 * S0 * SDD = 4 * (S0 * SDD) := by simp only [Nat.mul_assoc]
  have b1 : S2 + S1 ≤ SDD := by omega
  have b2 : S0 * S2 + S0 * S1 ≤ S0 * SDD := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S0 b1
  rw [a1, a2, a3]
  omega

end ArrivalMultiplicity
