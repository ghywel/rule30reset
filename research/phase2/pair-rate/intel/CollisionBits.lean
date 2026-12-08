import ShannonRecord

/-! Collision lower bound and the single-flip upper bound on the same physical
histogram. All probabilities here are from a finite fair cube. -/
namespace CollisionBits
noncomputable section

open CubeBoundary (Table Fibre total)
open ShannonRecord (physicalMass weightedLog wordBits)

private theorem sum_split (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem sum_point (k j : Nat) :
    total k (fun i => (decide (j=i)).toNat) = (decide (j<k)).toNat := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total,ih]
    by_cases eq : j=k
    · subst j; simp
    · by_cases lt : j<k <;> simp [eq,lt,show (j<k+1) ↔ j<k by omega]

/-- Every fair cube vertex contributes exactly once to its label's mass. -/
theorem mass_total {n : Nat} (T : Table n) (k : Nat) (cover : T.covered k) :
    total k (fun i => (T.fibre i).mass) = 2^n := by
  induction T with
  | leaf j =>
    change total k (fun i => (decide (j=i)).toNat) = 1
    have hj : j<k := cover
    rw [sum_point,decide_eq_true hj]; rfl
  | fork a b ha hb =>
    simp only [Table.fibre,Fibre.mass,sum_split,ha cover.1,hb cover.2,Nat.pow_succ,Nat.mul_two]

def squares (k : Nat) (m : Nat → Nat) := total k (fun i => m i * m i)

private theorem mass_le_squares (k : Nat) (m : Nat → Nat) : total k m ≤ squares k m := by
  unfold squares
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h : m k ≤ m k * m k := by
      cases q : m k with
      | zero => simp
      | succ j => rw [Nat.mul_succ]; omega
    exact Nat.add_le_add ih h

private theorem tangent (j : Nat) (a : ℝ) (ha : 0<a) :
    (j:ℝ) * Real.log j ≤ j * Real.log a + (j:ℝ) * j / a - j := by
  by_cases zero : j=0
  · simp [zero]
  have hj : 0<(j:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero zero)
  have logbound := Real.log_le_sub_one_of_pos (div_pos hj ha)
  rw [Real.log_div hj.ne' ha.ne'] at logbound
  have step := mul_le_mul_of_nonneg_left logbound hj.le
  rw [mul_sub,mul_sub,mul_one, ←mul_div_assoc] at step
  linarith

private theorem histogram_tangent (k : Nat) (m : Nat → Nat) (a : ℝ) (ha : 0<a) :
    weightedLog k m ≤ (total k m : ℝ) * Real.log a + (squares k m:ℝ)/a - total k m := by
  unfold squares
  induction k with
  | zero => simp [weightedLog,total]
  | succ k ih =>
    simp only [weightedLog,total,Nat.cast_add,Nat.cast_mul,add_mul,add_div]
    linarith [tangent (m k) a ha]

/-- Log of the ordinary full-word collision mass provides a lower
Shannon bound. The offset b changes the chosen normalization exactly. -/
theorem histogram_collision_lower (n k b : Nat) (m : Nat → Nat)
    (norm : total k m = 2^n) :
    -Real.log ((squares k m : ℝ)/(2:ℝ)^b) / Real.log 2 ≤
      wordBits n k m - (2*(n:ℝ)-b) := by
  have qpos : 0 < (squares k m:ℝ) := by
    have h := mass_le_squares k m
    rw [norm] at h
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) h)
  have masspos : 0 < (2:ℝ)^n := by positivity
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := histogram_tangent k m ((squares k m:ℝ)/(2:ℝ)^n) (div_pos qpos masspos)
  rw [norm,Nat.cast_pow,Nat.cast_ofNat,Real.log_div qpos.ne' masspos.ne',Real.log_pow] at h
  have cancel : (squares k m:ℝ) / ((squares k m:ℝ)/(2:ℝ)^n) = (2:ℝ)^n := by
    field_simp
  rw [cancel] at h
  unfold wordBits
  rw [Real.log_div qpos.ne' (by positivity),Real.log_pow]
  field_simp
  nlinarith only [h]

theorem physical_total (L : Nat) :
    total (4^(L+1)) (physicalMass L) = 2^(2*L+2) :=
  mass_total _ _ (CubeBoundary.tab_covered _ _ _ _ (fun _ => PhysicalEntropy.encode_lt ..))

/-- The mask agreement probability expressed by the physical multiplicities.
For n=L+1 physical samples, the denominator is 2^(3n−1). -/
def maskCollision (L : Nat) : ℝ :=
  (squares (4^(L+1)) (physicalMass L):ℝ)/(2:ℝ)^(3*L+2)

def excess (L : Nat) : ℝ :=
  wordBits (2*L+2) (4^(L+1)) (physicalMass L) - (L+2:Nat)

theorem collision_le_excess (L : Nat) :
    -Real.log (maskCollision L) / Real.log 2 ≤ excess L := by
  have h := histogram_collision_lower (2*L+2) _ (3*L+2) _ (physical_total L)
  unfold maskCollision excess
  push_cast at *
  linarith

/-- The collision loss, actual Shannon excess and mean of one physical
single-bit historical record, together at every finite observation length. -/
theorem collision_entropy_record (L : Nat) :
    -Real.log (maskCollision L) / Real.log 2 ≤ excess L ∧
    excess L ≤ (CubeBoundary.sumx (2*L+2) (fun _ => false) (OriginMean.record L):ℝ)
      / (2:ℝ)^(2*L+2) := by
  refine ⟨collision_le_excess L,?_⟩
  unfold excess
  linarith [ShannonRecord.fair_pair_bits_le_origin_record L]

end
end CollisionBits
