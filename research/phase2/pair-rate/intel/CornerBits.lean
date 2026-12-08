import EastDependence
import CornerDeficit

/-! A split into a singleton and a three-element face leaves positive
conditional dependence. Each such face contributes log₂(27/16) before
normalizing by the number of fair seed assignments. -/
namespace CornerBits
noncomputable section
open CubeBoundary (Table total factors)
open ShannonRecord (weightedLog)

private theorem factor_pos (n : Nat) : 0 < n^n := by
  cases n with
  | zero => decide
  | succ k => exact Nat.pow_pos (by omega)

private theorem product_pos (k : Nat) (m : Nat → Nat) :
    0 < factors k (fun i => m i ^ m i) := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (factor_pos _)

def faceLog : ℝ := Real.log 27 - Real.log 16

theorem faceLog_pos : 0 < faceLog := by
  exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

theorem log_deficit (k e q : Nat) (m : Nat → Nat)
    (h : 2^e * 27^q ≤ factors k (fun i => m i^m i) * 16^q) :
    (q:ℝ)*faceLog ≤ weightedLog k m - (e:ℝ)*Real.log 2 := by
  have realBound : (2:ℝ)^e * (27:ℝ)^q ≤ (factors k (fun i => m i^m i):ℝ) * (16:ℝ)^q := by
    exact_mod_cast h
  have logs := Real.log_le_log (by positivity) realBound
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by exact_mod_cast (product_pos k m).ne') (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,ShannonRecord.log_factors] at logs
  unfold faceLog
  linarith only [logs]

theorem table_deficit {n : Nat} (a : Table n) (k : Nat) :
    (total k (fun i => CornerDeficit.triples (a.fibre i)) : ℝ) * faceLog ≤
      weightedLog k (fun i => (a.fibre i).mass) -
      (total k (fun i => (a.fibre i).edges):ℝ)*Real.log 2 :=
  log_deficit _ _ _ _ (CornerDeficit.word_deficit a k)

/-- Apply the integer physical-edge certificate without a change of units.
There are 2^(2L+2) fair starts and at least 2^L favourable four-seed faces. -/
theorem physical_of_product (L : Nat)
    (certificate : 2^(EastDependence.inside L) * 27^(2^L) ≤
      factors (4^(L+1)) (fun i => ShannonRecord.physicalMass L i ^ ShannonRecord.physicalMass L i)
          * 16^(2^L)) :
    (2:ℝ)^L * faceLog / ((2:ℝ)^(2*L+2)*Real.log 2) ≤ EastDependence.posteriorDependence L := by
  have h := log_deficit _ _ _ _ certificate
  push_cast at h
  unfold EastDependence.posteriorDependence
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (2:ℝ)^(2*L+2)*((2:ℝ)^(2*L+2)*Real.log 2) by positivity)]

end
end CornerBits
