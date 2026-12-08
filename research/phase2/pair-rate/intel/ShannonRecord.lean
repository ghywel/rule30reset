import OriginMean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Real-valued form of the kernel's integer cube inequality. The sum is
over the multiplicities of the actual adjacent-column words. Zero-mass
terms contribute zero under the standard convention for real logarithms. -/
namespace ShannonRecord
noncomputable section
open CubeBoundary (factors)

def weightedLog : Nat → (Nat → Nat) → ℝ
  | 0,_ => 0
  | k+1,m => weightedLog k m + (m k : ℝ) * Real.log (m k)

private theorem factor_pos (a : Nat) : 0 < a^a := by
  cases a with
  | zero => decide
  | succ n => exact Nat.pow_pos (by omega)

private theorem product_pos (k : Nat) (m : Nat → Nat) :
    0 < factors k (fun i => m i ^ m i) := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (factor_pos _)

theorem log_factors (k : Nat) (m : Nat → Nat) :
    Real.log (factors k (fun i => m i ^ m i) : ℝ) = weightedLog k m := by
  induction k with
  | zero => simp [factors,weightedLog]
  | succ k ih =>
    simp only [factors,weightedLog,Nat.cast_mul]
    rw [Real.log_mul (by exact_mod_cast (product_pos k m).ne')
      (by exact_mod_cast (factor_pos (m k)).ne'),ih,Nat.cast_pow,Real.log_pow]

/-- The Shannon entropy in bits of a word whose fibre sizes are m(i) on
2^n equally likely inputs: n - 2^(-n) times the sum of m log₂(m). -/
def wordBits (n k : Nat) (m : Nat → Nat) : ℝ :=
  n - weightedLog k m / ((2:ℝ)^n * Real.log 2)

theorem bits_of_integer (n w hits k : Nat) (m : Nat → Nat)
    (bound : 2^(n*2^n) ≤ 2^(2^n*w+hits) * factors k (fun i => m i ^ m i)) :
    wordBits n k m ≤ w + (hits:ℝ)/(2:ℝ)^n := by
  have raw : (2:ℝ)^(n*2^n) ≤ (2:ℝ)^(2^n*w+hits) * (factors k (fun i => m i ^ m i) : ℝ) := by
    exact_mod_cast bound
  have h := Real.log_le_log (by positivity) raw
  rw [Real.log_mul (by positivity) (by exact_mod_cast (product_pos k m).ne'),
    Real.log_pow,Real.log_pow,log_factors] at h
  push_cast at h
  dsimp [wordBits]
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pp : 0 < (2:ℝ)^n := by positivity
  field_simp
  nlinarith only [h]

def physicalMass (L : Nat) (i : Nat) : Nat :=
  ((CubeBoundary.tab (2*L+2) (fun _ => false) (PhysicalEntropy.label L)).fibre i).mass

/-- Bits in an actual fair adjacent-column word versus the finite average
of the ordinary single-flip historical first-hit indicators. Recentring
preserves each term's fair law. -/
theorem fair_pair_bits_le_reach (L : Nat) :
    wordBits (2*L+2) (4^(L+1)) (physicalMass L) ≤ (L+2:Nat) +
      ((CubeBoundary.sumx (2*L+2) (fun _ => false)
        (fun u => CubeBoundary.total L (PhysicalEntropy.hit L u)) : Nat) : ℝ) /
        (2:ℝ)^(2*L+2) :=
  bits_of_integer _ _ _ _ _ (PhysicalEntropy.entropy_reach L)

/-- The finite fair Shannon entropy is bounded by the western baseline plus
the mean of the maximum distance a single flip of the origin reaches west. -/
theorem fair_pair_bits_le_origin_record (L : Nat) :
    wordBits (2*L+2) (4^(L+1)) (physicalMass L) ≤ (L+2:Nat) +
      (CubeBoundary.sumx (2*L+2) (fun _ => false) (OriginMean.record L) : ℝ) /
        (2:ℝ)^(2*L+2) :=
  bits_of_integer _ _ _ _ _ (OriginMean.entropy_origin_record L)

end
end ShannonRecord
