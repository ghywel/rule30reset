import FirstHitMean
import ShannonRecord

/-! Conditional Shannon entropy of the next *physical* target given its
actual adjacent-pair word. A majority predictor and the binary Shannon
chord convert the one-origin record gain into a finite entropy lower bound. -/
namespace ForecastBits
noncomputable section
open CubeBoundary (Row sumx total)
open FirstHitLower (past misses)
open PhysicalEntropy (row encode)
open Ruliology.CellularAutomata.Rule30Realization (evol)

private theorem sum_exchange (n k : Nat) (x : Row) (f : Row → Nat → Nat) :
    sumx n x (fun u => total k (f u)) = total k (fun i => sumx n x (fun u => f u i)) := by
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    change sumx n x (fun u => total k (f u) + f u k) = _
    rw [CubeBoundary.sumx_add,ih]; rfl

private theorem point (k j c : Nat) :
    total k (fun i => if j=i then c else 0) = if j<k then c else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih]
    by_cases eq : j=k
    · subst k; simp
    · by_cases lt : j<k <;> simp [eq,lt,show (j<k+1) ↔ j<k by omega]

def count (n : Nat) (x : Row) (code : Row → Nat) (next : Row → Bool) (i : Nat) (b : Bool) :=
  sumx n x (fun u => if code u=i ∧ next u=b then 1 else 0)

def majority (m : Nat → Bool → Nat) (i : Nat) : Bool := decide (m i false ≤ m i true)

/-- Error count of the majority decision on each actual observed-past fibre. -/
theorem majority_count (n k : Nat) (x : Row) (code : Row → Nat) (next : Row → Bool)
    (cover : ∀ u, code u<k) :
    let m := count n x code next
    sumx n x (fun u => (decide (majority m (code u) ≠ next u)).toNat) =
      total k (fun i => min (m i false) (m i true)) := by
  dsimp only
  let m := count n x code next
  let e := fun u => (decide (majority m (code u) ≠ next u)).toNat
  let f := fun u i => if code u=i then e u else 0
  have h (u : Row) : e u = total k (f u) := by
    dsimp only [f]
    rw [point,ite_eq_left (cover u)]
  change sumx n x e = _
  rw [CubeBoundary.sumx_congr n x h,sum_exchange]
  congr 1
  funext i
  by_cases le : m i false ≤ m i true
  · rw [Nat.min_eq_left le]
    apply CubeBoundary.sumx_congr
    intro u
    by_cases eq : code u=i <;> cases b : next u <;>
      simp [f,e,majority,eq,b,le]
  · rw [Nat.min_eq_right (by omega : m i true ≤ m i false)]
    apply CubeBoundary.sumx_congr
    intro u
    by_cases eq : code u=i <;> cases b : next u <;>
      simp [f,e,majority,eq,b,le]

def pastCode (t : Nat) (z : Fin (t+1) → {p : Int // p≤0} → Bool) :=
  encode (t+1) (fun i => if h : i<t+1 then
    (z ⟨i,h⟩ ⟨-1,by decide⟩, z ⟨i,h⟩ ⟨0,by decide⟩) else (false,false))

def inputCode (t : Nat) (u : Row) := pastCode t (past (row (t+1) u) t)
def inputNext (t : Nat) (u : Row) := evol (row (t+1) u) (t+1) 0
def dimension (t : Nat) := 2*(t+1)+2
def words (t : Nat) := 4^(t+1)
def physical (t : Nat) (x : Row) := count (dimension t) x (inputCode t) (inputNext t)
def minorities (t : Nat) (x : Row) :=
  total (words t) (fun i => min (physical t x i false) (physical t x i true))

/-- The next colour at tick t+1 with exactly ticks 0,…,t of paired past. -/
theorem gain_le_mistakes (t : Nat) (x : Row) :
    sumx (dimension t) x (OriginMean.record (t+1)) ≤
      sumx (dimension t) x (FirstHitMean.previous t) + (t+1)*(2*minorities t x) := by
  let F := fun z => majority (physical t x) (pastCode t z)
  have h := FirstHitMean.origin_record_forecast t x F
  dsimp only at h
  have cols := majority_count (dimension t) (words t) x (inputCode t) (inputNext t)
    (fun _ => PhysicalEntropy.encode_lt ..)
  dsimp only at cols
  change sumx (dimension t) x (fun u => misses (row (t+1) u) t F) = minorities t x at cols
  change sumx (dimension t) x _ ≤ sumx (dimension t) x _ +
    (t+1)*(2*sumx (dimension t) x (fun u => misses (row (t+1) u) t F)) at h
  rwa [cols] at h

def mlog (a : Nat) : ℝ := a * Real.log a

/-- Number of bits contributed by a fibre of size a+b, before dividing by
the number of fair inputs. The zero-mass contribution is zero. -/
def splitBits (a b : Nat) : ℝ := (mlog (a+b) - mlog a - mlog b) / Real.log 2

private theorem power_pos (a : Nat) : 0<a^a := by
  cases a with
  | zero => decide
  | succ n => exact Nat.pow_pos (by omega)

theorem minority_chord (a b : Nat) : (2*min a b : Nat) ≤ splitBits a b := by
  have raw : (2:ℝ)^(2*min a b) * (a:ℝ)^a * (b:ℝ)^b ≤ ((a+b:Nat):ℝ)^(a+b) := by
    exact_mod_cast CubeBoundary.merge a b
  have ha : 0<(a:ℝ)^a := by exact_mod_cast power_pos a
  have hb : 0<(b:ℝ)^b := by exact_mod_cast power_pos b
  have h := Real.log_le_log (by positivity) raw
  rw [Real.log_mul (by positivity) hb.ne',Real.log_mul (by positivity) ha.ne',
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  unfold splitBits mlog
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  linarith only [h]

def sumBits : Nat → (Nat → Bool → Nat) → ℝ
  | 0,_ => 0
  | k+1,m => sumBits k m + splitBits (m k false) (m k true)

private theorem sum_chord (k : Nat) (m : Nat → Bool → Nat) :
    ((2*total k (fun i => min (m i false) (m i true)) : Nat):ℝ) ≤ sumBits k m := by
  induction k with
  | zero => simp [sumBits,total]
  | succ k ih =>
    simp only [total,Nat.mul_add,Nat.cast_add,sumBits]
    exact add_le_add ih (minority_chord ..)

/-- Conditional Shannon entropy in bits computed directly from the counts
of white/black next answers in each adjacent-pair past word. -/
def conditionalBits (t : Nat) (x : Row) : ℝ := sumBits (words t) (physical t x) / (2:ℝ)^(dimension t)

def fairMean (t : Nat) (x : Row) (f : Row → Nat) : ℝ :=
  (sumx (dimension t) x f : ℝ) / (2:ℝ)^(dimension t)

/-- Mean westward gain of one actual flipped site versus the Shannon
uncertainty of the next physical centre given precisely its paired past. -/
theorem mean_record_gain_le_conditional (t : Nat) (x : Row) :
    fairMean t x (OriginMean.record (t+1)) - fairMean t x (FirstHitMean.previous t) ≤
      (t+1:Nat) * conditionalBits t x := by
  have h : (sumx (dimension t) x (OriginMean.record (t+1)) : ℝ) ≤
      (sumx (dimension t) x (FirstHitMean.previous t) : ℝ) +
      (t+1:Nat)*((2*minorities t x : Nat):ℝ) := by
    exact_mod_cast gain_le_mistakes t x
  have chord := sum_chord (words t) (physical t x)
  change ((2*minorities t x : Nat):ℝ) ≤ _ at chord
  have mult := mul_le_mul_of_nonneg_left chord (show 0≤((t+1:Nat):ℝ) by positivity)
  unfold fairMean conditionalBits
  rw [←sub_div,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (by positivity)).2 (by linarith only [h,mult])

end
end ForecastBits
