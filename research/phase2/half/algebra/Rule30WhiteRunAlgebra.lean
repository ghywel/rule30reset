module

public import Ruliology.CellularAutomata.Rule30BulkStationaryDensity
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# White-run preimage algebra and table-free unrestricted bulk density bounds in Rule 30

Every theorem in this module holds for every initial row `x : Int → Bool`, every starting column
`p : Int`, every starting age `S : Nat`, and every finite stationary rectangle of width `K` and
duration `N`, with no white-run exclusion hypothesis, no exterior margin, and no large finite
certificate table.

1. Exact local conservation laws (3-bit and 4-bit checks):
   * `bulk_imbalance_exact`: `|2 B + Z(000) - K N - Z(100)| ≤ K + N`.
   * `bulk_empty_event_balance`: `|5 B + 3 Z(000) + Z(101) - 3 K N| ≤ 2 K + 5 N`, together with
     `bulk_empty_event_balance_shifted` (`2 K + 2 N`) and the table-free three-fifths ceiling
     `bulk_three_fifths_table_free`: `5 B ≤ 3 K N + 2 K + 2 N`.
   * `bulk_run_balance_width4`: `|Z(1100) - Z(1001)| ≤ K + N`.
   * `bulk_two_law_nonneg`: `|Z(0000) + 6 Z(1000) + 2 Z(101) + 5 Z(1001) - K N| ≤ 9 K + 16 N`.

2. Exact all-length white-run preimage hierarchy (all `m ≥ 2`):
   * `zeroRun_preimage_pointwise`, `zeroRun_preimage_row`, and `zeroRun_preimage_bulk`:
     `Z(0^m)` at tick `t + 1` decomposes identically into `Z(0^{m+2}) + Z(1^{m+1}) + Z(1^m 0 1)`
     at tick `t`.

3. Table-free unrestricted all-`r` white-run price families (each proved via a uniform
   finite-state black-run potential and exact `Z(0^m)` telescoping):
   * `even_odd_zeroRun_ineq` (`r ≥ 1`), `unrestricted_white_run_price_three` (`r ≥ 2`, floor
     `3 / (r + 4)` with free `(r - 2) Z(101)` bonus), and `unrestricted_five_white_price`
     (`r = 2`: `K N ≤ 2 B + Z(0^5) + Z(0^5 1) + O(K + N)`).
   * `oneRun4_le_three_1001` (64-case check), `unrestricted_white_run_price_five` (`r ≥ 3`,
     limiting floor `5 / (r + 9)` with free `Z(101)` and `Z(10001)` bonuses), and
     `unrestricted_white_run_price_five_simple`.
   * Newborn/inherited word-splitting bounds (at most 256 cases each) giving
     `unrestricted_white_run_price_eight_17` (`r ≥ 8`, limiting floor `8 / (r + 17)`) and
     `unrestricted_white_run_price_eight_16` (`r ≥ 25`, limiting floor `8 / (r + 16)`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteRunAlgebra

set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ)
open Rule30BulkStationaryDensity (score pooled score_congr score_append score_upper)

/-! ### Word predicates and rectangle counters -/

/-- `true` iff `row (i + j) = false` for every `0 ≤ j < m`. -/
def isZeroRun : Nat → (Int → Bool) → Int → Bool
  | 0, _, _ => true
  | m + 1, row, i => !row (i + (m : Int)) && isZeroRun m row i

/-- `true` iff `row (i + j) = true` for every `0 ≤ j < m`. -/
def isOneRun : Nat → (Int → Bool) → Int → Bool
  | 0, _, _ => true
  | m + 1, row, i => row (i + (m : Int)) && isOneRun m row i

/-- `true` iff `row` displays `1^m 0 1` starting at `i`. -/
def isOneRun01 (m : Nat) (row : Int → Bool) (i : Int) : Bool :=
  isOneRun m row i && !row (i + (m : Int)) && row (i + (m : Int) + 1)

/-- `true` iff `row` displays `0^m 1` starting at `i`. -/
def isZeroRun1 (m : Nat) (row : Int → Bool) (i : Int) : Bool :=
  isZeroRun m row i && row (i + (m : Int))

/-- `true` iff `row` displays `1 0^m 1` starting at `i`. -/
def is1ZeroRun1 (m : Nat) (row : Int → Bool) (i : Int) : Bool :=
  row i && isZeroRun m row (i + 1) && row (i + (m : Int) + 1)

/-- `100` starting at `i`. -/
def is100 (row : Int → Bool) (i : Int) : Bool :=
  row i && !row (i + 1) && !row (i + 2)

/-- `101` starting at `i`. -/
def is101 (row : Int → Bool) (i : Int) : Bool :=
  row i && !row (i + 1) && row (i + 2)

/-- `1000` starting at `i`. -/
def is1000 (row : Int → Bool) (i : Int) : Bool :=
  row i && !row (i + 1) && !row (i + 2) && !row (i + 3)

/-- `1001` starting at `i`. -/
def is1001 (row : Int → Bool) (i : Int) : Bool :=
  row i && !row (i + 1) && !row (i + 2) && row (i + 3)

/-- `1100` starting at `i`. -/
def is1100 (row : Int → Bool) (i : Int) : Bool :=
  row i && row (i + 1) && !row (i + 2) && !row (i + 3)

/-- `10001` starting at `i`. -/
def is10001 (row : Int → Bool) (i : Int) : Bool :=
  row i && !row (i + 1) && !row (i + 2) && !row (i + 3) && row (i + 4)

/-- Number of columns `j < K` where `P row (p + j) = true`. -/
def rowCount (P : (Int → Bool) → Int → Bool) (row : Int → Bool) (p : Int) (K : Nat) : Nat :=
  score (fun j => P row (p + (j : Int))) K

/-- Sum of `rowCount P` over ticks `S, …, S + N - 1`. -/
def bulkCount (P : (Int → Bool) → Int → Bool) (x : Int → Bool) (p : Int) (S K : Nat) :
    Nat → Nat
  | 0 => 0
  | n + 1 => bulkCount P x p S K n + rowCount P (evol x (S + n)) p K

private def bulkCountT (P : (Int → Bool) → Nat → Int → Bool) (x : Int → Bool) (p : Int)
    (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bulkCountT P x p S K n + score (fun j => P x (S + n) (p + (j : Int))) K

private theorem bulkCount_eq_bulkCountT (P : (Int → Bool) → Int → Bool) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    bulkCount P x p S K N = bulkCountT (fun y t i => P (evol y t) i) x p S K N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [bulkCount, bulkCountT, rowCount, ih]

private theorem pooled_eq_bulkCount (x : Int → Bool) (p : Int) (S K N : Nat) :
    pooled x p S K N = bulkCount (fun row i => row i) x p S K N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [pooled, bulkCount, rowCount, ih]

private theorem rowCount_shift_one (P : (Int → Bool) → Int → Bool) (row : Int → Bool)
    (p : Int) (K : Nat) :
    (rowCount P row p K : Int) - 1 ≤ (rowCount P row (p + 1) K : Int) ∧
    (rowCount P row (p + 1) K : Int) ≤ (rowCount P row p K : Int) + 1 := by
  have h1 : score (fun j => P row (p + (j : Int))) (K + 1) =
      score (fun j => P row (p + (j : Int))) K + (P row (p + (K : Int))).toNat := rfl
  have h2 : score (fun j => P row (p + (j : Int))) (1 + K) =
      score (fun j => P row (p + (j : Int))) 1 +
      score (fun j => P row (p + ((1 + j : Nat) : Int))) K :=
    score_append (fun j => P row (p + (j : Int))) 1 K
  have hcongr : score (fun j => P row (p + ((1 + j : Nat) : Int))) K =
      score (fun j => P row (p + 1 + (j : Int))) K := by
    apply score_congr; intro j _; rw [show p + ((1 + j : Nat) : Int) = p + 1 + (j : Int) by omega]
  have hlen : K + 1 = 1 + K := by omega
  have hfirst : score (fun j => P row (p + (j : Int))) 1 = (P row p).toNat := by simp [score]
  have hb0 : (P row p).toNat ≤ 1 := by cases P row p <;> decide
  have hbK : (P row (p + (K : Int))).toNat ≤ 1 := by cases P row (p + (K : Int)) <;> decide
  unfold rowCount
  rw [hlen] at h1
  rw [h2, hcongr, hfirst] at h1
  omega

private theorem rowCount_shift_nat (P : (Int → Bool) → Int → Bool) (row : Int → Bool)
    (p : Int) (d K : Nat) :
    (rowCount P row p K : Int) - (d : Int) ≤ (rowCount P row (p + (d : Int)) K : Int) ∧
    (rowCount P row (p + (d : Int)) K : Int) ≤ (rowCount P row p K : Int) + (d : Int) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := rowCount_shift_one P row (p + (d : Int)) K
    rw [show p + ((d + 1 : Nat) : Int) = p + (d : Int) + 1 by omega]
    omega

private theorem rowCount_shift (P : (Int → Bool) → Int → Bool) (row : Int → Bool)
    (p d : Int) (K : Nat) :
    (rowCount P row p K : Int) - (d.natAbs : Int) ≤ (rowCount P row (p + d) K : Int) ∧
    (rowCount P row (p + d) K : Int) ≤ (rowCount P row p K : Int) + (d.natAbs : Int) := by
  by_cases hd : 0 ≤ d
  · have h := rowCount_shift_nat P row p d.natAbs K
    rw [show p + (d.natAbs : Int) = p + d by omega] at h; exact h
  · have h := rowCount_shift_nat P row (p + d) d.natAbs K
    rw [show p + d + (d.natAbs : Int) = p by omega] at h; omega

private theorem bulkCountT_shift (P : (Int → Bool) → Nat → Int → Bool) (x : Int → Bool)
    (p d : Int) (S K N : Nat) :
    (bulkCountT P x p S K N : Int) - (d.natAbs : Int) * (N : Int) ≤
      (bulkCountT P x (p + d) S K N : Int) ∧
    (bulkCountT P x (p + d) S K N : Int) ≤
      (bulkCountT P x p S K N : Int) + (d.natAbs : Int) * (N : Int) := by
  induction N with
  | zero => simp [bulkCountT]
  | succ N ih =>
    have hrow := rowCount_shift (fun _ i => P x (S + N) i) (evol x (S + N)) p d K
    simp only [rowCount] at hrow
    simp only [bulkCountT]
    have hmul : (d.natAbs : Int) * ((N + 1 : Nat) : Int) =
        (d.natAbs : Int) * (N : Int) + (d.natAbs : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    omega

private theorem bulkCount_shift (P : (Int → Bool) → Int → Bool) (x : Int → Bool)
    (p d : Int) (S K N : Nat) :
    (bulkCount P x p S K N : Int) - (d.natAbs : Int) * (N : Int) ≤
      (bulkCount P x (p + d) S K N : Int) ∧
    (bulkCount P x (p + d) S K N : Int) ≤
      (bulkCount P x p S K N : Int) + (d.natAbs : Int) * (N : Int) := by
  simpa only [bulkCount_eq_bulkCountT] using
    bulkCountT_shift (fun y t i => P (evol y t) i) x p d S K N

private theorem bulkCountT_append_time (P : (Int → Bool) → Nat → Int → Bool) (x : Int → Bool)
    (p : Int) (S K A B : Nat) :
    bulkCountT P x p S K (A + B) = bulkCountT P x p S K A + bulkCountT P x p (S + A) K B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Nat.add_succ, bulkCountT, bulkCountT, ih, Nat.add_assoc]
    rw [show S + (A + B) = S + A + B by omega]

private theorem bulkCountT_time_shift_one (P : (Int → Bool) → Nat → Int → Bool)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCountT P x p S K N : Int) - (K : Int) ≤ (bulkCountT P x p (S + 1) K N : Int) ∧
    (bulkCountT P x p (S + 1) K N : Int) ≤ (bulkCountT P x p S K N : Int) + (K : Int) := by
  have h1 : bulkCountT P x p S K (N + 1) =
      bulkCountT P x p S K N + score (fun j => P x (S + N) (p + (j : Int))) K := rfl
  have h2 := bulkCountT_append_time P x p S K 1 N
  rw [show 1 + N = N + 1 by omega] at h2
  have hfirst : bulkCountT P x p S K 1 = score (fun j => P x S (p + (j : Int))) K := by
    simp [bulkCountT]
  have hu0 : score (fun j => P x S (p + (j : Int))) K ≤ K := score_upper _ K
  have huN : score (fun j => P x (S + N) (p + (j : Int))) K ≤ K := score_upper _ K
  rw [h2, hfirst] at h1
  omega

private theorem bulkCountT_time_shift (P : (Int → Bool) → Nat → Int → Bool) (x : Int → Bool)
    (p : Int) (S dt K N : Nat) :
    (bulkCountT P x p S K N : Int) - (dt : Int) * (K : Int) ≤
      (bulkCountT P x p (S + dt) K N : Int) ∧
    (bulkCountT P x p (S + dt) K N : Int) ≤
      (bulkCountT P x p S K N : Int) + (dt : Int) * (K : Int) := by
  induction dt with
  | zero => simp
  | succ dt ih =>
    have h1 := bulkCountT_time_shift_one P x p (S + dt) K N
    rw [show S + (dt + 1) = S + dt + 1 by omega]
    have hmul : ((dt + 1 : Nat) : Int) * (K : Int) = (dt : Int) * (K : Int) + (K : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem bulkCount_time_shift (P : (Int → Bool) → Int → Bool) (x : Int → Bool)
    (p : Int) (S dt K N : Nat) :
    (bulkCount P x p S K N : Int) - (dt : Int) * (K : Int) ≤
      (bulkCount P x p (S + dt) K N : Int) ∧
    (bulkCount P x p (S + dt) K N : Int) ≤
      (bulkCount P x p S K N : Int) + (dt : Int) * (K : Int) := by
  simpa only [bulkCount_eq_bulkCountT] using
    bulkCountT_time_shift (fun y t i => P (evol y t) i) x p S dt K N

/-! ### Section 1: Exact local conservation laws -/

private theorem imbalance_cell (a b c : Bool) :
    ((rule a b c).toNat : Int) + (a.toNat : Int) + ((!a && !b && !c).toNat : Int) =
      1 + ((a && !b && !c).toNat : Int) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem row_imbalance_exact (x : Int → Bool) (p : Int) (t K : Nat) :
    (rowCount (fun r i => r i) (evol x (t + 1)) p K : Int) +
    (rowCount (fun r i => r i) (evol x t) (p - 1) K : Int) +
    (rowCount (isZeroRun 3) (evol x t) (p - 1) K : Int) =
      (K : Int) + (rowCount is100 (evol x t) (p - 1) K : Int) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell := imbalance_cell (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
      (evol x t (p + (K : Int) + 1))
    have hstep : evol x (t + 1) (p + (K : Int)) =
        rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
          (evol x t (p + (K : Int) + 1)) :=
      evol_succ x t (p + (K : Int))
    have h000 : isZeroRun 3 (evol x t) (p - 1 + (K : Int)) =
        (!evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1)) := by
      simp only [isZeroRun, Bool.and_true]
      rw [show p - 1 + (K : Int) + ((2 : Nat) : Int) = p + (K : Int) + 1 by omega,
          show p - 1 + (K : Int) + ((1 : Nat) : Int) = p + (K : Int) by omega,
          show p - 1 + (K : Int) + ((0 : Nat) : Int) = p + (K : Int) - 1 by omega]
      cases evol x t (p + (K : Int) - 1) <;> cases evol x t (p + (K : Int)) <;>
        cases evol x t (p + (K : Int) + 1) <;> decide
    have h100 : is100 (evol x t) (p - 1 + (K : Int)) =
        (evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1)) := by
      unfold is100
      rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
          show p + (K : Int) - 1 + 1 = p + (K : Int) by omega,
          show p + (K : Int) - 1 + 2 = p + (K : Int) + 1 by omega]
    rw [hstep, h000, h100, show p - 1 + (K : Int) = p + (K : Int) - 1 by omega]
    omega

private theorem row_imbalance_shift_diff (row : Int → Bool) (p : Int) (K : Nat) :
    ((rowCount (fun r i => r i) row (p - 1) K : Int) +
      (rowCount (isZeroRun 3) row (p - 1) K : Int) -
      (rowCount is100 row (p - 1) K : Int)) -
    ((rowCount (fun r i => r i) row p K : Int) +
      (rowCount (isZeroRun 3) row p K : Int) -
      (rowCount is100 row p K : Int)) =
    (((row (p - 1)).toNat : Int) + (isZeroRun 3 row (p - 1)).toNat -
      (is100 row (p - 1)).toNat) -
    (((row (p + (K : Int) - 1)).toNat : Int) + (isZeroRun 3 row (p + (K : Int) - 1)).toNat -
      (is100 row (p + (K : Int) - 1)).toNat) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
        show p + ((K + 1 : Nat) : Int) - 1 = p + (K : Int) by omega]
    omega

/-- Exact width-3 imbalance conservation law on every stationary rectangle:
`|2 B + Z(000) - K N - Z(100)| ≤ K + N`. -/
theorem bulk_imbalance_exact (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) + (bulkCount is100 x p S K N : Int) - (K : Int) - (N : Int) ≤
      2 * (pooled x p S K N : Int) + (bulkCount (isZeroRun 3) x p S K N : Int) ∧
    2 * (pooled x p S K N : Int) + (bulkCount (isZeroRun 3) x p S K N : Int) ≤
      (K * N : Int) + (bulkCount is100 x p S K N : Int) + (K : Int) + (N : Int) := by
  have hsum : ∀ n,
      (bulkCount (fun r i => r i) x p (S + 1) K n : Int) +
      (bulkCount (fun r i => r i) x (p - 1) S K n : Int) +
      (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) =
        (K : Int) * (n : Int) + (bulkCount is100 x (p - 1) S K n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hrow := row_imbalance_exact x p (S + n) K
      rw [show S + 1 + n = S + n + 1 by omega]
      have hmul : (K : Int) * ((n + 1 : Nat) : Int) = (K : Int) * (n : Int) + (K : Int) := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
  have hf_bnd : ∀ (row : Int → Bool) (i : Int),
      0 ≤ ((row i).toNat : Int) + (isZeroRun 3 row i).toNat - (is100 row i).toNat ∧
      ((row i).toNat : Int) + (isZeroRun 3 row i).toNat - (is100 row i).toNat ≤ 1 := by
    intro row i
    simp only [isZeroRun, is100, Bool.and_true, Int.ofNat_zero, Int.add_zero, Int.ofNat_one]
    rw [show i + ((2 : Nat) : Int) = i + 2 by omega]
    cases row i <;> cases row (i + 1) <;> cases row (i + 2) <;> decide
  have hdiffN : ∀ n : Nat,
      -((n : Int)) ≤
        ((bulkCount (fun r i => r i) x (p - 1) S K n : Int) +
          (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) -
          (bulkCount is100 x (p - 1) S K n : Int)) -
        ((bulkCount (fun r i => r i) x p S K n : Int) +
          (bulkCount (isZeroRun 3) x p S K n : Int) -
          (bulkCount is100 x p S K n : Int)) ∧
      ((bulkCount (fun r i => r i) x (p - 1) S K n : Int) +
        (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) -
        (bulkCount is100 x (p - 1) S K n : Int)) -
      ((bulkCount (fun r i => r i) x p S K n : Int) +
        (bulkCount (isZeroRun 3) x p S K n : Int) -
        (bulkCount is100 x p S K n : Int)) ≤ (n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hr := row_imbalance_shift_diff (evol x (S + n)) p K
      have hb1 := hf_bnd (evol x (S + n)) (p - 1)
      have hb2 := hf_bnd (evol x (S + n)) (p + (K : Int) - 1)
      omega
  have hsN := hsum N
  have hdN := hdiffN N
  have ht := bulkCount_time_shift (fun r i => r i) x p S 1 K N
  rw [pooled_eq_bulkCount]
  omega

private def emptyPsi (a b : Bool) : Int :=
  2 * (a.toNat : Int) + ((!a && !b).toNat : Int)

private theorem emptyPsi_bounds (a b : Bool) : 0 ≤ emptyPsi a b ∧ emptyPsi a b ≤ 2 := by
  cases a <;> cases b <;> decide

private theorem empty_event_cell (a b c : Bool) :
    3 * (b.toNat : Int) + 2 * ((rule a b c).toNat : Int) +
      3 * ((!a && !b && !c).toNat : Int) + ((a && !b && c).toNat : Int) +
      emptyPsi a b =
      3 + emptyPsi b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem row_empty_event_balance (x : Int → Bool) (p : Int) (t K : Nat) :
    3 * (rowCount (fun r i => r i) (evol x t) p K : Int) +
    2 * (rowCount (fun r i => r i) (evol x (t + 1)) p K : Int) +
    3 * (rowCount (isZeroRun 3) (evol x t) (p - 1) K : Int) +
    (rowCount is101 (evol x t) (p - 1) K : Int) +
    emptyPsi (evol x t (p - 1)) (evol x t p) =
      3 * (K : Int) + emptyPsi (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int))) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell := empty_event_cell (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
      (evol x t (p + (K : Int) + 1))
    have hstep : evol x (t + 1) (p + (K : Int)) =
        rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
          (evol x t (p + (K : Int) + 1)) :=
      evol_succ x t (p + (K : Int))
    have h000 : isZeroRun 3 (evol x t) (p - 1 + (K : Int)) =
        (!evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1)) := by
      simp only [isZeroRun, Bool.and_true]
      rw [show p - 1 + (K : Int) + ((2 : Nat) : Int) = p + (K : Int) + 1 by omega,
          show p - 1 + (K : Int) + ((1 : Nat) : Int) = p + (K : Int) by omega,
          show p - 1 + (K : Int) + ((0 : Nat) : Int) = p + (K : Int) - 1 by omega]
      cases evol x t (p + (K : Int) - 1) <;> cases evol x t (p + (K : Int)) <;>
        cases evol x t (p + (K : Int) + 1) <;> decide
    have h101 : is101 (evol x t) (p - 1 + (K : Int)) =
        (evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          evol x t (p + (K : Int) + 1)) := by
      unfold is101
      rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
          show p + (K : Int) - 1 + 1 = p + (K : Int) by omega,
          show p + (K : Int) - 1 + 2 = p + (K : Int) + 1 by omega]
    rw [hstep, h000, h101,
        show p + ((K + 1 : Nat) : Int) - 1 = p + (K : Int) by omega,
        show p + ((K + 1 : Nat) : Int) = p + (K : Int) + 1 by omega]
    omega

/-- Exact 8-case empty-event conservation law with `000` and `101` aligned at `p - 1`:
`|5 B + 3 Z(000) + Z(101) - 3 K N| ≤ 2 K + 2 N`. -/
theorem bulk_empty_event_balance_shifted (x : Int → Bool) (p : Int) (S K N : Nat) :
    3 * (K * N : Int) - 2 * (K : Int) - 2 * (N : Int) ≤
      5 * (pooled x p S K N : Int) + 3 * (bulkCount (isZeroRun 3) x (p - 1) S K N : Int) +
      (bulkCount is101 x (p - 1) S K N : Int) ∧
    5 * (pooled x p S K N : Int) + 3 * (bulkCount (isZeroRun 3) x (p - 1) S K N : Int) +
      (bulkCount is101 x (p - 1) S K N : Int) ≤
      3 * (K * N : Int) + 2 * (K : Int) + 2 * (N : Int) := by
  have hsum : ∀ n : Nat,
      3 * ((K : Int) * (n : Int)) - 2 * (n : Int) ≤
        3 * (bulkCount (fun r i => r i) x p S K n : Int) +
        2 * (bulkCount (fun r i => r i) x p (S + 1) K n : Int) +
        3 * (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) +
        (bulkCount is101 x (p - 1) S K n : Int) ∧
      3 * (bulkCount (fun r i => r i) x p S K n : Int) +
        2 * (bulkCount (fun r i => r i) x p (S + 1) K n : Int) +
        3 * (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) +
        (bulkCount is101 x (p - 1) S K n : Int) ≤
        3 * ((K : Int) * (n : Int)) + 2 * (n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hrow := row_empty_event_balance x p (S + n) K
      have hbL := emptyPsi_bounds (evol x (S + n) (p - 1)) (evol x (S + n) p)
      have hbR := emptyPsi_bounds (evol x (S + n) (p + (K : Int) - 1))
        (evol x (S + n) (p + (K : Int)))
      rw [show S + 1 + n = S + n + 1 by omega]
      have hmul : (K : Int) * ((n + 1 : Nat) : Int) = (K : Int) * (n : Int) + (K : Int) := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
  have hsN := hsum N
  have ht := bulkCount_time_shift (fun r i => r i) x p S 1 K N
  rw [pooled_eq_bulkCount]
  omega

private theorem row_empty_shift_diff (row : Int → Bool) (p : Int) (K : Nat) :
    (3 * (rowCount (isZeroRun 3) row (p - 1) K : Int) + (rowCount is101 row (p - 1) K : Int)) -
    (3 * (rowCount (isZeroRun 3) row p K : Int) + (rowCount is101 row p K : Int)) =
      (3 * ((isZeroRun 3 row (p - 1)).toNat : Int) + ((is101 row (p - 1)).toNat : Int)) -
      (3 * ((isZeroRun 3 row (p + (K : Int) - 1)).toNat : Int) +
        ((is101 row (p + (K : Int) - 1)).toNat : Int)) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
        show p + ((K + 1 : Nat) : Int) - 1 = p + (K : Int) by omega]
    omega

/-- Exact 8-case empty-event conservation law aligned at column `p`:
`|5 B + 3 Z(000) + Z(101) - 3 K N| ≤ 2 K + 5 N`. -/
theorem bulk_empty_event_balance (x : Int → Bool) (p : Int) (S K N : Nat) :
    3 * (K * N : Int) - 2 * (K : Int) - 5 * (N : Int) ≤
      5 * (pooled x p S K N : Int) + 3 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      (bulkCount is101 x p S K N : Int) ∧
    5 * (pooled x p S K N : Int) + 3 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      (bulkCount is101 x p S K N : Int) ≤
      3 * (K * N : Int) + 2 * (K : Int) + 5 * (N : Int) := by
  have h := bulk_empty_event_balance_shifted x p S K N
  have hb : ∀ (row : Int → Bool) (i : Int),
      0 ≤ 3 * ((isZeroRun 3 row i).toNat : Int) + ((is101 row i).toNat : Int) ∧
      3 * ((isZeroRun 3 row i).toNat : Int) + ((is101 row i).toNat : Int) ≤ 3 := by
    intro row i
    simp only [isZeroRun, is101, Bool.and_true, Int.ofNat_zero, Int.add_zero, Int.ofNat_one]
    rw [show i + ((2 : Nat) : Int) = i + 2 by omega]
    cases row i <;> cases row (i + 1) <;> cases row (i + 2) <;> decide
  have htight : ∀ n : Nat,
      -3 * (n : Int) ≤
        (3 * (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) +
          (bulkCount is101 x (p - 1) S K n : Int)) -
        (3 * (bulkCount (isZeroRun 3) x p S K n : Int) +
          (bulkCount is101 x p S K n : Int)) ∧
      (3 * (bulkCount (isZeroRun 3) x (p - 1) S K n : Int) +
        (bulkCount is101 x (p - 1) S K n : Int)) -
      (3 * (bulkCount (isZeroRun 3) x p S K n : Int) +
        (bulkCount is101 x p S K n : Int)) ≤ 3 * (n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hr := row_empty_shift_diff (evol x (S + n)) p K
      have hb1 := hb (evol x (S + n)) (p - 1)
      have hb2 := hb (evol x (S + n)) (p + (K : Int) - 1)
      omega
  have htN := htight N
  omega

/-- Table-free stationary three-fifths upper bound with sharper `2 K + 2 N` boundary error. -/
theorem bulk_three_fifths_table_free (x : Int → Bool) (p : Int) (S K N : Nat) :
    5 * pooled x p S K N ≤ 3 * (K * N) + 2 * K + 2 * N := by
  have h := (bulk_empty_event_balance_shifted x p S K N).2
  omega

private def runStart (a b : Bool) : Bool := !a && b

private def phi001 (a b c : Bool) : Int := ((!a && !b && c).toNat : Int)

private theorem run_balance_cell (a b c d : Bool) :
    ((runStart (rule a b c) (rule b c d)).toNat : Int) +
      ((a && !b && !c && d).toNat : Int) + phi001 a b c =
      ((runStart b c).toNat : Int) + ((a && b && !c && !d).toNat : Int) + phi001 b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem row_run_balance_width4 (x : Int → Bool) (p : Int) (t K : Nat) :
    (rowCount (fun r i => runStart (r i) (r (i + 1))) (evol x (t + 1)) p K : Int) +
    (rowCount is1001 (evol x t) (p - 1) K : Int) +
    phi001 (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) =
      (rowCount (fun r i => runStart (r i) (r (i + 1))) (evol x t) p K : Int) +
      (rowCount is1100 (evol x t) (p - 1) K : Int) +
      phi001 (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
        (evol x t (p + (K : Int) + 1)) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell := run_balance_cell (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
      (evol x t (p + (K : Int) + 1)) (evol x t (p + (K : Int) + 2))
    have hs1 : evol x (t + 1) (p + (K : Int)) =
        rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
          (evol x t (p + (K : Int) + 1)) :=
      evol_succ x t (p + (K : Int))
    have hs2 : evol x (t + 1) (p + (K : Int) + 1) =
        rule (evol x t (p + (K : Int))) (evol x t (p + (K : Int) + 1))
          (evol x t (p + (K : Int) + 2)) := by
      have h := evol_succ x t (p + (K : Int) + 1)
      simpa only [show p + (K : Int) + 1 - 1 = p + (K : Int) by omega,
        show p + (K : Int) + 1 + 1 = p + (K : Int) + 2 by omega] using h
    have h1001 : is1001 (evol x t) (p - 1 + (K : Int)) =
        (evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1) && evol x t (p + (K : Int) + 2)) := by
      unfold is1001
      rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
          show p + (K : Int) - 1 + 1 = p + (K : Int) by omega,
          show p + (K : Int) - 1 + 2 = p + (K : Int) + 1 by omega,
          show p + (K : Int) - 1 + 3 = p + (K : Int) + 2 by omega]
    have h1100 : is1100 (evol x t) (p - 1 + (K : Int)) =
        (evol x t (p + (K : Int) - 1) && evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1) && !evol x t (p + (K : Int) + 2)) := by
      unfold is1100
      rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
          show p + (K : Int) - 1 + 1 = p + (K : Int) by omega,
          show p + (K : Int) - 1 + 2 = p + (K : Int) + 1 by omega,
          show p + (K : Int) - 1 + 3 = p + (K : Int) + 2 by omega]
    have heq1 : p + ((K + 1 : Nat) : Int) - 1 = p + (K : Int) := by omega
    have heq2 : p + ((K + 1 : Nat) : Int) + 1 = p + (K : Int) + 2 := by omega
    have heq3 : p + ((K + 1 : Nat) : Int) = p + (K : Int) + 1 := by omega
    rw [hs1, hs2, h1001, h1100, heq1, heq2, heq3]
    omega

/-- Exact 16-case width-4 run-balance law: `|Z(1100) - Z(1001)| ≤ K + N`. -/
theorem bulk_run_balance_width4 (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount is1001 x p S K N : Int) - (K : Int) - (N : Int) ≤
      (bulkCount is1100 x p S K N : Int) ∧
    (bulkCount is1100 x p S K N : Int) ≤
      (bulkCount is1001 x p S K N : Int) + (K : Int) + (N : Int) := by
  have hsum : ∀ n,
      (bulkCount (fun r i => runStart (r i) (r (i + 1))) x (p + 1) (S + 1) K n : Int) -
      (bulkCount (fun r i => runStart (r i) (r (i + 1))) x (p + 1) S K n : Int) - (n : Int) ≤
        (bulkCount is1100 x p S K n : Int) - (bulkCount is1001 x p S K n : Int) ∧
      (bulkCount is1100 x p S K n : Int) - (bulkCount is1001 x p S K n : Int) ≤
        (bulkCount (fun r i => runStart (r i) (r (i + 1))) x (p + 1) (S + 1) K n : Int) -
        (bulkCount (fun r i => runStart (r i) (r (i + 1))) x (p + 1) S K n : Int) + (n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hrow := row_run_balance_width4 x (p + 1) (S + n) K
      rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] at hrow
      rw [show S + 1 + n = S + n + 1 by omega]
      have hb1 : 0 ≤ phi001 (evol x (S + n) p) (evol x (S + n) (p + 1))
          (evol x (S + n) (p + 2)) ∧
          phi001 (evol x (S + n) p) (evol x (S + n) (p + 1)) (evol x (S + n) (p + 2)) ≤ 1 := by
        unfold phi001
        cases evol x (S + n) p <;> cases evol x (S + n) (p + 1) <;>
          cases evol x (S + n) (p + 2) <;> decide
      have hb2 : 0 ≤ phi001 (evol x (S + n) (p + 1 + (K : Int) - 1))
          (evol x (S + n) (p + 1 + (K : Int)))
          (evol x (S + n) (p + 1 + (K : Int) + 1)) ∧
          phi001 (evol x (S + n) (p + 1 + (K : Int) - 1))
            (evol x (S + n) (p + 1 + (K : Int)))
            (evol x (S + n) (p + 1 + (K : Int) + 1)) ≤ 1 := by
        unfold phi001
        cases evol x (S + n) (p + 1 + (K : Int) - 1) <;>
          cases evol x (S + n) (p + 1 + (K : Int)) <;>
          cases evol x (S + n) (p + 1 + (K : Int) + 1) <;> decide
      omega
  have hsN := hsum N
  have ht := bulkCount_time_shift (fun r i => runStart (r i) (r (i + 1))) x (p + 1) S 1 K N
  omega

private theorem row_000_eq_0000_add_1000 (row : Int → Bool) (p : Int) (K : Nat) :
    (rowCount (isZeroRun 3) row p K : Int) + ((isZeroRun 3 row (p + (K : Int))).toNat : Int) =
      (rowCount (isZeroRun 4) row p K : Int) + (rowCount is1000 row p K : Int) +
      ((isZeroRun 3 row p).toNat : Int) := by
  induction K with
  | zero => simp [rowCount, score]
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell :
        ((isZeroRun 3 row (p + ((K + 1 : Nat) : Int))).toNat : Int) =
          ((isZeroRun 4 row (p + (K : Int))).toNat : Int) +
          ((is1000 row (p + (K : Int))).toNat : Int) := by
      simp only [isZeroRun, is1000, Bool.and_true]
      rw [show p + ((K + 1 : Nat) : Int) + ((2 : Nat) : Int) = p + (K : Int) + 3 by omega,
          show p + ((K + 1 : Nat) : Int) + ((1 : Nat) : Int) = p + (K : Int) + 2 by omega,
          show p + ((K + 1 : Nat) : Int) + ((0 : Nat) : Int) = p + (K : Int) + 1 by omega,
          show p + (K : Int) + ((3 : Nat) : Int) = p + (K : Int) + 3 by omega,
          show p + (K : Int) + ((2 : Nat) : Int) = p + (K : Int) + 2 by omega,
          show p + (K : Int) + ((1 : Nat) : Int) = p + (K : Int) + 1 by omega,
          show p + (K : Int) + ((0 : Nat) : Int) = p + (K : Int) by omega]
      cases row (p + (K : Int)) <;> cases row (p + (K : Int) + 1) <;>
        cases row (p + (K : Int) + 2) <;> cases row (p + (K : Int) + 3) <;> decide
    omega

private theorem row_100_eq_1000_add_1001 (row : Int → Bool) (p : Int) (K : Nat) :
    rowCount is100 row p K = rowCount is1000 row p K + rowCount is1001 row p K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell : (is100 row (p + (K : Int))).toNat =
        (is1000 row (p + (K : Int))).toNat + (is1001 row (p + (K : Int))).toNat := by
      unfold is100 is1000 is1001
      cases row (p + (K : Int)) <;> cases row (p + (K : Int) + 1) <;>
        cases row (p + (K : Int) + 2) <;> cases row (p + (K : Int) + 3) <;> decide
    omega

/-- Two-law nonnegative conservation identity obtained by eliminating `B` between
`bulk_imbalance_exact` and `bulk_empty_event_balance`:
`|Z(0000) + 6 Z(1000) + 2 Z(101) + 5 Z(1001) - K N| ≤ 9 K + 16 N`. -/
theorem bulk_two_law_nonneg (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) - 9 * (K : Int) - 16 * (N : Int) ≤
      (bulkCount (isZeroRun 4) x p S K N : Int) + 6 * (bulkCount is1000 x p S K N : Int) +
      2 * (bulkCount is101 x p S K N : Int) + 5 * (bulkCount is1001 x p S K N : Int) ∧
    (bulkCount (isZeroRun 4) x p S K N : Int) + 6 * (bulkCount is1000 x p S K N : Int) +
      2 * (bulkCount is101 x p S K N : Int) + 5 * (bulkCount is1001 x p S K N : Int) ≤
      (K * N : Int) + 9 * (K : Int) + 16 * (N : Int) := by
  have h1 := bulk_imbalance_exact x p S K N
  have h2 := bulk_empty_event_balance x p S K N
  have h100 : ∀ n, bulkCount is100 x p S K n =
      bulkCount is1000 x p S K n + bulkCount is1001 x p S K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bulkCount, bulkCount, bulkCount, ih, row_100_eq_1000_add_1001]; omega
  have h000 : ∀ n,
      (bulkCount (isZeroRun 4) x p S K n : Int) + (bulkCount is1000 x p S K n : Int) - (n : Int) ≤
        (bulkCount (isZeroRun 3) x p S K n : Int) ∧
      (bulkCount (isZeroRun 3) x p S K n : Int) ≤
        (bulkCount (isZeroRun 4) x p S K n : Int) + (bulkCount is1000 x p S K n : Int) +
        (n : Int) := by
    intro n
    induction n with
    | zero => simp [bulkCount]
    | succ n ih =>
      simp only [bulkCount]
      have hr := row_000_eq_0000_add_1000 (evol x (S + n)) p K
      have hb1 : ((isZeroRun 3 (evol x (S + n)) p).toNat : Int) ≤ 1 := by
        cases isZeroRun 3 (evol x (S + n)) p <;> decide
      have hb2 : ((isZeroRun 3 (evol x (S + n)) (p + (K : Int))).toNat : Int) ≤ 1 := by
        cases isZeroRun 3 (evol x (S + n)) (p + (K : Int)) <;> decide
      omega
  have h100N := h100 N
  have h000N := h000 N
  omega

/-! ### Section 2: Exact all-length white-run preimage hierarchy -/

private theorem isZeroRun_iff (m : Nat) (row : Int → Bool) (i : Int) :
    isZeroRun m row i = true ↔ ∀ j < m, row (i + (j : Int)) = false := by
  induction m with
  | zero => simp [isZeroRun]
  | succ m ih =>
    simp only [isZeroRun, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hm, hprev⟩ j hj
      by_cases hjm : j = m
      · subst hjm; exact hm
      · exact hprev j (by omega)
    · intro h
      exact ⟨h m (by omega), fun j hj => h j (by omega)⟩

private theorem isOneRun_iff (m : Nat) (row : Int → Bool) (i : Int) :
    isOneRun m row i = true ↔ ∀ j < m, row (i + (j : Int)) = true := by
  induction m with
  | zero => simp [isOneRun]
  | succ m ih =>
    simp only [isOneRun, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hm, hprev⟩ j hj
      by_cases hjm : j = m
      · subst hjm; exact hm
      · exact hprev j (by omega)
    · intro h
      exact ⟨h m (by omega), fun j hj => h j (by omega)⟩

private theorem rule_false_iff (a b c : Bool) : rule a b c = false ↔ a = (b || c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact pointwise preimage decomposition of `0^m` for every `m ≥ 2`:
`[0^m](t+1, i) = [0^{m+2}](t, i-1) + [1^{m+1}](t, i-1) + [1^m 0 1](t, i-1)`. -/
theorem zeroRun_preimage_pointwise (m : Nat) (hm : 2 ≤ m) (x : Int → Bool) (t : Nat) (i : Int) :
    (isZeroRun m (evol x (t + 1)) i).toNat =
      (isZeroRun (m + 2) (evol x t) (i - 1)).toNat +
      (isOneRun (m + 1) (evol x t) (i - 1)).toNat +
      (isOneRun01 m (evol x t) (i - 1)).toNat := by
  let r := evol x t
  have hstep : ∀ j : Nat, evol x (t + 1) (i + (j : Int)) = false ↔
      r (i - 1 + (j : Int)) = (r (i - 1 + ((j + 1 : Nat) : Int)) ||
                               r (i - 1 + ((j + 2 : Nat) : Int))) := by
    intro j
    rw [evol_succ, rule_false_iff]
    have e1 : i + (j : Int) - 1 = i - 1 + (j : Int) := by omega
    have e2 : i + (j : Int) = i - 1 + ((j + 1 : Nat) : Int) := by omega
    have e3 : i + (j : Int) + 1 = i - 1 + ((j + 2 : Nat) : Int) := by omega
    rw [e1, e3, e2]
  have hdisj12 : ¬ (isZeroRun (m + 2) r (i - 1) = true ∧ isOneRun (m + 1) r (i - 1) = true) := by
    rintro ⟨hz, ho⟩
    have h0z := (isZeroRun_iff _ _ _).mp hz 0 (by omega)
    have h0o := (isOneRun_iff _ _ _).mp ho 0 (by omega)
    rw [h0z] at h0o; cases h0o
  have hdisj13 : ¬ (isZeroRun (m + 2) r (i - 1) = true ∧ isOneRun01 m r (i - 1) = true) := by
    rintro ⟨hz, ho⟩
    simp only [isOneRun01, Bool.and_eq_true] at ho
    have h0z := (isZeroRun_iff _ _ _).mp hz 0 (by omega)
    have h0o := (isOneRun_iff _ _ _).mp ho.1.1 0 (by omega)
    rw [h0z] at h0o; cases h0o
  have hdisj23 : ¬ (isOneRun (m + 1) r (i - 1) = true ∧ isOneRun01 m r (i - 1) = true) := by
    rintro ⟨ho1, ho2⟩
    simp only [isOneRun01, Bool.and_eq_true, Bool.not_eq_true'] at ho2
    have h1 := (isOneRun_iff _ _ _).mp ho1 m (by omega)
    rw [ho2.1.2] at h1; cases h1
  have hiff : isZeroRun m (evol x (t + 1)) i = true ↔
      isZeroRun (m + 2) r (i - 1) = true ∨
      isOneRun (m + 1) r (i - 1) = true ∨
      isOneRun01 m r (i - 1) = true := by
    constructor
    · intro hz
      have hall : ∀ j < m, r (i - 1 + (j : Int)) =
          (r (i - 1 + ((j + 1 : Nat) : Int)) || r (i - 1 + ((j + 2 : Nat) : Int))) :=
        fun j hj => (hstep j).mp ((isZeroRun_iff _ _ _).mp hz j hj)
      cases h0 : r (i - 1 + ((0 : Nat) : Int)) with
      | false =>
        left
        rw [isZeroRun_iff]
        have hzero : ∀ n ≤ m, r (i - 1 + (n : Int)) = false ∧
            r (i - 1 + ((n + 1 : Nat) : Int)) = false := by
          intro n
          induction n with
          | zero =>
            intro _
            have eq0 := hall 0 (by omega)
            rw [h0] at eq0
            cases h1 : r (i - 1 + ((1 : Nat) : Int)) with
            | true => rw [h1] at eq0; simp at eq0
            | false => exact ⟨h0, rfl⟩
          | succ n ihn =>
            intro hn
            have ⟨hn0, hn1⟩ := ihn (by omega)
            have eqn := hall n (by omega)
            rw [hn0, hn1] at eqn
            cases h2 : r (i - 1 + ((n + 2 : Nat) : Int)) with
            | true => rw [h2] at eqn; simp at eqn
            | false => exact ⟨hn1, rfl⟩
        intro k hk
        by_cases hklt : k ≤ m
        · exact (hzero k hklt).1
        · have hkeq : k = m + 1 := by omega
          subst hkeq; exact (hzero m (Nat.le_refl m)).2
      | true =>
        right
        have hall1 : ∀ k < m, r (i - 1 + (k : Int)) = true := by
          intro k
          induction k with
          | zero => intro _; exact h0
          | succ k ihk =>
            intro hk
            cases hkval : r (i - 1 + ((k + 1 : Nat) : Int)) with
            | true => rfl
            | false =>
              have eqprev := hall k (by omega)
              have eqcur := hall (k + 1) (by omega)
              have hprev := ihk (by omega)
              rw [hprev, hkval] at eqprev
              rw [hkval] at eqcur
              cases hnext : r (i - 1 + ((k + 2 : Nat) : Int)) with
              | false => rw [hnext] at eqprev; simp at eqprev
              | true => rw [hnext] at eqcur; simp at eqcur
        have eqlast := hall (m - 1) (by omega)
        have hm1 : r (i - 1 + ((m - 1 : Nat) : Int)) = true := hall1 (m - 1) (by omega)
        rw [hm1, show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at eqlast
        cases hmval : r (i - 1 + (m : Int)) with
        | true =>
          left
          rw [isOneRun_iff]
          intro j hj
          by_cases hjm : j < m
          · exact hall1 j hjm
          · have : j = m := by omega
            subst this; exact hmval
        | false =>
          right
          simp only [isOneRun01, Bool.and_eq_true, Bool.not_eq_true', isOneRun_iff]
          rw [hmval] at eqlast
          have heq1 : i - 1 + (m : Int) + 1 = i - 1 + ((m + 1 : Nat) : Int) := by omega
          rw [heq1]
          cases hm2 : r (i - 1 + ((m + 1 : Nat) : Int)) with
          | false => rw [hm2] at eqlast; simp at eqlast
          | true => exact ⟨⟨hall1, hmval⟩, rfl⟩
    · intro hor
      rw [isZeroRun_iff]
      intro j hj
      rw [hstep j]
      rcases hor with hz | ho1 | ho2
      · rw [(isZeroRun_iff _ _ _).mp hz j (by omega),
            (isZeroRun_iff _ _ _).mp hz (j + 1) (by omega),
            (isZeroRun_iff _ _ _).mp hz (j + 2) (by omega)]
        rfl
      · rw [(isOneRun_iff _ _ _).mp ho1 j (by omega),
            (isOneRun_iff _ _ _).mp ho1 (j + 1) (by omega)]
        rfl
      · simp only [isOneRun01, Bool.and_eq_true, Bool.not_eq_true', isOneRun_iff] at ho2
        rw [ho2.1.1 j hj]
        by_cases hj1 : j + 1 < m
        · rw [ho2.1.1 (j + 1) hj1]; rfl
        · have hjeq : j + 1 = m := by omega
          have heq2 : i - 1 + ((j + 2 : Nat) : Int) = i - 1 + (m : Int) + 1 := by omega
          rw [hjeq, ho2.1.2, heq2, ho2.2]; rfl
  cases hl : isZeroRun m (evol x (t + 1)) i <;>
  cases h1 : isZeroRun (m + 2) r (i - 1) <;>
  cases h2 : isOneRun (m + 1) r (i - 1) <;>
  cases h3 : isOneRun01 m r (i - 1) <;>
    simp_all

/-- Exact row-level preimage identity for `0^m` (`m ≥ 2`), with zero boundary error. -/
theorem zeroRun_preimage_row (m : Nat) (hm : 2 ≤ m) (x : Int → Bool) (p : Int) (t K : Nat) :
    rowCount (isZeroRun m) (evol x (t + 1)) p K =
      rowCount (isZeroRun (m + 2)) (evol x t) (p - 1) K +
      rowCount (isOneRun (m + 1)) (evol x t) (p - 1) K +
      rowCount (isOneRun01 m) (evol x t) (p - 1) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hpt := zeroRun_preimage_pointwise m hm x t (p + (K : Int))
    rw [show p + (K : Int) - 1 = p - 1 + (K : Int) by omega] at hpt
    omega

/-- Exact bulk-level preimage balance for `0^m` (`m ≥ 2`):
`|Z(0^m) - (Z(0^{m+2}) + Z(1^{m+1}) + Z(1^m 0 1))| ≤ K + N`. -/
theorem zeroRun_preimage_bulk (m : Nat) (hm : 2 ≤ m) (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun (m + 2)) x p S K N : Int) +
    (bulkCount (isOneRun (m + 1)) x p S K N : Int) +
    (bulkCount (isOneRun01 m) x p S K N : Int) - (K : Int) - (N : Int) ≤
      (bulkCount (isZeroRun m) x p S K N : Int) ∧
    (bulkCount (isZeroRun m) x p S K N : Int) ≤
      (bulkCount (isZeroRun (m + 2)) x p S K N : Int) +
      (bulkCount (isOneRun (m + 1)) x p S K N : Int) +
      (bulkCount (isOneRun01 m) x p S K N : Int) + (K : Int) + (N : Int) := by
  have hsum : ∀ n,
      bulkCount (isZeroRun m) x p (S + 1) K n =
        bulkCount (isZeroRun (m + 2)) x (p - 1) S K n +
        bulkCount (isOneRun (m + 1)) x (p - 1) S K n +
        bulkCount (isOneRun01 m) x (p - 1) S K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [bulkCount, show S + 1 + n = S + n + 1 by omega]
      rw [ih, zeroRun_preimage_row m hm x p (S + n) K]; omega
  let Q (row : Int → Bool) (i : Int) : Bool :=
    isZeroRun (m + 2) row i || isOneRun (m + 1) row i || isOneRun01 m row i
  have hQ_eq : ∀ (t : Nat) (q : Int) (k : Nat),
      rowCount Q (evol x t) q k =
        rowCount (isZeroRun (m + 2)) (evol x t) q k +
        rowCount (isOneRun (m + 1)) (evol x t) q k +
        rowCount (isOneRun01 m) (evol x t) q k := by
    intro t q k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [rowCount, score] at ih ⊢
      have hpt := zeroRun_preimage_pointwise m hm x t (q + (k : Int) + 1)
      rw [show q + (k : Int) + 1 - 1 = q + (k : Int) by omega] at hpt
      have hq : (Q (evol x t) (q + (k : Int))).toNat =
          (isZeroRun (m + 2) (evol x t) (q + (k : Int))).toNat +
          (isOneRun (m + 1) (evol x t) (q + (k : Int))).toNat +
          (isOneRun01 m (evol x t) (q + (k : Int))).toNat := by
        dsimp only [Q]
        have hb : (isZeroRun m (evol x (t + 1)) (q + (k : Int) + 1)).toNat ≤ 1 := by
          cases isZeroRun m (evol x (t + 1)) (q + (k : Int) + 1) <;> decide
        cases h1 : isZeroRun (m + 2) (evol x t) (q + (k : Int)) <;>
        cases h2 : isOneRun (m + 1) (evol x t) (q + (k : Int)) <;>
        cases h3 : isOneRun01 m (evol x t) (q + (k : Int)) <;>
          simp_all [Bool.toNat] <;> omega
      omega
  have hQ_bulk : ∀ (q : Int) (n : Nat),
      bulkCount Q x q S K n =
        bulkCount (isZeroRun (m + 2)) x q S K n +
        bulkCount (isOneRun (m + 1)) x q S K n +
        bulkCount (isOneRun01 m) x q S K n := by
    intro q n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bulkCount, bulkCount, bulkCount, bulkCount, ih, hQ_eq]; omega
  have hs := bulkCount_shift Q x p (-1) S K N
  have hp : p + (-1 : Int) = p - 1 := by omega
  have habs : ((-1 : Int).natAbs : Int) = 1 := by decide
  rw [hp, habs, Int.one_mul, hQ_bulk p N, hQ_bulk (p - 1) N] at hs
  have hsumN := hsum N
  have ht := bulkCount_time_shift (isZeroRun m) x p S 1 K N
  omega

/-! ### Exact white-run telescoping relations -/

private theorem row_zeroRun_step (m : Nat) (row : Int → Bool) (p : Int) (K : Nat) :
    rowCount (isZeroRun m) row p K =
      rowCount (isZeroRun (m + 1)) row p K + rowCount (isZeroRun1 m) row p K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hpt : (isZeroRun m row (p + (K : Int))).toNat =
        (isZeroRun (m + 1) row (p + (K : Int))).toNat +
        (isZeroRun1 m row (p + (K : Int))).toNat := by
      simp only [isZeroRun, isZeroRun1]
      cases row (p + (K : Int) + (m : Int)) <;> cases isZeroRun m row (p + (K : Int)) <;> decide
    omega

private theorem bulk_zeroRun_step (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    bulkCount (isZeroRun m) x p S K N =
      bulkCount (isZeroRun (m + 1)) x p S K N + bulkCount (isZeroRun1 m) x p S K N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [bulkCount, bulkCount, bulkCount, ih, row_zeroRun_step]; omega

private theorem row_zeroRun1_step (m : Nat) (row : Int → Bool) (p : Int) (K : Nat) :
    rowCount (isZeroRun1 m) row p K =
      rowCount (isZeroRun1 (m + 1)) row (p - 1) K + rowCount (is1ZeroRun1 m) row (p - 1) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hpt : (isZeroRun1 m row (p + (K : Int))).toNat =
        (isZeroRun1 (m + 1) row (p - 1 + (K : Int))).toNat +
        (is1ZeroRun1 m row (p - 1 + (K : Int))).toNat := by
      have hshift : ∀ j < m, row (p + (K : Int) + (j : Int)) =
          row (p - 1 + (K : Int) + ((j + 1 : Nat) : Int)) := by
        intro j _
        rw [show p - 1 + (K : Int) + ((j + 1 : Nat) : Int) = p + (K : Int) + (j : Int) by omega]
      have hz : isZeroRun (m + 1) row (p - 1 + (K : Int)) =
          (!row (p - 1 + (K : Int)) && isZeroRun m row (p + (K : Int))) := by
        cases h1 : isZeroRun (m + 1) row (p - 1 + (K : Int)) with
        | true =>
          have hall := (isZeroRun_iff _ _ _).mp h1
          have h0 := hall 0 (by omega)
          simp only [Int.ofNat_zero, Int.add_zero] at h0
          have hm : isZeroRun m row (p + (K : Int)) = true := by
            rw [isZeroRun_iff]; intro j hj; rw [hshift j hj]; exact hall (j + 1) (by omega)
          rw [h0, hm]; rfl
        | false =>
          cases h0 : row (p - 1 + (K : Int)) with
          | true => simp
          | false =>
            cases hm : isZeroRun m row (p + (K : Int)) with
            | false => simp
            | true =>
              exfalso
              have hall : isZeroRun (m + 1) row (p - 1 + (K : Int)) = true := by
                rw [isZeroRun_iff]; intro j hj
                cases j with
                | zero => simpa using h0
                | succ j =>
                  rw [← hshift j (by omega)]
                  exact (isZeroRun_iff _ _ _).mp hm j (by omega)
              rw [hall] at h1; cases h1
      have h1z : is1ZeroRun1 m row (p - 1 + (K : Int)) =
          (row (p - 1 + (K : Int)) && isZeroRun m row (p + (K : Int)) &&
            row (p + (K : Int) + (m : Int))) := by
        unfold is1ZeroRun1
        rw [show p - 1 + (K : Int) + 1 = p + (K : Int) by omega,
            show p - 1 + (K : Int) + (m : Int) + 1 = p + (K : Int) + (m : Int) by omega]
      have hz1 : isZeroRun1 (m + 1) row (p - 1 + (K : Int)) =
          (!row (p - 1 + (K : Int)) && isZeroRun m row (p + (K : Int)) &&
            row (p + (K : Int) + (m : Int))) := by
        unfold isZeroRun1
        rw [hz, show p - 1 + (K : Int) + ((m + 1 : Nat) : Int) = p + (K : Int) + (m : Int) by omega]
      unfold isZeroRun1 at *
      rw [hz1, h1z]
      cases row (p - 1 + (K : Int)) <;> cases isZeroRun m row (p + (K : Int)) <;>
        cases row (p + (K : Int) + (m : Int)) <;> decide
    omega

private theorem bulk_zeroRun1_step (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun1 (m + 1)) x p S K N : Int) +
    (bulkCount (is1ZeroRun1 m) x p S K N : Int) - (N : Int) ≤
      (bulkCount (isZeroRun1 m) x p S K N : Int) ∧
    (bulkCount (isZeroRun1 m) x p S K N : Int) ≤
      (bulkCount (isZeroRun1 (m + 1)) x p S K N : Int) +
      (bulkCount (is1ZeroRun1 m) x p S K N : Int) + (N : Int) := by
  have hbulk : ∀ n,
      bulkCount (isZeroRun1 m) x (p + 1) S K n =
        bulkCount (isZeroRun1 (m + 1)) x p S K n + bulkCount (is1ZeroRun1 m) x p S K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bulkCount, bulkCount, bulkCount, ih]
      have hr := row_zeroRun1_step m (evol x (S + n)) (p + 1) K
      rw [show p + 1 - 1 = p by omega] at hr
      omega
  have hs := bulkCount_shift (isZeroRun1 m) x p 1 S K N
  have habs : ((1 : Int).natAbs : Int) = 1 := by decide
  rw [habs, Int.one_mul, hbulk N] at hs
  omega

private theorem bulk_zeroRun1_eq_white (x : Int → Bool) (p : Int) (S K N : Nat) :
    bulkCount (isZeroRun 1) x p S K N + pooled x p S K N = K * N := by
  rw [pooled_eq_bulkCount]
  induction N with
  | zero => simp [bulkCount]
  | succ N ih =>
    simp only [bulkCount]
    have hrow : ∀ k, rowCount (isZeroRun 1) (evol x (S + N)) p k +
        rowCount (fun r i => r i) (evol x (S + N)) p k = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [rowCount, score] at ihk ⊢
        have h1 : isZeroRun 1 (evol x (S + N)) (p + (k : Int)) =
            !evol x (S + N) (p + (k : Int)) := by
          simp [isZeroRun]
        rw [h1]
        cases evol x (S + N) (p + (k : Int)) <;> simp <;> omega
    have hrK := hrow K
    have hmul : K * (N + 1) = K * N + K := by rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem is1ZeroRun1_1_eq : is1ZeroRun1 1 = is101 := by
  funext row i
  simp only [is1ZeroRun1, isZeroRun, is101, Bool.and_true]
  rw [show i + 1 + ((0 : Nat) : Int) = i + 1 by omega,
      show i + ((1 : Nat) : Int) + 1 = i + 2 by omega]

private theorem is1ZeroRun1_2_eq : is1ZeroRun1 2 = is1001 := by
  funext row i
  simp only [is1ZeroRun1, isZeroRun, is1001, Bool.and_true]
  rw [show i + 1 + ((1 : Nat) : Int) = i + 2 by omega,
      show i + 1 + ((0 : Nat) : Int) = i + 1 by omega,
      show i + ((2 : Nat) : Int) + 1 = i + 3 by omega]
  cases row i <;> cases row (i + 1) <;> cases row (i + 2) <;> cases row (i + 3) <;> decide

private theorem is1ZeroRun1_3_eq : is1ZeroRun1 3 = is10001 := by
  funext row i
  simp only [is1ZeroRun1, isZeroRun, is10001, Bool.and_true]
  rw [show i + 1 + ((2 : Nat) : Int) = i + 3 by omega,
      show i + 1 + ((1 : Nat) : Int) = i + 2 by omega,
      show i + 1 + ((0 : Nat) : Int) = i + 1 by omega,
      show i + ((3 : Nat) : Int) + 1 = i + 4 by omega]
  cases row i <;> cases row (i + 1) <;> cases row (i + 2) <;>
    cases row (i + 3) <;> cases row (i + 4) <;> decide

/-! ### Section 3: Universal finite-state black-run potential lemma -/

private def blackRunCap (row : Int → Bool) : Nat → Int → Nat
  | 0, _ => 0
  | c + 1, i => if row i then blackRunCap row c (i - 1) + 1 else 0

private theorem blackRunCap_le (row : Int → Bool) (M : Nat) (i : Int) :
    blackRunCap row M i ≤ M := by
  induction M generalizing i with
  | zero => exact Nat.le_refl 0
  | succ M ih =>
    simp only [blackRunCap]
    split
    · have := ih (i - 1); omega
    · omega

private theorem blackRunCap_succ_min (row : Int → Bool) (c : Nat) (i : Int) :
    blackRunCap row c i = min (blackRunCap row (c + 1) i) c := by
  induction c generalizing i with
  | zero => simp [blackRunCap]
  | succ c ih =>
    cases hr : row i with
    | false => simp [blackRunCap, hr]
    | true =>
      have hL : blackRunCap row (c + 1) i = blackRunCap row c (i - 1) + 1 := by
        simp [blackRunCap, hr]
      have hR : blackRunCap row (c + 2) i = blackRunCap row (c + 1) (i - 1) + 1 := by
        simp [blackRunCap, hr]
      rw [hL, hR, ih (i - 1)]
      by_cases hle : blackRunCap row (c + 1) (i - 1) ≤ c
      · rw [Nat.min_eq_left hle,
            Nat.min_eq_left (show blackRunCap row (c + 1) (i - 1) + 1 ≤ c + 1 by omega)]
      · rw [Nat.min_eq_right (show c ≤ blackRunCap row (c + 1) (i - 1) by omega),
            Nat.min_eq_right (show c + 1 ≤ blackRunCap row (c + 1) (i - 1) + 1 by omega)]

private theorem blackRunCap_step (row : Int → Bool) (M : Nat) (i : Int) :
    blackRunCap row M (i + 1) = if row (i + 1) then min (blackRunCap row M i + 1) M else 0 := by
  cases M with
  | zero => simp [blackRunCap]
  | succ c =>
    cases hr : row (i + 1) with
    | false => simp [blackRunCap, hr]
    | true =>
      have hL : blackRunCap row (c + 1) (i + 1) = blackRunCap row c i + 1 := by
        simp [blackRunCap, hr, show i + 1 - 1 = i by omega]
      rw [hL, blackRunCap_succ_min row c i]
      simp only [ite_true]
      by_cases hle : blackRunCap row (c + 1) i ≤ c
      · rw [Nat.min_eq_left hle,
            Nat.min_eq_left (show blackRunCap row (c + 1) i + 1 ≤ c + 1 by omega)]
      · rw [Nat.min_eq_right (show c ≤ blackRunCap row (c + 1) i by omega),
            Nat.min_eq_right (show c + 1 ≤ blackRunCap row (c + 1) i + 1 by omega)]

private theorem blackRunCap_ge_iff_isOneRun (row : Int → Bool) (M m : Nat) (hm1 : 1 ≤ m)
    (hmM : m ≤ M) (i : Int) :
    m ≤ blackRunCap row M i ↔ isOneRun m row (i - ((m - 1 : Nat) : Int)) = true := by
  rw [isOneRun_iff]
  induction m generalizing M i with
  | zero => omega
  | succ m' ih =>
    cases M with
    | zero => omega
    | succ M' =>
      cases m' with
      | zero =>
        simp only [blackRunCap]
        constructor
        · intro h j hj
          have hj0 : j = 0 := by omega
          subst hj0
          cases hr : row i with
          | true => simpa using hr
          | false => rw [hr] at h; simp at h
        · intro h
          have h0 := h 0 (by omega)
          simp only [Nat.sub_self, Int.ofNat_zero, Int.sub_zero, Int.add_zero] at h0
          rw [h0]; simp
      | succ m'' =>
        simp only [blackRunCap]
        cases hr : row i with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          constructor
          · intro h; omega
          · intro h
            have hlast := h (m'' + 1) (by omega)
            rw [show i - ((m'' + 1 + 1 - 1 : Nat) : Int) + ((m'' + 1 : Nat) : Int) = i by omega,
              hr] at hlast
            cases hlast
        | true =>
          simp only [ite_true]
          have hsub := ih M' (by omega) (by omega) (i - 1)
          constructor
          · intro h j hj
            by_cases hlast : j = m'' + 1
            · subst hlast
              rw [show i - ((m'' + 1 + 1 - 1 : Nat) : Int) + ((m'' + 1 : Nat) : Int) = i by omega]
              exact hr
            · have hp := hsub.mp (by omega) j (by omega)
              rw [show i - 1 - ((m'' + 1 - 1 : Nat) : Int) + (j : Int) =
                i - ((m'' + 1 + 1 - 1 : Nat) : Int) + (j : Int) by omega] at hp
              exact hp
          · intro h
            have hp : m'' + 1 ≤ blackRunCap row M' (i - 1) := by
              apply hsub.mpr
              intro j hj
              rw [show i - 1 - ((m'' + 1 - 1 : Nat) : Int) + (j : Int) =
                i - ((m'' + 1 + 1 - 1 : Nat) : Int) + (j : Int) by omega]
              exact h j (by omega)
            omega

private def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f (n + 1)

private theorem sumInt_zero_mul (f : Nat → Int) (n : Nat) :
    sumInt (fun m => f m * (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt, ih, Int.mul_zero, Int.add_zero]

private theorem sumInt_le (f g : Nat → Int) (n : Nat)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) : sumInt f n ≤ sumInt g n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun k h1 h2 => h k h1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

private theorem sumInt_const (c : Int) (n : Nat) : sumInt (fun _ => c) n = c * (n : Int) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]

private def stepCoeff (w : Nat → Int) (M u : Nat) : Int :=
  sumInt (fun m => if m ≤ u then w m else 0) M

private def cumBlack (alpha : Nat → Int) (M : Nat) : Nat → Int
  | 0 => 0
  | u + 1 => cumBlack alpha M u + stepCoeff alpha M (u + 1)

private theorem stepCoeff_zero (w : Nat → Int) (M : Nat) : stepCoeff w M 0 = 0 := by
  unfold stepCoeff
  induction M with
  | zero => rfl
  | succ M ih => simp only [sumInt, show ¬ (M + 1 ≤ 0) by omega, ite_false]; omega

private theorem stepCoeff_succ (w : Nat → Int) (M u : Nat) (hu : u < M) :
    stepCoeff w M (u + 1) = stepCoeff w M u + w (u + 1) := by
  unfold stepCoeff
  have hgen : ∀ U,
      sumInt (fun m => if m ≤ u + 1 then w m else 0) U =
        sumInt (fun m => if m ≤ u then w m else 0) U +
        (if u + 1 ≤ U then w (u + 1) else 0) := by
    intro U
    induction U with
    | zero => simp [sumInt]
    | succ U ih =>
      simp only [sumInt, ih]
      by_cases h1 : U = u
      · subst h1
        simp only [Nat.le_refl, show ¬ (U + 1 ≤ U) by omega, ite_true, ite_false, Int.add_zero]
      · have hiff1 : (U + 1 ≤ u + 1) ↔ (U + 1 ≤ u) := by omega
        have hiff2 : (u + 1 ≤ U + 1) ↔ (u + 1 ≤ U) := by omega
        by_cases ha : U + 1 ≤ u
        · have ha' : U + 1 ≤ u + 1 := hiff1.mpr ha
          by_cases hb : u + 1 ≤ U
          · have hb' : u + 1 ≤ U + 1 := hiff2.mpr hb
            simp only [ha, ha', hb, hb', ite_true]; omega
          · have hb' : ¬ (u + 1 ≤ U + 1) := fun h => hb (hiff2.mp h)
            simp only [ha, ha', hb, hb', ite_true, ite_false]; omega
        · have ha' : ¬ (U + 1 ≤ u + 1) := fun h => ha (hiff1.mp h)
          by_cases hb : u + 1 ≤ U
          · have hb' : u + 1 ≤ U + 1 := hiff2.mpr hb
            simp only [ha, ha', hb, hb', ite_true, ite_false]; omega
          · have hb' : ¬ (u + 1 ≤ U + 1) := fun h => hb (hiff2.mp h)
            simp only [ha, ha', hb, hb', ite_false, Int.add_zero]
  have h := hgen M
  simp only [show u + 1 ≤ M by omega, ite_true] at h
  exact h

private theorem black_run_potential_row (alpha beta : Nat → Int) (M : Nat) (phiMax : Int)
    (hS : ∀ u ≤ M, cumBlack alpha M u ≤ 0)
    (hSE : ∀ u ≤ M, cumBlack alpha M u + stepCoeff beta M u ≤ 0)
    (hTop : stepCoeff alpha M M ≤ 0)
    (hPhi : ∀ u ≤ M, -cumBlack alpha M u ≤ phiMax)
    (row : Int → Bool) (p : Int) (K : Nat) :
    sumInt (fun m => alpha m * (rowCount (isOneRun m) row p K : Int)) M +
    sumInt (fun m => beta m * (rowCount (isOneRun01 m) row p K : Int)) M ≤
      phiMax +
      sumInt (fun m => ((alpha m).natAbs : Int) * (m : Int) +
                       ((beta m).natAbs : Int) * (m : Int)) M := by
  have hsite : ∀ i : Int,
      stepCoeff alpha M (blackRunCap row M (i + 1)) +
      (if !row (i + 1) && row (i + 2) then stepCoeff beta M (blackRunCap row M i) else 0) -
      cumBlack alpha M (blackRunCap row M (i + 1)) ≤
        -cumBlack alpha M (blackRunCap row M i) := by
    intro i
    have hu : blackRunCap row M i ≤ M := blackRunCap_le row M i
    rw [blackRunCap_step row M i]
    cases hr1 : row (i + 1) with
    | true =>
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        Int.add_zero]
      by_cases hlt : blackRunCap row M i < M
      · rw [Nat.min_eq_left (by omega : blackRunCap row M i + 1 ≤ M), cumBlack]; omega
      · have heq : blackRunCap row M i = M := by omega
        rw [Nat.min_eq_right (by omega : M ≤ blackRunCap row M i + 1), heq]; omega
    | false =>
      simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, stepCoeff_zero,
        cumBlack, Int.zero_add, Int.sub_zero]
      cases hr2 : row (i + 2) with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have := hS (blackRunCap row M i) hu; omega
      | true =>
        simp only [ite_true]
        have := hSE (blackRunCap row M i) hu; omega
  have htele : ∀ k,
      sumInt (fun m => alpha m * (rowCount (isOneRun m) row (p + 2 - (m : Int)) k : Int)) M +
      sumInt (fun m => beta m * (rowCount (isOneRun01 m) row (p + 1 - (m : Int)) k : Int)) M -
      cumBlack alpha M (blackRunCap row M (p + (k : Int))) ≤
        -cumBlack alpha M (blackRunCap row M p) := by
    intro k
    induction k with
    | zero =>
      simp only [rowCount, score, Int.ofNat_zero, Int.add_zero, sumInt_zero_mul]; omega
    | succ k ih =>
      have hstepA : ∀ U ≤ M,
          sumInt (fun m => alpha m *
            (rowCount (isOneRun m) row (p + 2 - (m : Int)) (k + 1) : Int)) U -
          sumInt (fun m => alpha m *
            (rowCount (isOneRun m) row (p + 2 - (m : Int)) k : Int)) U =
            sumInt (fun m => if m ≤ blackRunCap row M (p + (k : Int) + 1) then alpha m else 0) U := by
        intro U
        induction U with
        | zero => intro _; simp [sumInt]
        | succ U ihU =>
          intro hUM
          have hprev := ihU (by omega)
          rw [sumInt, sumInt, sumInt]
          have hiff := blackRunCap_ge_iff_isOneRun row M (U + 1) (by omega) hUM (p + (k : Int) + 1)
          have hrc : (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) (k + 1) : Int) =
              (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) k : Int) +
              ((isOneRun (U + 1) row (p + (k : Int) + 1 - ((U + 1 - 1 : Nat) : Int))).toNat : Int) := by
            simp only [rowCount, score, Int.natCast_add]
            rw [show p + 2 - ((U : Int) + ((1 : Nat) : Int)) + (k : Int) =
              p + (k : Int) + 1 - ((U + 1 - 1 : Nat) : Int) by omega]
          rw [hrc, Int.mul_add]
          by_cases hle : U + 1 ≤ blackRunCap row M (p + (k : Int) + 1)
          · rw [hiff.mp hle]
            simp only [hle, ite_true, Bool.toNat_true, Int.natCast_one, Int.mul_one]
            omega
          · have hf : isOneRun (U + 1) row (p + (k : Int) + 1 - ((U + 1 - 1 : Nat) : Int)) =
                false := by
              cases he : isOneRun (U + 1) row (p + (k : Int) + 1 - ((U + 1 - 1 : Nat) : Int)) with
              | false => rfl
              | true => exact False.elim (hle (hiff.mpr he))
            rw [hf]
            simp only [hle, ite_false, Bool.toNat_false, Int.ofNat_zero, Int.mul_zero]
            omega
      have hstepB : ∀ U ≤ M,
          sumInt (fun m => beta m *
            (rowCount (isOneRun01 m) row (p + 1 - (m : Int)) (k + 1) : Int)) U -
          sumInt (fun m => beta m *
            (rowCount (isOneRun01 m) row (p + 1 - (m : Int)) k : Int)) U =
            if !row (p + (k : Int) + 1) && row (p + (k : Int) + 2) then
              sumInt (fun m => if m ≤ blackRunCap row M (p + (k : Int)) then beta m else 0) U
            else 0 := by
        intro U
        induction U with
        | zero => intro _; simp [sumInt]
        | succ U ihU =>
          intro hUM
          have hprev := ihU (by omega)
          rw [sumInt, sumInt]
          have hiff := blackRunCap_ge_iff_isOneRun row M (U + 1) (by omega) hUM (p + (k : Int))
          have hrc : (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) (k + 1) : Int) =
              (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) k : Int) +
              (((isOneRun (U + 1) row (p + (k : Int) - ((U + 1 - 1 : Nat) : Int)) &&
                (!row (p + (k : Int) + 1) && row (p + (k : Int) + 2))).toNat) : Int) := by
            simp only [rowCount, score, Int.natCast_add]
            congr 2
            unfold isOneRun01
            rw [show p + 1 - ((U : Int) + ((1 : Nat) : Int)) + (k : Int) =
                  p + (k : Int) - ((U + 1 - 1 : Nat) : Int) by omega,
                show p + (k : Int) - ((U + 1 - 1 : Nat) : Int) + ((U + 1 : Nat) : Int) =
                  p + (k : Int) + 1 by omega,
                show p + (k : Int) + 1 + 1 = p + (k : Int) + 2 by omega,
                Bool.and_assoc]
          rw [hrc, Int.mul_add]
          cases hc : (!row (p + (k : Int) + 1) && row (p + (k : Int) + 2)) with
          | false =>
            rw [hc] at hprev
            simp only [Bool.and_false, Bool.false_eq_true, ite_false, Bool.toNat_false,
              Int.ofNat_zero, Int.mul_zero] at hprev ⊢
            omega
          | true =>
            rw [hc] at hprev
            simp only [Bool.and_true, ite_true] at hprev ⊢
            rw [sumInt]
            by_cases hle : U + 1 ≤ blackRunCap row M (p + (k : Int))
            · rw [hiff.mp hle]
              simp only [hle, ite_true, Bool.toNat_true, Int.natCast_one, Int.mul_one]
              omega
            · have hf : isOneRun (U + 1) row (p + (k : Int) - ((U + 1 - 1 : Nat) : Int)) =
                  false := by
                cases he : isOneRun (U + 1) row (p + (k : Int) - ((U + 1 - 1 : Nat) : Int)) with
                | false => rfl
                | true => exact False.elim (hle (hiff.mpr he))
              rw [hf]
              simp only [hle, ite_false, Bool.toNat_false, Int.ofNat_zero, Int.mul_zero]
              omega
      have hA := hstepA M (Nat.le_refl M)
      have hB := hstepB M (Nat.le_refl M)
      have hst := hsite (p + (k : Int))
      change _ = stepCoeff alpha M (blackRunCap row M (p + (k : Int) + 1)) at hA
      change _ = if !row (p + (k : Int) + 1) && row (p + (k : Int) + 2) then
        stepCoeff beta M (blackRunCap row M (p + (k : Int))) else 0 at hB
      rw [show p + ((k + 1 : Nat) : Int) = p + (k : Int) + 1 by omega]
      omega
  have hS_end := hS (blackRunCap row M (p + (K : Int))) (blackRunCap_le row M (p + (K : Int)))
  have hPhi_st := hPhi (blackRunCap row M p) (blackRunCap_le row M p)
  have hunshift : ∀ U,
      (sumInt (fun m => alpha m * (rowCount (isOneRun m) row p K : Int)) U -
       sumInt (fun m => alpha m * (rowCount (isOneRun m) row (p + 2 - (m : Int)) K : Int)) U) +
      (sumInt (fun m => beta m * (rowCount (isOneRun01 m) row p K : Int)) U -
       sumInt (fun m => beta m * (rowCount (isOneRun01 m) row (p + 1 - (m : Int)) K : Int)) U) ≤
        sumInt (fun m => ((alpha m).natAbs : Int) * (m : Int) +
                         ((beta m).natAbs : Int) * (m : Int)) U := by
    intro U
    induction U with
    | zero => simp [sumInt]
    | succ U ihU =>
      simp only [sumInt]
      have ha := rowCount_shift (isOneRun (U + 1)) row p (2 - ((U + 1 : Nat) : Int)) K
      rw [show p + (2 - ((U + 1 : Nat) : Int)) = p + 2 - ((U + 1 : Nat) : Int) by omega] at ha
      have hb := rowCount_shift (isOneRun01 (U + 1)) row p (1 - ((U + 1 : Nat) : Int)) K
      rw [show p + (1 - ((U + 1 : Nat) : Int)) = p + 1 - ((U + 1 : Nat) : Int) by omega] at hb
      have hmul_a : alpha (U + 1) * ((rowCount (isOneRun (U + 1)) row p K : Int) -
          (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) K : Int)) ≤
          ((alpha (U + 1)).natAbs : Int) * ((U + 1 : Nat) : Int) := by
        have hdiff : -((U + 1 : Nat) : Int) ≤
            (rowCount (isOneRun (U + 1)) row p K : Int) -
            (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) K : Int) ∧
            (rowCount (isOneRun (U + 1)) row p K : Int) -
            (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) K : Int) ≤
            ((U + 1 : Nat) : Int) := by omega
        by_cases hpos : 0 ≤ alpha (U + 1)
        · rw [show ((alpha (U + 1)).natAbs : Int) = alpha (U + 1) by omega]
          exact Int.mul_le_mul_of_nonneg_left hdiff.2 hpos
        · have h1 := Int.mul_le_mul_of_nonneg_left
            (show -((rowCount (isOneRun (U + 1)) row p K : Int) -
              (rowCount (isOneRun (U + 1)) row (p + 2 - ((U + 1 : Nat) : Int)) K : Int)) ≤
              ((U + 1 : Nat) : Int) by omega)
            (show (0 : Int) ≤ -alpha (U + 1) by omega)
          rw [show ((alpha (U + 1)).natAbs : Int) = -alpha (U + 1) by omega]; grind
      have hmul_b : beta (U + 1) * ((rowCount (isOneRun01 (U + 1)) row p K : Int) -
          (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) K : Int)) ≤
          ((beta (U + 1)).natAbs : Int) * ((U + 1 : Nat) : Int) := by
        have hdiff : -((U + 1 : Nat) : Int) ≤
            (rowCount (isOneRun01 (U + 1)) row p K : Int) -
            (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) K : Int) ∧
            (rowCount (isOneRun01 (U + 1)) row p K : Int) -
            (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) K : Int) ≤
            ((U + 1 : Nat) : Int) := by omega
        by_cases hpos : 0 ≤ beta (U + 1)
        · rw [show ((beta (U + 1)).natAbs : Int) = beta (U + 1) by omega]
          exact Int.mul_le_mul_of_nonneg_left hdiff.2 hpos
        · have h1 := Int.mul_le_mul_of_nonneg_left
            (show -((rowCount (isOneRun01 (U + 1)) row p K : Int) -
              (rowCount (isOneRun01 (U + 1)) row (p + 1 - ((U + 1 : Nat) : Int)) K : Int)) ≤
              ((U + 1 : Nat) : Int) by omega)
            (show (0 : Int) ≤ -beta (U + 1) by omega)
          rw [show ((beta (U + 1)).natAbs : Int) = -beta (U + 1) by omega]; grind
      rw [Int.mul_sub] at hmul_a hmul_b
      omega
  have htK := htele K
  have huM := hunshift M
  omega

private theorem sumInt_bulk_succ (P : Nat → (Int → Bool) → Int → Bool) (w : Nat → Int)
    (x : Int → Bool) (p : Int) (S K N U : Nat) :
    sumInt (fun m => w m * (bulkCount (P m) x p S K (N + 1) : Int)) U =
      sumInt (fun m => w m * (bulkCount (P m) x p S K N : Int)) U +
      sumInt (fun m => w m * (rowCount (P m) (evol x (S + N)) p K : Int)) U := by
  induction U with
  | zero => rfl
  | succ U ih =>
    rw [sumInt, sumInt, sumInt, ih]
    simp only [bulkCount, Int.natCast_add, Int.mul_add]
    omega

private theorem black_run_potential_bulk (alpha beta : Nat → Int) (M : Nat) (phiMax errShift : Int)
    (hS : ∀ u ≤ M, cumBlack alpha M u ≤ 0)
    (hSE : ∀ u ≤ M, cumBlack alpha M u + stepCoeff beta M u ≤ 0)
    (hTop : stepCoeff alpha M M ≤ 0)
    (hPhi : ∀ u ≤ M, -cumBlack alpha M u ≤ phiMax)
    (hShift : sumInt (fun m => ((alpha m).natAbs : Int) * (m : Int) +
                               ((beta m).natAbs : Int) * (m : Int)) M ≤ errShift)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    sumInt (fun m => alpha m * (bulkCount (isOneRun m) x p S K N : Int)) M +
    sumInt (fun m => beta m * (bulkCount (isOneRun01 m) x p S K N : Int)) M ≤
      (phiMax + errShift) * (N : Int) := by
  induction N with
  | zero =>
    simp only [bulkCount, Int.ofNat_zero, Int.mul_zero, sumInt_const]
    omega
  | succ N ih =>
    rw [sumInt_bulk_succ isOneRun alpha x p S K N M,
        sumInt_bulk_succ isOneRun01 beta x p S K N M]
    have hrow := black_run_potential_row alpha beta M phiMax hS hSE hTop hPhi
      (evol x (S + N)) p K
    have hmul : (phiMax + errShift) * ((N + 1 : Nat) : Int) =
        (phiMax + errShift) * (N : Int) + (phiMax + errShift) := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    omega

private theorem discrete_convex_le_endpoints (f : Nat → Int) (a b : Nat) (hab : a ≤ b)
    (hconv : ∀ u, a ≤ u → u + 2 ≤ b → f (u + 1) - f u ≤ f (u + 2) - f (u + 1))
    (ha : f a ≤ 0) (hb : f b ≤ 0) : ∀ u, a ≤ u → u ≤ b → f u ≤ 0 := by
  have hright : ∀ u, a ≤ u → u < b → 0 ≤ f (u + 1) - f u → f u ≤ f b := by
    intro u hau hub hpos
    have hind : ∀ d, u + d ≤ b →
        f u ≤ f (u + d) ∧ (u + d < b → 0 ≤ f (u + d + 1) - f (u + d)) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨Int.le_refl _, fun _ => hpos⟩
      | succ d ihd =>
        intro hd
        have ⟨hle, hstep⟩ := ihd (by omega)
        have hd0 := hstep (by omega)
        refine ⟨by rw [show u + (d + 1) = u + d + 1 by omega]; omega, fun hlt => ?_⟩
        have hc := hconv (u + d) (by omega) (by omega)
        rw [show u + (d + 1) = u + d + 1 by omega, show u + d + 1 + 1 = u + d + 2 by omega]
        omega
    have h := (hind (b - u) (by omega)).1
    rwa [show u + (b - u) = b by omega] at h
  have hleft : ∀ u, a < u → u ≤ b → f u - f (u - 1) ≤ 0 → f u ≤ f a := by
    intro u hau hub hneg
    have hind : ∀ d, d ≤ u - a →
        f u ≤ f (u - d) ∧ (d < u - a → f (u - d) - f (u - d - 1) ≤ 0) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨Int.le_refl _, fun _ => hneg⟩
      | succ d ihd =>
        intro hd
        have ⟨hle, hstep⟩ := ihd (by omega)
        have hd0 := hstep (by omega)
        refine ⟨by rw [show u - (d + 1) = u - d - 1 by omega]; omega, fun hlt => ?_⟩
        have hc := hconv (u - d - 2) (by omega) (by omega)
        rw [show u - d - 2 + 1 = u - d - 1 by omega, show u - d - 2 + 2 = u - d by omega] at hc
        rw [show u - (d + 1) = u - d - 1 by omega, show u - d - 1 - 1 = u - d - 2 by omega]
        omega
    have h := (hind (u - a) (by omega)).1
    rwa [show u - (u - a) = a by omega] at h
  intro u hau hub
  by_cases hua : u = a
  · subst hua; exact ha
  · by_cases hstep : 0 ≤ f u - f (u - 1)
    · by_cases hub' : u = b
      · subst hub'; exact hb
      · have hc := hconv (u - 1) (by omega) (by omega)
        rw [show u - 1 + 1 = u by omega, show u - 1 + 2 = u + 1 by omega] at hc
        have hr := hright u hau (by omega) (by omega)
        omega
    · have hl := hleft u (by omega) hub (by omega)
      omega

private theorem zeroRun_preimage_chain (a cnt : Nat) (ha : 2 ≤ a) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun a) x p S K N : Int) -
    (bulkCount (isZeroRun (a + 2 * cnt)) x p S K N : Int) -
    (cnt : Int) * ((K : Int) + (N : Int)) ≤
      sumInt (fun j =>
        (bulkCount (isOneRun (a + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (a + 2 * j - 2)) x p S K N : Int)) cnt ∧
    sumInt (fun j =>
        (bulkCount (isOneRun (a + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (a + 2 * j - 2)) x p S K N : Int)) cnt ≤
      (bulkCount (isZeroRun a) x p S K N : Int) -
      (bulkCount (isZeroRun (a + 2 * cnt)) x p S K N : Int) +
      (cnt : Int) * ((K : Int) + (N : Int)) := by
  induction cnt with
  | zero => simp [sumInt]
  | succ cnt ih =>
    simp only [sumInt]
    have hstep := zeroRun_preimage_bulk (a + 2 * cnt) (by omega) x p S K N
    have e1 : a + 2 * (cnt + 1) = a + 2 * cnt + 2 := by omega
    have e2 : a + 2 * (cnt + 1) - 1 = a + 2 * cnt + 1 := by omega
    have e3 : a + 2 * (cnt + 1) - 2 = a + 2 * cnt := by omega
    rw [e2, e3, e1]
    have hmul : ((cnt + 1 : Nat) : Int) * ((K : Int) + (N : Int)) =
        (cnt : Int) * ((K : Int) + (N : Int)) + ((K : Int) + (N : Int)) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-! ### Section 4: Family A — Universal even-odd white-run inequality and unrestricted 3/(r+4) -/

private def alphaA (r m : Nat) : Int :=
  if m ≤ 2 then 0
  else if m % 2 = 0 then (r : Int)
  else -((r : Int) - 1)

private def betaA (r m : Nat) : Int :=
  if m ≤ 1 then 0
  else if 2 * r < m then 0
  else if m % 2 = 1 then (r : Int)
  else -((r : Int) - 1)

private theorem stepCoeff_alphaA (r u : Nat) (hu : u ≤ 2 * r + 1) :
    stepCoeff (alphaA r) (2 * r + 1) u =
      (r : Int) * (((u - 2) / 2 : Nat) : Int) -
      ((r : Int) - 1) * (((u - 1) / 2 : Nat) : Int) := by
  have hgen : ∀ U ≤ 2 * r + 1,
      sumInt (fun m => if m ≤ u then alphaA r m else 0) U =
        (r : Int) * (((min u U - 2) / 2 : Nat) : Int) -
        ((r : Int) - 1) * (((min u U - 1) / 2 : Nat) : Int) := by
    intro U
    induction U with
    | zero => intro _; simp [sumInt]
    | succ U ih =>
      intro hU
      simp only [sumInt, ih (by omega)]
      by_cases hle : U + 1 ≤ u
      · have hm1 : min u (U + 1) = U + 1 := by simp only [Nat.min_def]; split <;> omega
        have hm0 : min u U = U := by simp only [Nat.min_def]; split <;> omega
        rw [hm1, hm0]; simp only [hle, ite_true, alphaA]
        by_cases h2 : U + 1 ≤ 2
        · simp only [h2, ite_true]
          have hd1 : (U + 1 - 2) / 2 = 0 := by omega
          have hd2 : (U + 1 - 1) / 2 = 0 := by omega
          have hd3 : (U - 2) / 2 = 0 := by omega
          have hd4 : (U - 1) / 2 = 0 := by omega
          rw [hd1, hd2, hd3, hd4]; omega
        · simp only [h2, ite_false]
          by_cases hev : (U + 1) % 2 = 0
          · simp only [hev, ite_true]
            have hd1 : (U + 1 - 2) / 2 = (U - 2) / 2 + 1 := by omega
            have hd2 : (U + 1 - 1) / 2 = (U - 1) / 2 := by omega
            rw [hd1, hd2, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
          · simp only [hev, ite_false]
            have hd1 : (U + 1 - 2) / 2 = (U - 2) / 2 := by omega
            have hd2 : (U + 1 - 1) / 2 = (U - 1) / 2 + 1 := by omega
            rw [hd1, hd2, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
      · have hm1 : min u (U + 1) = min u U := by simp only [Nat.min_def]; split <;> split <;> omega
        rw [hm1]; simp [hle]
  have h := hgen (2 * r + 1) (Nat.le_refl _)
  rw [show min u (2 * r + 1) = u by simp only [Nat.min_def]; split <;> omega] at h
  exact h

private theorem stepCoeff_betaA (r u : Nat) (hu : u ≤ 2 * r + 1) :
    stepCoeff (betaA r) (2 * r + 1) u =
      (r : Int) * (((min u (2 * r) - 1) / 2 : Nat) : Int) -
      ((r : Int) - 1) * ((min u (2 * r) / 2 : Nat) : Int) := by
  have hgen : ∀ U ≤ 2 * r + 1,
      sumInt (fun m => if m ≤ u then betaA r m else 0) U =
        (r : Int) * (((min (min u (2 * r)) U - 1) / 2 : Nat) : Int) -
        ((r : Int) - 1) * ((min (min u (2 * r)) U / 2 : Nat) : Int) := by
    intro U
    induction U with
    | zero => intro _; simp [sumInt]
    | succ U ih =>
      intro hU
      simp only [sumInt, ih (by omega)]
      by_cases hle : U + 1 ≤ u
      · by_cases htop : 2 * r < U + 1
        · have hm1 : min (min u (2 * r)) (U + 1) = min (min u (2 * r)) U := by
            simp only [Nat.min_def]; split <;> split <;> split <;> omega
          rw [hm1]; simp [hle, betaA, htop]
        · have hm1 : min (min u (2 * r)) (U + 1) = U + 1 := by
            simp only [Nat.min_def]; split <;> split <;> omega
          have hm0 : min (min u (2 * r)) U = U := by
            simp only [Nat.min_def]; split <;> split <;> omega
          rw [hm1, hm0]; simp only [hle, ite_true, betaA, htop, ite_false]
          by_cases h1 : U + 1 ≤ 1
          · simp only [h1, ite_true]
            have : U = 0 := by omega
            subst this; simp
          · simp only [h1, ite_false]
            by_cases hodd : (U + 1) % 2 = 1
            · simp only [hodd, ite_true]
              have hd1 : (U + 1 - 1) / 2 = (U - 1) / 2 + 1 := by omega
              have hd2 : (U + 1) / 2 = U / 2 := by omega
              rw [hd1, hd2, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
            · simp only [hodd, ite_false]
              have hd1 : (U + 1 - 1) / 2 = (U - 1) / 2 := by omega
              have hd2 : (U + 1) / 2 = U / 2 + 1 := by omega
              rw [hd1, hd2, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
      · have hm1 : min (min u (2 * r)) (U + 1) = min (min u (2 * r)) U := by
          simp only [Nat.min_def]; split <;> split <;> split <;> omega
        rw [hm1]; simp [hle]
  have h := hgen (2 * r + 1) (Nat.le_refl _)
  rw [Nat.min_eq_left (by omega : min u (2 * r) ≤ 2 * r + 1)] at h
  exact h

private theorem cumBlack_alphaA (r u : Nat) (hu : u ≤ 2 * r + 1) :
    cumBlack (alphaA r) (2 * r + 1) u =
      if u = 0 then 0
      else if u % 2 = 0 then -(((u / 2 : Nat) : Int) - 1) * ((r : Int) - (u / 2 : Nat))
      else -((u / 2 : Nat) : Int) * ((r : Int) - (u / 2 : Nat)) := by
  induction u with
  | zero => simp [cumBlack]
  | succ u ih =>
    rw [cumBlack, ih (by omega), stepCoeff_alphaA r (u + 1) hu]
    cases u with
    | zero => simp
    | succ u' =>
      by_cases hev : (u' + 2) % 2 = 0
      · have hodd : (u' + 1) % 2 ≠ 0 := by omega
        have hd1 : (u' + 2) / 2 = (u' + 1) / 2 + 1 := by omega
        have hd2 : (u' + 2 - 2) / 2 = (u' + 1) / 2 := by omega
        have hd3 : (u' + 2 - 1) / 2 = (u' + 1) / 2 := by omega
        simp only [show u' + 2 ≠ 0 by omega, show u' + 1 ≠ 0 by omega, hev, hodd, ite_false,
          ite_true, hd1, hd2, hd3]
        grind
      · have hev0 : (u' + 1) % 2 = 0 := by omega
        have hd1 : (u' + 2) / 2 = (u' + 1) / 2 := by omega
        have hd2 : (u' + 2 - 2) / 2 = (u' + 1) / 2 - 1 := by omega
        have hd3 : (u' + 2 - 1) / 2 = (u' + 1) / 2 := by omega
        simp only [show u' + 2 ≠ 0 by omega, show u' + 1 ≠ 0 by omega, hev, hev0, ite_false,
          ite_true, hd1, hd2, hd3]
        have hcast : (((u' + 1) / 2 - 1 : Nat) : Int) = (((u' + 1) / 2 : Nat) : Int) - 1 := by omega
        rw [hcast]
        grind

/-- Universal even-odd white-run inequality for all `r ≥ 1`, valid for every initial row and
every `K × N` rectangle with no white-run cap and no finite table:
`r (Z(0^3) - Z(0^{2r+1})) ≤ (r - 1) (Z(0^2) - Z(0^{2r+2})) + O_r(K + N)`. -/
theorem even_odd_zeroRun_ineq (r : Nat) (hr : 1 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat) :
    (r : Int) * ((bulkCount (isZeroRun 3) x p S K N : Int) -
                 (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int)) ≤
      ((r : Int) - 1) * ((bulkCount (isZeroRun 2) x p S K N : Int) -
                         (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int)) +
      (2 * (r : Int) * (r : Int)) * (K : Int) +
      (12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int)) * (N : Int) := by
  have hodd := zeroRun_preimage_chain 3 (r - 1) (by omega) x p S K N
  have heven := zeroRun_preimage_chain 2 r (by omega) x p S K N
  rw [show 3 + 2 * (r - 1) = 2 * r + 1 by omega] at hodd
  rw [show 2 + 2 * r = 2 * r + 2 by omega] at heven
  have hcomb :
      (r : Int) * sumInt (fun j =>
        (bulkCount (isOneRun (3 + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (3 + 2 * j - 2)) x p S K N : Int)) (r - 1) -
      ((r : Int) - 1) * sumInt (fun j =>
        (bulkCount (isOneRun (2 + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (2 + 2 * j - 2)) x p S K N : Int)) r =
      sumInt (fun m => alphaA r m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * r + 1) +
      sumInt (fun m => betaA r m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * r + 1) := by
    have hbTop : betaA r (2 * r + 1) = 0 := by
      unfold betaA; simp [show ¬ (2 * r + 1 ≤ 1) by omega, show 2 * r < 2 * r + 1 by omega]
    have hsplit : ∀ k : Nat, 1 ≤ k → k ≤ r →
        sumInt (fun m => alphaA r m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * k + 1) +
        sumInt (fun m => betaA r m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * k) =
          (r : Int) * sumInt (fun j =>
            (bulkCount (isOneRun (3 + 2 * j - 1)) x p S K N : Int) +
            (bulkCount (isOneRun01 (3 + 2 * j - 2)) x p S K N : Int)) (k - 1) -
          ((r : Int) - 1) * sumInt (fun j =>
            (bulkCount (isOneRun (2 + 2 * j - 1)) x p S K N : Int) +
            (bulkCount (isOneRun01 (2 + 2 * j - 2)) x p S K N : Int)) k := by
      intro k
      induction k with
      | zero => intro h1 _; omega
      | succ k ih =>
        intro _ hkr
        cases k with
        | zero =>
          simp only [Nat.zero_add, Nat.sub_self, sumInt]
          have ha1 : alphaA r 1 = 0 := by unfold alphaA; simp
          have ha2 : alphaA r 2 = 0 := by unfold alphaA; simp
          have ha3 : alphaA r 3 = -((r : Int) - 1) := by unfold alphaA; simp
          have hb1 : betaA r 1 = 0 := by unfold betaA; simp
          have hb2 : betaA r 2 = -((r : Int) - 1) := by
            unfold betaA; simp [show ¬ (2 * r < 2) by omega]
          rw [ha1, ha2, ha3, hb1, hb2]; grind
        | succ k' =>
          have ih' := ih (by omega) (by omega)
          have h1 : 2 * (k' + 2) + 1 = (2 * (k' + 1) + 1) + 2 := by omega
          have h2 : 2 * (k' + 2) = 2 * (k' + 1) + 2 := by omega
          have h3 : (k' + 2) - 1 = k' + 1 := by omega
          have h4 : (k' + 1) - 1 = k' := by omega
          have hsum2 : ∀ (f : Nat → Int) (n : Nat),
              sumInt f (n + 2) = sumInt f n + f (n + 1) + f (n + 2) := fun _ _ => rfl
          rw [h4] at ih'
          rw [h1, h2, h3]
          conv => lhs; rw [hsum2, hsum2]
          conv => rhs; rw [sumInt, sumInt]
          have ha1 : alphaA r (2 * (k' + 1) + 1 + 1) = (r : Int) := by
            unfold alphaA; simp [show ¬ (2 * (k' + 1) + 1 + 1 ≤ 2) by omega,
              show (2 * (k' + 1) + 1 + 1) % 2 = 0 by omega]
          have ha2 : alphaA r (2 * (k' + 1) + 1 + 2) = -((r : Int) - 1) := by
            unfold alphaA; simp [show ¬ (2 * (k' + 1) + 1 + 2 ≤ 2) by omega]
          have hb1 : betaA r (2 * (k' + 1) + 1) = (r : Int) := by
            unfold betaA; simp [show ¬ (2 * (k' + 1) + 1 ≤ 1) by omega,
              show ¬ (2 * r < 2 * (k' + 1) + 1) by omega,
              show (2 * (k' + 1) + 1) % 2 = 1 by omega]
          have hb2 : betaA r (2 * (k' + 1) + 2) = -((r : Int) - 1) := by
            unfold betaA; simp [show ¬ (2 * (k' + 1) + 2 ≤ 1) by omega,
              show ¬ (2 * r < 2 * (k' + 1) + 2) by omega]
          have hi1 : 3 + 2 * (k' + 1) - 1 = 2 * (k' + 1) + 1 + 1 := by omega
          have hi2 : 3 + 2 * (k' + 1) - 2 = 2 * (k' + 1) + 1 := by omega
          have hi3 : 2 + 2 * (k' + 1 + 1) - 1 = 2 * (k' + 1) + 1 + 2 := by omega
          have hi4 : 2 + 2 * (k' + 1 + 1) - 2 = 2 * (k' + 1) + 2 := by omega
          rw [ha1, ha2, hb1, hb2, hi1, hi2, hi3, hi4]
          have heq1 : (r : Int) * (sumInt (fun j =>
              (bulkCount (isOneRun (3 + 2 * j - 1)) x p S K N : Int) +
              (bulkCount (isOneRun01 (3 + 2 * j - 2)) x p S K N : Int)) k' +
              ((bulkCount (isOneRun (2 * (k' + 1) + 1 + 1)) x p S K N : Int) +
               (bulkCount (isOneRun01 (2 * (k' + 1) + 1)) x p S K N : Int))) =
            (r : Int) * sumInt (fun j =>
              (bulkCount (isOneRun (3 + 2 * j - 1)) x p S K N : Int) +
              (bulkCount (isOneRun01 (3 + 2 * j - 2)) x p S K N : Int)) k' +
            (r : Int) * (bulkCount (isOneRun (2 * (k' + 1) + 1 + 1)) x p S K N : Int) +
            (r : Int) * (bulkCount (isOneRun01 (2 * (k' + 1) + 1)) x p S K N : Int) := by grind
          have heq2 : ((r : Int) - 1) * (sumInt (fun j =>
              (bulkCount (isOneRun (2 + 2 * j - 1)) x p S K N : Int) +
              (bulkCount (isOneRun01 (2 + 2 * j - 2)) x p S K N : Int)) (k' + 1) +
              ((bulkCount (isOneRun (2 * (k' + 1) + 1 + 2)) x p S K N : Int) +
               (bulkCount (isOneRun01 (2 * (k' + 1) + 2)) x p S K N : Int))) =
            ((r : Int) - 1) * sumInt (fun j =>
              (bulkCount (isOneRun (2 + 2 * j - 1)) x p S K N : Int) +
              (bulkCount (isOneRun01 (2 + 2 * j - 2)) x p S K N : Int)) (k' + 1) +
            ((r : Int) - 1) * (bulkCount (isOneRun (2 * (k' + 1) + 1 + 2)) x p S K N : Int) +
            ((r : Int) - 1) * (bulkCount (isOneRun01 (2 * (k' + 1) + 2)) x p S K N : Int) := by grind
          have hneg : ∀ z : Int, -((r : Int) - 1) * z = -(((r : Int) - 1) * z) := fun z => by
            grind
          rw [heq1, heq2, hneg, hneg]
          omega
    have hr_eq := hsplit r hr (Nat.le_refl r)
    change _ = _ + (sumInt (fun m => betaA r m * (bulkCount (isOneRun01 m) x p S K N : Int))
      (2 * r) + betaA r (2 * r + 1) * (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int))
    rw [hbTop]; grind
  have hS : ∀ u ≤ 2 * r + 1, cumBlack (alphaA r) (2 * r + 1) u ≤ 0 := by
    intro u hu
    rw [cumBlack_alphaA r u hu]
    split
    · omega
    · split
      · have := Int.mul_nonneg (show (0 : Int) ≤ ((u / 2 : Nat) : Int) - 1 by omega)
          (show (0 : Int) ≤ (r : Int) - (u / 2 : Nat) by omega)
        grind
      · have := Int.mul_nonneg (show (0 : Int) ≤ (u / 2 : Nat) by omega)
          (show (0 : Int) ≤ (r : Int) - (u / 2 : Nat) by omega)
        grind
  have hSE : ∀ u ≤ 2 * r + 1,
      cumBlack (alphaA r) (2 * r + 1) u + stepCoeff (betaA r) (2 * r + 1) u ≤ 0 := by
    intro u hu
    rw [cumBlack_alphaA r u hu, stepCoeff_betaA r u hu]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases hutop : u = 2 * r + 1
      · subst hutop
        have h1 : (2 * r + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * r + 1) / 2 = r := by omega
        have h3 : min (2 * r + 1) (2 * r) = 2 * r := by simp only [Nat.min_def]; split <;> omega
        have h4 : (2 * r - 1) / 2 = r - 1 := by omega
        have h5 : (2 * r) / 2 = r := by omega
        simp only [hu0, ite_false, h1, h2, h3, h4, h5]
        rw [show ((r - 1 : Nat) : Int) = (r : Int) - 1 by omega]; grind
      · have hmin : min u (2 * r) = u := by simp only [Nat.min_def]; split <;> omega
        rw [hmin]
        by_cases hev : u % 2 = 0
        · have hd1 : (u - 1) / 2 = u / 2 - 1 := by omega
          simp only [hu0, hev, ite_false, ite_true, hd1]
          rw [show ((u / 2 - 1 : Nat) : Int) = ((u / 2 : Nat) : Int) - 1 by omega]
          have := Int.mul_nonneg (show (0 : Int) ≤ (u / 2 : Nat) by omega)
            (show (0 : Int) ≤ (r : Int) - (u / 2 : Nat) by omega)
          grind
        · have hd1 : (u - 1) / 2 = u / 2 := by omega
          simp only [hu0, hev, ite_false, hd1]
          have := Int.mul_nonneg (show (0 : Int) ≤ (u / 2 : Nat) by omega)
            (show (0 : Int) ≤ (r : Int) - 1 - (u / 2 : Nat) by omega)
          grind
  have hTop : stepCoeff (alphaA r) (2 * r + 1) (2 * r + 1) ≤ 0 := by
    rw [stepCoeff_alphaA r (2 * r + 1) (Nat.le_refl _)]
    have h1 : (2 * r + 1 - 2) / 2 = r - 1 := by omega
    have h2 : (2 * r + 1 - 1) / 2 = r := by omega
    rw [h1, h2, show ((r - 1 : Nat) : Int) = (r : Int) - 1 by omega]; grind
  have hPhi : ∀ u ≤ 2 * r + 1, -cumBlack (alphaA r) (2 * r + 1) u ≤ (r : Int) * (r : Int) := by
    intro u hu
    rw [cumBlack_alphaA r u hu]
    split
    · have := Int.mul_nonneg (show (0 : Int) ≤ r by omega) (show (0 : Int) ≤ r by omega); omega
    · split
      · have := Int.mul_le_mul (show ((u / 2 : Nat) : Int) - 1 ≤ r by omega)
          (show (r : Int) - (u / 2 : Nat) ≤ r by omega) (by omega) (by omega)
        grind
      · have := Int.mul_le_mul (show ((u / 2 : Nat) : Int) ≤ r by omega)
          (show (r : Int) - (u / 2 : Nat) ≤ r by omega) (by omega) (by omega)
        grind
  have hShift :
      sumInt (fun m => ((alphaA r m).natAbs : Int) * (m : Int) +
                       ((betaA r m).natAbs : Int) * (m : Int)) (2 * r + 1) ≤
        2 * (r : Int) * (2 * (r : Int) + 1) * (2 * (r : Int) + 1) := by
    have hterm : ∀ k, 1 ≤ k → k ≤ 2 * r + 1 →
        ((alphaA r k).natAbs : Int) * (k : Int) + ((betaA r k).natAbs : Int) * (k : Int) ≤
          2 * (r : Int) * (2 * (r : Int) + 1) := by
      intro k hk1 hk2
      have ha : ((alphaA r k).natAbs : Int) ≤ (r : Int) := by
        unfold alphaA
        split
        · omega
        · split <;> omega
      have hb : ((betaA r k).natAbs : Int) ≤ (r : Int) := by
        unfold betaA
        split
        · omega
        · split
          · omega
          · split <;> omega
      have h1 := Int.mul_le_mul ha (show (k : Int) ≤ 2 * (r : Int) + 1 by omega)
        (by omega) (by omega)
      have h2 := Int.mul_le_mul hb (show (k : Int) ≤ 2 * (r : Int) + 1 by omega)
        (by omega) (by omega)
      grind
    have hle := sumInt_le _ (fun _ => 2 * (r : Int) * (2 * (r : Int) + 1)) (2 * r + 1) hterm
    rw [sumInt_const] at hle
    rw [show ((2 * r + 1 : Nat) : Int) = 2 * (r : Int) + 1 by omega] at hle
    exact hle
  have hblk := black_run_potential_bulk (alphaA r) (betaA r) (2 * r + 1)
    ((r : Int) * (r : Int)) (2 * (r : Int) * (2 * (r : Int) + 1) * (2 * (r : Int) + 1))
    hS hSE hTop hPhi hShift x p S K N
  have h1 := Int.mul_le_mul_of_nonneg_left hodd.1 (show (0 : Int) ≤ r by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left heven.2 (show (0 : Int) ≤ (r : Int) - 1 by omega)
  have hKerr : (r : Int) * (((r - 1 : Nat) : Int) * ((K : Int) + (N : Int))) +
      ((r : Int) - 1) * ((r : Int) * ((K : Int) + (N : Int))) ≤
      2 * (r : Int) * (r : Int) * (K : Int) + 2 * (r : Int) * (r : Int) * (N : Int) := by
    rw [show ((r - 1 : Nat) : Int) = (r : Int) - 1 by omega]
    have hnn : 0 ≤ (r : Int) * ((K : Int) + (N : Int)) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hNerr : ((r : Int) * (r : Int) + 2 * (r : Int) * (2 * (r : Int) + 1) * (2 * (r : Int) + 1)) *
      (N : Int) + 2 * (r : Int) * (r : Int) * (N : Int) ≤
      (12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int)) * (N : Int) := by
    have hcoef : (r : Int) * (r : Int) +
        2 * (r : Int) * (2 * (r : Int) + 1) * (2 * (r : Int) + 1) + 2 * (r : Int) * (r : Int) ≤
        12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int) := by
      have hr2 : (r : Int) ≤ (r : Int) * (r : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ r by omega)
          (show (0 : Int) ≤ r by omega)
        omega
      have hr3 : (r : Int) * (r : Int) ≤ (r : Int) * (r : Int) * (r : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ r by omega)
          (Int.mul_nonneg (show (0 : Int) ≤ r by omega) (show (0 : Int) ≤ r by omega))
        omega
      have hexp : (r : Int) * (r : Int) +
          2 * (r : Int) * (2 * (r : Int) + 1) * (2 * (r : Int) + 1) + 2 * (r : Int) * (r : Int) =
          8 * ((r : Int) * (r : Int) * (r : Int)) + 11 * ((r : Int) * (r : Int)) + 2 * (r : Int) := by
        grind
      have htarget : 12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int) =
          12 * ((r : Int) * (r : Int) * (r : Int)) + 12 * ((r : Int) * (r : Int)) := by grind
      omega
    have hNmul := Int.mul_le_mul_of_nonneg_right hcoef (show (0 : Int) ≤ N by omega)
    rw [Int.add_mul] at hNmul
    exact hNmul
  rw [Int.mul_sub] at h1
  rw [Int.mul_add] at h2
  omega

private theorem bulk_00_eq_000_add_100 (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun 3) x p S K N : Int) + (bulkCount is100 x p S K N : Int) - (N : Int) ≤
      (bulkCount (isZeroRun 2) x p S K N : Int) ∧
    (bulkCount (isZeroRun 2) x p S K N : Int) ≤
      (bulkCount (isZeroRun 3) x p S K N : Int) + (bulkCount is100 x p S K N : Int) + (N : Int) := by
  have hrow : ∀ (row : Int → Bool) (k : Nat),
      rowCount (isZeroRun 2) row (p + 1) k =
        rowCount (isZeroRun 3) row p k + rowCount is100 row p k := by
    intro row k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [rowCount, score] at ih ⊢
      have hpt : (isZeroRun 2 row (p + 1 + (k : Int))).toNat =
          (isZeroRun 3 row (p + (k : Int))).toNat + (is100 row (p + (k : Int))).toNat := by
        simp only [isZeroRun, is100, Bool.and_true]
        rw [show p + 1 + (k : Int) + ((1 : Nat) : Int) = p + (k : Int) + 2 by omega,
            show p + 1 + (k : Int) + ((0 : Nat) : Int) = p + (k : Int) + 1 by omega,
            show p + (k : Int) + ((2 : Nat) : Int) = p + (k : Int) + 2 by omega,
            show p + (k : Int) + ((1 : Nat) : Int) = p + (k : Int) + 1 by omega,
            show p + (k : Int) + ((0 : Nat) : Int) = p + (k : Int) by omega]
        cases row (p + (k : Int)) <;> cases row (p + (k : Int) + 1) <;>
          cases row (p + (k : Int) + 2) <;> decide
      omega
  have hbulk : ∀ n, bulkCount (isZeroRun 2) x (p + 1) S K n =
      bulkCount (isZeroRun 3) x p S K n + bulkCount is100 x p S K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [bulkCount, bulkCount, bulkCount, ih, hrow]; omega
  have hs := bulkCount_shift (isZeroRun 2) x p 1 S K N
  have habs : ((1 : Int).natAbs : Int) = 1 := by decide
  rw [habs, Int.one_mul, hbulk N] at hs
  omega

/-- Family A — Table-free unrestricted `3 / (r + 4)` white-run price inequality for every `r ≥ 2`,
every initial row, and every `K × N` rectangle, with no white-run exclusion hypothesis and no
exterior margin:
`3 K N + (r - 2) Z(101) ≤ (r + 4) B + 3 Z(0^{2r+1}) + 3(r - 1) Z(0^{2r+1} 1) + O_r(K + N)`. -/
theorem unrestricted_white_run_price_three (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    3 * (K * N : Int) + ((r : Int) - 2) * (bulkCount is101 x p S K N : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      3 * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      3 * ((r : Int) - 1) * (bulkCount (isZeroRun1 (2 * r + 1)) x p S K N : Int) +
      (6 * (r : Int) * (r : Int) + 9 * (r : Int)) * (K : Int) +
      (36 * (r : Int) * (r : Int) * (r : Int) + 36 * (r : Int) * (r : Int) +
        21 * (r : Int)) * (N : Int) := by
  have heo := even_odd_zeroRun_ineq r (by omega) x p S K N
  have h1 := bulk_imbalance_exact x p S K N
  have h2 := bulk_empty_event_balance x p S K N
  have h00 := bulk_00_eq_000_add_100 x p S K N
  have hstep := bulk_zeroRun_step (2 * r + 1) x p S K N
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega] at hstep
  have h3_00 : 3 * (bulkCount (isZeroRun 2) x p S K N : Int) ≤
      3 * (K * N : Int) - 4 * (pooled x p S K N : Int) -
      2 * (bulkCount is101 x p S K N : Int) + 7 * (K : Int) + 16 * (N : Int) := by
    omega
  have h3_000 : 3 * (K * N : Int) - 5 * (pooled x p S K N : Int) -
      (bulkCount is101 x p S K N : Int) - 2 * (K : Int) - 5 * (N : Int) ≤
      3 * (bulkCount (isZeroRun 3) x p S K N : Int) := by
    omega
  have ha := Int.mul_le_mul_of_nonneg_left h3_000 (show (0 : Int) ≤ r by omega)
  have hb := Int.mul_le_mul_of_nonneg_left h3_00 (show (0 : Int) ≤ (r : Int) - 1 by omega)
  have heo3 := Int.mul_le_mul_of_nonneg_left heo (show (0 : Int) ≤ 3 by omega)
  have hKerr : (r : Int) * (2 * (K : Int)) + ((r : Int) - 1) * (7 * (K : Int)) +
      3 * (2 * (r : Int) * (r : Int) * (K : Int)) ≤
      (6 * (r : Int) * (r : Int) + 9 * (r : Int)) * (K : Int) := by
    have hK0 : (0 : Int) ≤ K := by omega
    grind
  have hNerr : (r : Int) * (5 * (N : Int)) + ((r : Int) - 1) * (16 * (N : Int)) +
      3 * ((12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int)) * (N : Int)) ≤
      (36 * (r : Int) * (r : Int) * (r : Int) + 36 * (r : Int) * (r : Int) +
        21 * (r : Int)) * (N : Int) := by
    have hN0 : (0 : Int) ≤ N := by omega
    grind
  have he1 : (r : Int) * (3 * (K * N : Int) - 5 * (pooled x p S K N : Int) -
      (bulkCount is101 x p S K N : Int) - 2 * (K : Int) - 5 * (N : Int)) =
      3 * (r : Int) * (K * N : Int) - 5 * (r : Int) * (pooled x p S K N : Int) -
      (r : Int) * (bulkCount is101 x p S K N : Int) - (r : Int) * (2 * (K : Int)) -
      (r : Int) * (5 * (N : Int)) := by grind
  have he2 : ((r : Int) - 1) * (3 * (K * N : Int) - 4 * (pooled x p S K N : Int) -
      2 * (bulkCount is101 x p S K N : Int) + 7 * (K : Int) + 16 * (N : Int)) =
      (3 * (r : Int) - 3) * (K * N : Int) - (4 * (r : Int) - 4) * (pooled x p S K N : Int) -
      (2 * (r : Int) - 2) * (bulkCount is101 x p S K N : Int) + ((r : Int) - 1) * (7 * (K : Int)) +
      ((r : Int) - 1) * (16 * (N : Int)) := by grind
  have he3 : 3 * ((r : Int) * ((bulkCount (isZeroRun 3) x p S K N : Int) -
      (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int))) =
      (r : Int) * (3 * (bulkCount (isZeroRun 3) x p S K N : Int)) -
      3 * (r : Int) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) := by grind
  have he4 : 3 * (((r : Int) - 1) * ((bulkCount (isZeroRun 2) x p S K N : Int) -
      (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int)) +
      (2 * (r : Int) * (r : Int)) * (K : Int) +
      (12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int)) * (N : Int)) =
      ((r : Int) - 1) * (3 * (bulkCount (isZeroRun 2) x p S K N : Int)) -
      3 * ((r : Int) - 1) * (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int) +
      3 * (2 * (r : Int) * (r : Int) * (K : Int)) +
      3 * ((12 * (r : Int) * (r : Int) * (r : Int) + 12 * (r : Int) * (r : Int)) * (N : Int)) := by
    grind
  have he5 : 3 * (r : Int) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) -
      3 * ((r : Int) - 1) * (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int) =
      3 * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      3 * ((r : Int) - 1) * (bulkCount (isZeroRun1 (2 * r + 1)) x p S K N : Int) := by
    have hs : (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) =
        (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int) +
        (bulkCount (isZeroRun1 (2 * r + 1)) x p S K N : Int) := by omega
    rw [hs]; grind
  have he6 : 3 * (r : Int) * (K * N : Int) - (3 * (r : Int) - 3) * (K * N : Int) =
      3 * (K * N : Int) := by grind
  have he7 : 5 * (r : Int) * (pooled x p S K N : Int) -
      (4 * (r : Int) - 4) * (pooled x p S K N : Int) =
      ((r : Int) + 4) * (pooled x p S K N : Int) := by grind
  have he8 : (2 * (r : Int) - 2) * (bulkCount is101 x p S K N : Int) -
      (r : Int) * (bulkCount is101 x p S K N : Int) =
      ((r : Int) - 2) * (bulkCount is101 x p S K N : Int) := by grind
  rw [he1] at ha
  rw [he2] at hb
  rw [he3, he4] at heo3
  omega

/-- Sharp `r = 2` specialization: unrestricted density-half price for five-white windows,
`K N ≤ 2 B + Z(0^5) + Z(0^5 1) + 14 K + 158 N` (attained with equality by period-2 `altZ` and
by pure white triangles). -/
theorem unrestricted_five_white_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) ≤ 2 * (pooled x p S K N : Int) +
      (bulkCount (isZeroRun 5) x p S K N : Int) +
      (bulkCount (isZeroRun1 5) x p S K N : Int) +
      14 * (K : Int) + 158 * (N : Int) := by
  have h := unrestricted_white_run_price_three 2 (by decide) x p S K N
  have h5 : 2 * 2 + 1 = 5 := by decide
  rw [h5] at h
  omega

/-! ### Section 5: Family B — Unrestricted `5 / (r + 9)` family for all `r ≥ 3` -/

private theorem oneRun4_cell (b0 b1 b2 b3 b4 b5 : Bool) :
    (rule b0 b1 b2 && rule b1 b2 b3 && rule b2 b3 b4 && rule b3 b4 b5).toNat ≤
      (b0 && !b1 && !b2 && b3).toNat + (b1 && !b2 && !b3 && b4).toNat +
      (b2 && !b3 && !b4 && b5).toNat := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem oneRun4_row (x : Int → Bool) (p : Int) (t K : Nat) :
    rowCount (isOneRun 4) (evol x (t + 1)) p K ≤
      rowCount is1001 (evol x t) (p - 1) K +
      rowCount is1001 (evol x t) p K +
      rowCount is1001 (evol x t) (p + 1) K := by
  induction K with
  | zero => exact Nat.le_refl 0
  | succ K ih =>
    simp only [rowCount, score] at ih ⊢
    have hcell := oneRun4_cell (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
      (evol x t (p + (K : Int) + 1)) (evol x t (p + (K : Int) + 2))
      (evol x t (p + (K : Int) + 3)) (evol x t (p + (K : Int) + 4))
    have hs0 : evol x (t + 1) (p + (K : Int) + ((0 : Nat) : Int)) =
        rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
          (evol x t (p + (K : Int) + 1)) := by
      have h := evol_succ x t (p + (K : Int))
      simpa only [Int.ofNat_zero, Int.add_zero] using h
    have hs1 : evol x (t + 1) (p + (K : Int) + ((1 : Nat) : Int)) =
        rule (evol x t (p + (K : Int))) (evol x t (p + (K : Int) + 1))
          (evol x t (p + (K : Int) + 2)) := by
      have h := evol_succ x t (p + (K : Int) + 1)
      simpa only [Int.ofNat_one, show p + (K : Int) + 1 - 1 = p + (K : Int) by omega,
        show p + (K : Int) + 1 + 1 = p + (K : Int) + 2 by omega] using h
    have hs2 : evol x (t + 1) (p + (K : Int) + ((2 : Nat) : Int)) =
        rule (evol x t (p + (K : Int) + 1)) (evol x t (p + (K : Int) + 2))
          (evol x t (p + (K : Int) + 3)) := by
      have h := evol_succ x t (p + (K : Int) + 2)
      simpa only [show ((2 : Nat) : Int) = 2 by decide,
        show p + (K : Int) + 2 - 1 = p + (K : Int) + 1 by omega,
        show p + (K : Int) + 2 + 1 = p + (K : Int) + 3 by omega] using h
    have hs3 : evol x (t + 1) (p + (K : Int) + ((3 : Nat) : Int)) =
        rule (evol x t (p + (K : Int) + 2)) (evol x t (p + (K : Int) + 3))
          (evol x t (p + (K : Int) + 4)) := by
      have h := evol_succ x t (p + (K : Int) + 3)
      simpa only [show ((3 : Nat) : Int) = 3 by decide,
        show p + (K : Int) + 3 - 1 = p + (K : Int) + 2 by omega,
        show p + (K : Int) + 3 + 1 = p + (K : Int) + 4 by omega] using h
    have hL : isOneRun 4 (evol x (t + 1)) (p + (K : Int)) =
        (rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
          (evol x t (p + (K : Int) + 1)) &&
         rule (evol x t (p + (K : Int))) (evol x t (p + (K : Int) + 1))
          (evol x t (p + (K : Int) + 2)) &&
         rule (evol x t (p + (K : Int) + 1)) (evol x t (p + (K : Int) + 2))
          (evol x t (p + (K : Int) + 3)) &&
         rule (evol x t (p + (K : Int) + 2)) (evol x t (p + (K : Int) + 3))
          (evol x t (p + (K : Int) + 4))) := by
      simp only [isOneRun, Bool.and_true]
      rw [hs0, hs1, hs2, hs3]
      cases rule (evol x t (p + (K : Int) - 1)) (evol x t (p + (K : Int)))
        (evol x t (p + (K : Int) + 1)) <;>
      cases rule (evol x t (p + (K : Int))) (evol x t (p + (K : Int) + 1))
        (evol x t (p + (K : Int) + 2)) <;>
      cases rule (evol x t (p + (K : Int) + 1)) (evol x t (p + (K : Int) + 2))
        (evol x t (p + (K : Int) + 3)) <;>
      cases rule (evol x t (p + (K : Int) + 2)) (evol x t (p + (K : Int) + 3))
        (evol x t (p + (K : Int) + 4)) <;> decide
    have hR1 : is1001 (evol x t) (p - 1 + (K : Int)) =
        (evol x t (p + (K : Int) - 1) && !evol x t (p + (K : Int)) &&
          !evol x t (p + (K : Int) + 1) && evol x t (p + (K : Int) + 2)) := by
      unfold is1001
      rw [show p - 1 + (K : Int) = p + (K : Int) - 1 by omega,
          show p + (K : Int) - 1 + 1 = p + (K : Int) by omega,
          show p + (K : Int) - 1 + 2 = p + (K : Int) + 1 by omega,
          show p + (K : Int) - 1 + 3 = p + (K : Int) + 2 by omega]
    have hR3 : is1001 (evol x t) (p + 1 + (K : Int)) =
        (evol x t (p + (K : Int) + 1) && !evol x t (p + (K : Int) + 2) &&
          !evol x t (p + (K : Int) + 3) && evol x t (p + (K : Int) + 4)) := by
      unfold is1001
      rw [show p + 1 + (K : Int) = p + (K : Int) + 1 by omega,
          show p + (K : Int) + 1 + 1 = p + (K : Int) + 2 by omega,
          show p + (K : Int) + 1 + 2 = p + (K : Int) + 3 by omega,
          show p + (K : Int) + 1 + 3 = p + (K : Int) + 4 by omega]
    have hR2 : is1001 (evol x t) (p + (K : Int)) =
        (evol x t (p + (K : Int)) && !evol x t (p + (K : Int) + 1) &&
          !evol x t (p + (K : Int) + 2) && evol x t (p + (K : Int) + 3)) := rfl
    rw [hL, hR1, hR2, hR3]
    omega

/-- 64-case preimage bound: every `1111` requires a `1001` one tick earlier at offset `-1`, `0`,
or `+1`, giving `Z(1^4) ≤ 3 Z(1001) + K + 2 N`. -/
theorem oneRun4_le_three_1001 (x : Int → Bool) (p : Int) (S K N : Nat) :
    bulkCount (isOneRun 4) x p S K N ≤
      3 * bulkCount is1001 x p S K N + K + 2 * N := by
  have hsum : ∀ n : Nat,
      bulkCount (isOneRun 4) x p (S + 1) K n ≤
        bulkCount is1001 x (p - 1) S K n + bulkCount is1001 x p S K n +
        bulkCount is1001 x (p + 1) S K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, show S + 1 + n = S + n + 1 by omega]
      have hr := oneRun4_row x p (S + n) K
      omega
  have hN := hsum N
  have ht := bulkCount_time_shift (isOneRun 4) x p S 1 K N
  have hsL := bulkCount_shift is1001 x p (-1) S K N
  have hsR := bulkCount_shift is1001 x p 1 S K N
  rw [show p + (-1 : Int) = p - 1 by omega, show ((-1 : Int).natAbs : Int) = 1 by decide,
    Int.one_mul] at hsL
  rw [show ((1 : Int).natAbs : Int) = 1 by decide, Int.one_mul] at hsR
  omega

private theorem white_five_exact (x : Int → Bool) (p : Int) (S K N : Nat) :
    ((bulkCount (isZeroRun 1) x p S K N : Int) - 2 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      (bulkCount (isZeroRun 5) x p S K N : Int)) -
    ((bulkCount is101 x p S K N : Int) + 2 * (bulkCount is1001 x p S K N : Int) +
      (bulkCount is10001 x p S K N : Int)) ≤ 4 * (N : Int) ∧
    -4 * (N : Int) ≤
    ((bulkCount (isZeroRun 1) x p S K N : Int) - 2 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      (bulkCount (isZeroRun 5) x p S K N : Int)) -
    ((bulkCount is101 x p S K N : Int) + 2 * (bulkCount is1001 x p S K N : Int) +
      (bulkCount is10001 x p S K N : Int)) := by
  have z1 := bulk_zeroRun_step 1 x p S K N
  have z2 := bulk_zeroRun_step 2 x p S K N
  have z3 := bulk_zeroRun_step 3 x p S K N
  have z4 := bulk_zeroRun_step 4 x p S K N
  have r1 := bulk_zeroRun1_step 1 x p S K N
  have r2 := bulk_zeroRun1_step 2 x p S K N
  have r3 := bulk_zeroRun1_step 3 x p S K N
  rw [is1ZeroRun1_1_eq] at r1
  rw [is1ZeroRun1_2_eq] at r2
  rw [is1ZeroRun1_3_eq] at r3
  simp only [show 1 + 1 = 2 by decide, show 2 + 1 = 3 by decide,
    show 3 + 1 = 4 by decide, show 4 + 1 = 5 by decide] at z1 z2 z3 z4 r1 r2 r3
  omega

private def cWeightB (r m : Nat) : Int :=
  if m = 3 then -9 * (r : Int) + 24
  else if m = 2 * r + 1 then -15 * (r : Int) + 40
  else if 5 ≤ m ∧ m ≤ 2 * r - 1 ∧ m % 2 = 1 then 30
  else 0

private def alphaB (r m : Nat) : Int :=
  (if m = 4 then -(6 * (r : Int) + 4) else 0) + (if 1 ≤ m then cWeightB r (m - 1) else 0)

private def betaB (r m : Nat) : Int := cWeightB r m

private theorem stepCoeff_alphaB (r u : Nat) (hr : 3 ≤ r) (hu : u ≤ 2 * r + 2) :
    stepCoeff (alphaB r) (2 * r + 2) u =
      if u ≤ 3 then 0
      else if u ≤ 2 * r + 1 then -15 * (r : Int) + 20 + 30 * (((u - 4) / 2 : Nat) : Int)
      else 0 := by
  induction u with
  | zero => simp [stepCoeff_zero]
  | succ u ih =>
    rw [stepCoeff_succ (alphaB r) (2 * r + 2) u (by omega), ih (by omega)]
    unfold alphaB cWeightB
    by_cases h1 : u + 1 ≤ 3
    · have h0 : u ≤ 3 := by omega
      simp only [h1, h0, ite_true, show u + 1 ≠ 4 by omega, show u + 1 - 1 ≠ 3 by omega,
        show u + 1 - 1 ≠ 2 * r + 1 by omega, show ¬ (5 ≤ u + 1 - 1) by omega,
        false_and, ite_false]; omega
    · by_cases h4 : u + 1 = 4
      · have hu3 : u = 3 := by omega
        rw [h4, hu3]
        simp only [show ¬ (4 ≤ 3) by omega, show 3 ≤ 3 by omega, show 4 ≤ 2 * r + 1 by omega,
          ite_true, ite_false, show (4 : Nat) - 1 = 3 by decide,
          show (1 : Nat) ≤ 4 by decide, show (4 - 4) / 2 = 0 by decide]
        omega
      · by_cases htop : u + 1 = 2 * r + 2
        · rw [htop]
          have hu1 : u = 2 * r + 1 := by omega
          rw [hu1]
          simp only [show ¬ (2 * r + 2 ≤ 3) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
            show ¬ (2 * r + 1 ≤ 3) by omega, show 2 * r + 1 ≤ 2 * r + 1 by omega,
            show 2 * r + 2 ≠ 4 by omega, show 1 ≤ 2 * r + 2 by omega,
            show 2 * r + 2 - 1 = 2 * r + 1 by omega, show 2 * r + 1 ≠ 3 by omega,
            ite_true, ite_false]
          have hd : (2 * r + 1 - 4) / 2 = r - 2 := by omega
          rw [hd, show ((r - 2 : Nat) : Int) = (r : Int) - 2 by omega]
          omega
        · have hu_lo : ¬ (u ≤ 3) := by omega
          have hu_hi : u ≤ 2 * r + 1 := by omega
          have hu1_hi : u + 1 ≤ 2 * r + 1 := by omega
          have hval : alphaB r (u + 1) = if u % 2 = 1 then 30 else 0 := by
            unfold alphaB cWeightB
            simp only [h4, show 1 ≤ u + 1 by omega, show u + 1 - 1 = u by omega,
              show u ≠ 3 by omega, show u ≠ 2 * r + 1 by omega, ite_true, ite_false, Int.zero_add]
            by_cases hp : u % 2 = 1
            · simp [hp, show 5 ≤ u by omega, show u ≤ 2 * r - 1 by omega]
            · simp [hp]
          change (if u ≤ 3 then 0 else if u ≤ 2 * r + 1 then
              -15 * (r : Int) + 20 + 30 * (((u - 4) / 2 : Nat) : Int) else 0) +
            alphaB r (u + 1) = _
          rw [hval]
          simp only [h1, hu_lo, hu_hi, hu1_hi, ite_true, ite_false]
          by_cases hpar : u % 2 = 1
          · have hd : (u + 1 - 4) / 2 = (u - 4) / 2 + 1 := by omega
            simp only [hpar, ite_true, hd,
              Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
            omega
          · have hd : (u + 1 - 4) / 2 = (u - 4) / 2 := by omega
            simp only [hpar, ite_false, hd]
            omega

private theorem stepCoeff_betaB (r u : Nat) (hr : 3 ≤ r) (hu : u ≤ 2 * r + 2) :
    stepCoeff (betaB r) (2 * r + 2) u =
      if u ≤ 2 then 0
      else if u ≤ 2 * r then stepCoeff (alphaB r) (2 * r + 2) (u + 1) + (6 * (r : Int) + 4)
      else 6 * (r : Int) + 4 := by
  induction u with
  | zero => simp [stepCoeff_zero]
  | succ u ih =>
    rw [stepCoeff_succ (betaB r) (2 * r + 2) u (by omega), ih (by omega)]
    by_cases h2 : u + 1 ≤ 2
    · have hb : betaB r (u + 1) = 0 := by
        unfold betaB cWeightB
        split
        · omega
        · split
          · omega
          · split
            · omega
            · rfl
      simp only [h2, show u ≤ 2 by omega, ite_true, hb]; omega
    · by_cases htop : u + 1 = 2 * r + 2
      · rw [htop]
        have hu1 : u = 2 * r + 1 := by omega
        have hb : betaB r (2 * r + 2) = 0 := by
          unfold betaB cWeightB
          simp [show 2 * r + 2 ≠ 3 by omega, show ¬ (2 * r + 2 ≤ 2 * r - 1) by omega]
        rw [hu1, hb]
        simp only [show ¬ (2 * r + 2 ≤ 2) by omega, show ¬ (2 * r + 2 ≤ 2 * r) by omega,
          show ¬ (2 * r + 1 ≤ 2) by omega, show ¬ (2 * r + 1 ≤ 2 * r) by omega, ite_false]
        omega
      · by_cases h2r1 : u + 1 = 2 * r + 1
        · rw [h2r1]
          have hu1 : u = 2 * r := by omega
          rw [hu1]
          have ha := stepCoeff_alphaB r (2 * r + 1) hr (by omega)
          have hb : betaB r (2 * r + 1) = -15 * (r : Int) + 40 := by
            unfold betaB cWeightB; simp [show 2 * r + 1 ≠ 3 by omega]
          rw [hb, ha]
          simp only [show ¬ (2 * r + 1 ≤ 2) by omega, show ¬ (2 * r + 1 ≤ 2 * r) by omega,
            show ¬ (2 * r ≤ 2) by omega, show 2 * r ≤ 2 * r by omega,
            show ¬ (2 * r + 1 ≤ 3) by omega, show 2 * r + 1 ≤ 2 * r + 1 by omega,
            ite_true, ite_false]
          have hd : (2 * r + 1 - 4) / 2 = r - 2 := by omega
          rw [hd, show ((r - 2 : Nat) : Int) = (r : Int) - 2 by omega]
          omega
        · -- Here `3 ≤ u + 1 ≤ 2 * r`.
          have hu1_le : u + 1 ≤ 2 * r := by omega
          have ha2 := stepCoeff_alphaB r (u + 2) hr (by omega)
          have ha1 := stepCoeff_alphaB r (u + 1) hr (by omega)
          by_cases hu3 : u + 1 = 3
          · rw [hu3]
            have hu0 : u = 2 := by omega
            have hb : betaB r 3 = -9 * (r : Int) + 24 := by unfold betaB cWeightB; simp
            rw [hu0, hb]
            have ha4 := stepCoeff_alphaB r 4 hr (by omega)
            rw [show 3 + 1 = 4 by decide, ha4]
            simp only [show ¬ (3 ≤ 2) by omega, show 3 ≤ 2 * r by omega, show 2 ≤ 2 by omega,
              show ¬ (4 ≤ 3) by omega, show 4 ≤ 2 * r + 1 by omega, show (4 - 4) / 2 = 0 by decide,
              ite_true, ite_false]
            omega
          · have hu_gt2 : ¬ (u ≤ 2) := by omega
            have hu_le : u ≤ 2 * r := by omega
            simp only [h2, hu1_le, hu_gt2, hu_le, ite_true, ite_false]
            have hstep : stepCoeff (alphaB r) (2 * r + 2) (u + 2) =
                stepCoeff (alphaB r) (2 * r + 2) (u + 1) + alphaB r (u + 2) :=
              stepCoeff_succ (alphaB r) (2 * r + 2) (u + 1) (by omega)
            have hab : alphaB r (u + 2) = betaB r (u + 1) := by
              unfold alphaB betaB
              simp [show u + 2 ≠ 4 by omega, show 1 ≤ u + 2 by omega]
            rw [hstep, hab]; omega

private theorem cumBlack_alphaB_odd (r m : Nat) (hr : 3 ≤ r) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    cumBlack (alphaB r) (2 * r + 2) (2 * m + 1) =
      10 * ((m : Int) - 1) * (3 * (m : Int) - 3 * (r : Int) - 2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h0 : cumBlack (alphaB r) (2 * r + 2) 0 = 0 := rfl
      have h1 : stepCoeff (alphaB r) (2 * r + 2) 1 = 0 := by
        rw [stepCoeff_alphaB r 1 hr (by omega)]; simp
      have h2 : stepCoeff (alphaB r) (2 * r + 2) 2 = 0 := by
        rw [stepCoeff_alphaB r 2 hr (by omega)]; simp
      have h3 : stepCoeff (alphaB r) (2 * r + 2) 3 = 0 := by
        rw [stepCoeff_alphaB r 3 hr (by omega)]; simp
      change cumBlack (alphaB r) (2 * r + 2) 3 = _
      rw [cumBlack, cumBlack, cumBlack, h0, h1, h2, h3]; grind
    | succ m' =>
      have ih' := ih (by omega) (by omega)
      have heq : 2 * (m' + 2) + 1 = (2 * (m' + 1) + 1) + 2 := by omega
      rw [heq, cumBlack, cumBlack, ih']
      have ha1 := stepCoeff_alphaB r (2 * (m' + 1) + 1 + 1) hr (by omega)
      have ha2 := stepCoeff_alphaB r (2 * (m' + 1) + 1 + 2) hr (by omega)
      rw [ha1, ha2]
      have hd1 : (2 * (m' + 1) + 1 + 1 - 4) / 2 = m' := by omega
      have hd2 : (2 * (m' + 1) + 1 + 2 - 4) / 2 = m' := by omega
      simp only [show ¬ (2 * (m' + 1) + 1 + 1 ≤ 3) by omega,
        show ¬ (2 * (m' + 1) + 1 + 2 ≤ 3) by omega,
        show 2 * (m' + 1) + 1 + 1 ≤ 2 * r + 1 by omega,
        show 2 * (m' + 1) + 1 + 2 ≤ 2 * r + 1 by omega,
        ite_false, ite_true, hd1, hd2]
      grind

private theorem familyB_combine_id
    (r KN B Z03 Z05 Z2r1 Z2r3 Z101 Z1001 Z10001 Z14 Z1301 Z12r2 Z12r101 Sch K N : Int) :
    30 * KN + 6 * (r - 1) * Z101 + (9 * r + 6) * Z10001 + (15 * r - 40) * Z2r3 -
      6 * (r + 9) * B - (15 * r - 10) * Z2r1 =
    (3 * (r + 4) * (3 * KN - 2 * K - 5 * N) - 3 * (r + 4) * (5 * B + 3 * Z03 + Z101)) +
    ((6 * r + 4) * Z14 - (6 * r + 4) * (3 * Z1001 + K + 2 * N)) +
    ((9 * r - 24) * (Z05 + Z14 + Z1301 - K - N) - (9 * r - 24) * Z03) +
    (30 * (Z05 - Z2r1 - (r - 2) * (K + N)) - 30 * Sch) +
    ((15 * r - 40) * (Z2r3 + Z12r2 + Z12r101 - K - N) - (15 * r - 40) * Z2r1) +
    ((9 * r + 6) * (-4 * N) -
      (9 * r + 6) * (((KN - B) - 2 * Z03 + Z05) - (Z101 + 2 * Z1001 + Z10001))) +
    (-(6 * r + 4) * Z14 + (-9 * r + 24) * (Z14 + Z1301) + 30 * Sch +
      (-15 * r + 40) * (Z12r2 + Z12r101)) +
    (3 * (r + 4) * (2 * K) + (6 * r + 4) * K + (9 * r - 24) * K +
      30 * ((r - 2) * K) + (15 * r - 40) * K) +
    (3 * (r + 4) * (5 * N) + (6 * r + 4) * (2 * N) + (9 * r - 24) * N +
      30 * ((r - 2) * N) + (15 * r - 40) * N + (9 * r + 6) * (4 * N)) := by
  grind

/-- Family B — Table-free unrestricted `5 / (r + 9)` white-run price inequality for every `r ≥ 3`,
every initial row, and every `K × N` rectangle, using only the 8-case empty-event balance and
the 64-case `Z(1^4) ≤ 3 Z(1001)` bound (strictly beating `3 / (r + 4)` for every `r ≥ 4`):
`30 K N + 6(r - 1) Z(101) + (9r + 6) Z(10001) + (15r - 40) Z(0^{2r+3})`
is at most `6(r + 9) B + (15r - 10) Z(0^{2r+1}) + O_r(K + N)`. -/
theorem unrestricted_white_run_price_five (r : Nat) (hr : 3 ≤ r) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    30 * (K * N : Int) + 6 * ((r : Int) - 1) * (bulkCount is101 x p S K N : Int) +
      (9 * (r : Int) + 6) * (bulkCount is10001 x p S K N : Int) +
      (15 * (r : Int) - 40) * (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) ≤
      6 * ((r : Int) + 9) * (pooled x p S K N : Int) +
      (15 * (r : Int) - 10) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      66 * (r : Int) * (K : Int) +
      (300 * (r : Int) * (r : Int) * (r : Int) + 700 * (r : Int) * (r : Int)) * (N : Int) := by
  -- 1. Convexity check for `cumBlack (alphaB r) (2r+2) v + (6r + 4) ≤ 0` on `[4, 2r+1]`.
  have hconv : ∀ u, 4 ≤ u → u + 2 ≤ 2 * r + 1 →
      (cumBlack (alphaB r) (2 * r + 2) (u + 1) + (6 * (r : Int) + 4)) -
      (cumBlack (alphaB r) (2 * r + 2) u + (6 * (r : Int) + 4)) ≤
      (cumBlack (alphaB r) (2 * r + 2) (u + 2) + (6 * (r : Int) + 4)) -
      (cumBlack (alphaB r) (2 * r + 2) (u + 1) + (6 * (r : Int) + 4)) := by
    intro u hu1 hu2
    simp only [cumBlack]
    rw [stepCoeff_alphaB r (u + 1) hr (by omega), stepCoeff_alphaB r (u + 2) hr (by omega)]
    simp only [show ¬ (u + 1 ≤ 3) by omega, show ¬ (u + 2 ≤ 3) by omega,
      show u + 1 ≤ 2 * r + 1 by omega, show u + 2 ≤ 2 * r + 1 by omega, ite_false, ite_true]
    have hdiv : (u + 1 - 4) / 2 ≤ (u + 2 - 4) / 2 := by omega
    omega
  have hcb3 : cumBlack (alphaB r) (2 * r + 2) 3 = 0 := by
    have h1 := cumBlack_alphaB_odd r 1 hr (by omega) (by omega)
    simpa using h1
  have hcb4 : cumBlack (alphaB r) (2 * r + 2) 4 + (6 * (r : Int) + 4) ≤ 0 := by
    rw [cumBlack, hcb3, stepCoeff_alphaB r 4 hr (by omega)]
    simp only [show ¬ (4 ≤ 3) by omega, show 4 ≤ 2 * r + 1 by omega, show (4 - 4) / 2 = 0 by decide,
      ite_false, ite_true]
    omega
  have hcbTop : cumBlack (alphaB r) (2 * r + 2) (2 * r + 1) + (6 * (r : Int) + 4) ≤ 0 := by
    rw [cumBlack_alphaB_odd r r hr (by omega) (Nat.le_refl r)]
    grind
  have hmid : ∀ v, 4 ≤ v → v ≤ 2 * r + 1 →
      cumBlack (alphaB r) (2 * r + 2) v + (6 * (r : Int) + 4) ≤ 0 :=
    discrete_convex_le_endpoints (fun v => cumBlack (alphaB r) (2 * r + 2) v + (6 * (r : Int) + 4))
      4 (2 * r + 1) (by omega) hconv hcb4 hcbTop
  have hcb_le3 : ∀ u ≤ 3, cumBlack (alphaB r) (2 * r + 2) u = 0 := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [cumBlack, ih (by omega), stepCoeff_alphaB r (u + 1) hr (by omega)]
      simp [hu]
  have hTop : stepCoeff (alphaB r) (2 * r + 2) (2 * r + 2) ≤ 0 := by
    rw [stepCoeff_alphaB r (2 * r + 2) hr (Nat.le_refl _)]
    simp [show ¬ (2 * r + 2 ≤ 3) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega]
  have hS : ∀ u ≤ 2 * r + 2, cumBlack (alphaB r) (2 * r + 2) u ≤ 0 := by
    intro u hu
    by_cases h3 : u ≤ 3
    · rw [hcb_le3 u h3]; omega
    · by_cases htop : u = 2 * r + 2
      · rw [htop, cumBlack, stepCoeff_alphaB r (2 * r + 2) hr (Nat.le_refl _)]
        simp only [show ¬ (2 * r + 2 ≤ 3) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
          ite_false, Int.add_zero]
        have := hmid (2 * r + 1) (by omega) (Nat.le_refl _); omega
      · have := hmid u (by omega) (by omega); omega
  have hSE : ∀ u ≤ 2 * r + 2,
      cumBlack (alphaB r) (2 * r + 2) u + stepCoeff (betaB r) (2 * r + 2) u ≤ 0 := by
    intro u hu
    rw [stepCoeff_betaB r u hr hu]
    by_cases h2 : u ≤ 2
    · simp only [h2, ite_true, hcb_le3 u (by omega)]; omega
    · by_cases h2r : u ≤ 2 * r
      · simp only [h2, h2r, ite_false, ite_true]
        have hstep : cumBlack (alphaB r) (2 * r + 2) (u + 1) =
            cumBlack (alphaB r) (2 * r + 2) u + stepCoeff (alphaB r) (2 * r + 2) (u + 1) := rfl
        have := hmid (u + 1) (by omega) (by omega)
        omega
      · simp only [h2, h2r, ite_false]
        by_cases h2r1 : u = 2 * r + 1
        · rw [h2r1]; exact hcbTop
        · have h2r2 : u = 2 * r + 2 := by omega
          rw [h2r2, cumBlack, stepCoeff_alphaB r (2 * r + 2) hr (Nat.le_refl _)]
          simp only [show ¬ (2 * r + 2 ≤ 3) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
            ite_false, Int.add_zero]
          exact hcbTop
  have hPhi : ∀ u ≤ 2 * r + 2,
      -cumBlack (alphaB r) (2 * r + 2) u ≤ 15 * (r : Int) * (2 * (r : Int) + 2) := by
    have hlow : ∀ u ≤ 2 * r + 2,
        -cumBlack (alphaB r) (2 * r + 2) u ≤ 15 * (r : Int) * (u : Int) := by
      intro u
      induction u with
      | zero => intro _; simp [cumBlack]
      | succ u ih =>
        intro hu
        rw [cumBlack, stepCoeff_alphaB r (u + 1) hr hu]
        have hprev := ih (by omega)
        have hmul : 15 * (r : Int) * ((u + 1 : Nat) : Int) =
            15 * (r : Int) * (u : Int) + 15 * (r : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        split
        · omega
        · split <;> omega
    intro u hu
    have h1 := hlow u hu
    have h2 := Int.mul_le_mul_of_nonneg_left (show (u : Int) ≤ 2 * (r : Int) + 2 by omega)
      (show (0 : Int) ≤ 15 * (r : Int) by omega)
    omega
  have hShift :
      sumInt (fun m => ((alphaB r m).natAbs : Int) * (m : Int) +
                       ((betaB r m).natAbs : Int) * (m : Int)) (2 * r + 2) ≤
        (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2) := by
    have hterm : ∀ k, 1 ≤ k → k ≤ 2 * r + 2 →
        ((alphaB r k).natAbs : Int) * (k : Int) + ((betaB r k).natAbs : Int) * (k : Int) ≤
          (30 * (r : Int) + 80) * (2 * (r : Int) + 2) := by
      intro k hk1 hk2
      have hcw : ∀ j, ((cWeightB r j).natAbs : Int) ≤ 15 * (r : Int) + 40 := by
        intro j; unfold cWeightB
        split
        · omega
        · split
          · omega
          · split <;> omega
      have ha : ((alphaB r k).natAbs : Int) ≤ 15 * (r : Int) + 40 := by
        unfold alphaB
        by_cases h4 : k = 4
        · subst h4
          simp only [ite_true, show (1 : Nat) ≤ 4 by decide, show (4 : Nat) - 1 = 3 by decide]
          unfold cWeightB; simp; omega
        · simp only [h4, ite_false, show 1 ≤ k by omega, ite_true, Int.zero_add]
          exact hcw (k - 1)
      have hb : ((betaB r k).natAbs : Int) ≤ 15 * (r : Int) + 40 := hcw k
      have h1 := Int.mul_le_mul ha (show (k : Int) ≤ 2 * (r : Int) + 2 by omega)
        (by omega) (by omega)
      have h2 := Int.mul_le_mul hb (show (k : Int) ≤ 2 * (r : Int) + 2 by omega)
        (by omega) (by omega)
      grind
    have hle := sumInt_le _ (fun _ => (30 * (r : Int) + 80) * (2 * (r : Int) + 2))
      (2 * r + 2) hterm
    rw [sumInt_const, show ((2 * r + 2 : Nat) : Int) = 2 * (r : Int) + 2 by omega] at hle
    exact hle
  have hblk := black_run_potential_bulk (alphaB r) (betaB r) (2 * r + 2)
    (15 * (r : Int) * (2 * (r : Int) + 2))
    ((30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2))
    hS hSE hTop hPhi hShift x p S K N
  -- 2. Relate `sumInt alphaB + sumInt betaB` to the three preimage chunks!
  have hchain := zeroRun_preimage_chain 5 (r - 2) (by omega) x p S K N
  rw [show 5 + 2 * (r - 2) = 2 * r + 1 by omega] at hchain
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  rw [show 3 + 2 = 5 by decide, show 3 + 1 = 4 by decide] at hp3
  have hpTop := zeroRun_preimage_bulk (2 * r + 1) (by omega) x p S K N
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega, show 2 * r + 1 + 2 = 2 * r + 3 by omega] at hpTop
  have hsum_eq :
      sumInt (fun m => alphaB r m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * r + 2) +
      sumInt (fun m => betaB r m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * r + 2) =
      -(6 * (r : Int) + 4) * (bulkCount (isOneRun 4) x p S K N : Int) +
      (-9 * (r : Int) + 24) * ((bulkCount (isOneRun 4) x p S K N : Int) +
        (bulkCount (isOneRun01 3) x p S K N : Int)) +
      30 * sumInt (fun j =>
        (bulkCount (isOneRun (5 + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (5 + 2 * j - 2)) x p S K N : Int)) (r - 2) +
      (-15 * (r : Int) + 40) * ((bulkCount (isOneRun (2 * r + 2)) x p S K N : Int) +
        (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int)) := by
    -- Show the partial sum up to `2 * k + 2` matches by induction on `k` (`1 ≤ k ≤ r - 1`)!
    have hpart : ∀ k : Nat, 1 ≤ k → k ≤ r - 1 →
        sumInt (fun m => alphaB r m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * k + 2) +
        sumInt (fun m => betaB r m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * k + 1) =
        -(6 * (r : Int) + 4) * (bulkCount (isOneRun 4) x p S K N : Int) +
        (-9 * (r : Int) + 24) * ((bulkCount (isOneRun 4) x p S K N : Int) +
          (bulkCount (isOneRun01 3) x p S K N : Int)) +
        30 * sumInt (fun j =>
          (bulkCount (isOneRun (5 + 2 * j - 1)) x p S K N : Int) +
          (bulkCount (isOneRun01 (5 + 2 * j - 2)) x p S K N : Int)) (k - 1) := by
      intro k
      induction k with
      | zero => intro h1 _; omega
      | succ k ih =>
        intro _ hkr
        cases k with
        | zero =>
          simp only [Nat.zero_add, Nat.sub_self]
          change sumInt (fun m => alphaB r m * (bulkCount (isOneRun m) x p S K N : Int)) 4 +
            sumInt (fun m => betaB r m * (bulkCount (isOneRun01 m) x p S K N : Int)) 3 = _
          simp only [sumInt]
          have ha1 : alphaB r 1 = 0 := by unfold alphaB cWeightB; simp
          have ha2 : alphaB r 2 = 0 := by unfold alphaB cWeightB; simp; omega
          have ha3 : alphaB r 3 = 0 := by
            unfold alphaB cWeightB; simp [show (2 : Nat) ≠ 2 * r + 1 by omega]
          have ha4 : alphaB r 4 = -(6 * (r : Int) + 4) + (-9 * (r : Int) + 24) := by
            unfold alphaB cWeightB; simp
          have hb1 : betaB r 1 = 0 := by unfold betaB cWeightB; simp; omega
          have hb2 : betaB r 2 = 0 := by
            unfold betaB cWeightB; simp [show (2 : Nat) ≠ 2 * r + 1 by omega]
          have hb3 : betaB r 3 = -9 * (r : Int) + 24 := by unfold betaB cWeightB; simp
          rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3]; grind
        | succ k' =>
          have ih' := ih (by omega) (by omega)
          have h1 : 2 * (k' + 2) + 2 = (2 * (k' + 1) + 2) + 2 := by omega
          have h2 : 2 * (k' + 2) + 1 = (2 * (k' + 1) + 1) + 2 := by omega
          have h3 : (k' + 2) - 1 = k' + 1 := by omega
          have h4 : (k' + 1) - 1 = k' := by omega
          have hsum2 : ∀ (f : Nat → Int) (n : Nat),
              sumInt f (n + 2) = sumInt f n + f (n + 1) + f (n + 2) := fun _ _ => rfl
          rw [h4] at ih'
          rw [h1, h2, h3]
          conv => lhs; arg 1; rw [hsum2]
          conv => lhs; arg 2; rw [hsum2]
          conv => rhs; rw [sumInt]
          have ha1 : alphaB r (2 * (k' + 1) + 2 + 1) = 0 := by
            unfold alphaB cWeightB
            simp only [show 2 * (k' + 1) + 2 + 1 ≠ 4 by omega,
              show 1 ≤ 2 * (k' + 1) + 2 + 1 by omega, ite_false, ite_true, Int.zero_add]
            split
            · omega
            · split
              · omega
              · split
                · omega
                · rfl
          have ha2 : alphaB r (2 * (k' + 1) + 2 + 2) = 30 := by
            unfold alphaB cWeightB
            simp only [show 2 * (k' + 1) + 2 + 2 ≠ 4 by omega,
              show 1 ≤ 2 * (k' + 1) + 2 + 2 by omega, ite_false, ite_true, Int.zero_add]
            split
            · omega
            · split
              · omega
              · split
                · rfl
                · omega
          have hb1 : betaB r (2 * (k' + 1) + 1 + 1) = 0 := by
            unfold betaB cWeightB
            split
            · omega
            · split
              · omega
              · split
                · omega
                · rfl
          have hb2 : betaB r (2 * (k' + 1) + 1 + 2) = 30 := by
            unfold betaB cWeightB
            split
            · omega
            · split
              · omega
              · split
                · rfl
                · omega
          have hi1 : 5 + 2 * (k' + 1) - 1 = 2 * (k' + 1) + 2 + 2 := by omega
          have hi2 : 5 + 2 * (k' + 1) - 2 = 2 * (k' + 1) + 1 + 2 := by omega
          rw [ha1, ha2, hb1, hb2, hi1, hi2]; grind
    have hp_end := hpart (r - 1) (by omega) (Nat.le_refl _)
    have he1 : 2 * r + 2 = (2 * (r - 1) + 2) + 2 := by omega
    have he2 : 2 * r + 2 = (2 * (r - 1) + 1) + 3 := by omega
    have he3 : (r - 1) - 1 = r - 2 := by omega
    rw [he3] at hp_end
    have hsum2 : ∀ (f : Nat → Int) (n : Nat),
        sumInt f (n + 2) = sumInt f n + f (n + 1) + f (n + 2) := fun _ _ => rfl
    have hsum3 : ∀ (f : Nat → Int) (n : Nat),
        sumInt f (n + 3) = sumInt f n + f (n + 1) + f (n + 2) + f (n + 3) := fun _ _ => rfl
    have hb_tail :
        sumInt (fun m => betaB r m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * r + 2) =
        sumInt (fun m => betaB r m * (bulkCount (isOneRun01 m) x p S K N : Int))
          (2 * (r - 1) + 1) +
        (-15 * (r : Int) + 40) * (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int) := by
      rw [he2, hsum3]
      have hb1 : betaB r (2 * (r - 1) + 1 + 1) = 0 := by
        unfold betaB cWeightB
        split
        · omega
        · split
          · omega
          · split
            · omega
            · rfl
      have hb2 : betaB r (2 * (r - 1) + 1 + 2) = -15 * (r : Int) + 40 := by
        unfold betaB cWeightB
        split
        · omega
        · split
          · rfl
          · omega
      have hb3 : betaB r (2 * (r - 1) + 1 + 3) = 0 := by
        unfold betaB cWeightB
        split
        · omega
        · split
          · omega
          · split
            · omega
            · rfl
      rw [hb1, hb2, hb3, show 2 * (r - 1) + 1 + 2 = 2 * r + 1 by omega]; omega
    have ha_tail :
        sumInt (fun m => alphaB r m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * r + 2) =
        sumInt (fun m => alphaB r m * (bulkCount (isOneRun m) x p S K N : Int))
          (2 * (r - 1) + 2) +
        (-15 * (r : Int) + 40) * (bulkCount (isOneRun (2 * r + 2)) x p S K N : Int) := by
      rw [he1, hsum2]
      have ha1 : alphaB r (2 * (r - 1) + 2 + 1) = 0 := by
        unfold alphaB cWeightB
        simp only [show 2 * (r - 1) + 2 + 1 ≠ 4 by omega,
          show 1 ≤ 2 * (r - 1) + 2 + 1 by omega, ite_false, ite_true, Int.zero_add]
        split
        · omega
        · split
          · omega
          · split
            · omega
            · rfl
      have ha2 : alphaB r (2 * (r - 1) + 2 + 2) = -15 * (r : Int) + 40 := by
        unfold alphaB cWeightB
        simp only [show 2 * (r - 1) + 2 + 2 ≠ 4 by omega,
          show 1 ≤ 2 * (r - 1) + 2 + 2 by omega, ite_false, ite_true, Int.zero_add]
        split
        · omega
        · split
          · rfl
          · omega
      rw [ha1, ha2, show 2 * (r - 1) + 2 + 2 = 2 * r + 2 by omega]; omega
    rw [ha_tail, hb_tail]; grind
  -- 3. Combine with `bulk_empty_event_balance`, `oneRun4_le_three_1001`, and `white_five_exact`!
  have hL2 := bulk_empty_event_balance x p S K N
  have hB1 := oneRun4_le_three_1001 x p S K N
  have hW5 := white_five_exact x p S K N
  have hWB := bulk_zeroRun1_eq_white x p S K N
  -- Scale each inequality by its nonnegative multiplier.
  have mL2 := Int.mul_le_mul_of_nonneg_left hL2.1 (show (0 : Int) ≤ 3 * ((r : Int) + 4) by omega)
  have mB1 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isOneRun 4) x p S K N : Int) ≤
      3 * (bulkCount is1001 x p S K N : Int) + (K : Int) + 2 * (N : Int) by omega)
    (show (0 : Int) ≤ 6 * (r : Int) + 4 by omega)
  have mP3 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 9 * (r : Int) - 24 by omega)
  have mCh := Int.mul_le_mul_of_nonneg_left hchain.1 (show (0 : Int) ≤ 30 by omega)
  have mPT := Int.mul_le_mul_of_nonneg_left hpTop.1 (show (0 : Int) ≤ 15 * (r : Int) - 40 by omega)
  have mW5 := Int.mul_le_mul_of_nonneg_left hW5.2 (show (0 : Int) ≤ 9 * (r : Int) + 6 by omega)
  have hKerr :
      3 * ((r : Int) + 4) * (2 * (K : Int)) + (6 * (r : Int) + 4) * (K : Int) +
      (9 * (r : Int) - 24) * (K : Int) + 30 * (((r : Int) - 2) * (K : Int)) +
      (15 * (r : Int) - 40) * (K : Int) ≤ 66 * (r : Int) * (K : Int) := by
    have hK0 : (0 : Int) ≤ K := by omega
    grind
  have hNerr :
      (15 * (r : Int) * (2 * (r : Int) + 2) +
        (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2)) * (N : Int) +
      3 * ((r : Int) + 4) * (5 * (N : Int)) + (6 * (r : Int) + 4) * (2 * (N : Int)) +
      (9 * (r : Int) - 24) * (N : Int) + 30 * (((r : Int) - 2) * (N : Int)) +
      (15 * (r : Int) - 40) * (N : Int) + (9 * (r : Int) + 6) * (4 * (N : Int)) ≤
        (300 * (r : Int) * (r : Int) * (r : Int) + 700 * (r : Int) * (r : Int)) * (N : Int) := by
    have hcoef :
        15 * (r : Int) * (2 * (r : Int) + 2) +
        (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2) +
        15 * ((r : Int) + 4) + 2 * (6 * (r : Int) + 4) + (9 * (r : Int) - 24) +
        30 * ((r : Int) - 2) + (15 * (r : Int) - 40) + 4 * (9 * (r : Int) + 6) ≤
        300 * (r : Int) * (r : Int) * (r : Int) + 700 * (r : Int) * (r : Int) := by
      have hr2 : 3 * (r : Int) ≤ (r : Int) * (r : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show (3 : Int) ≤ r by omega)
          (show (0 : Int) ≤ r by omega)
        grind
      have hr3 : 3 * ((r : Int) * (r : Int)) ≤ (r : Int) * (r : Int) * (r : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show (3 : Int) ≤ r by omega)
          (Int.mul_nonneg (show (0 : Int) ≤ r by omega) (show (0 : Int) ≤ r by omega))
        grind
      have hexp :
          15 * (r : Int) * (2 * (r : Int) + 2) +
          (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2) +
          15 * ((r : Int) + 4) + 2 * (6 * (r : Int) + 4) + (9 * (r : Int) - 24) +
          30 * ((r : Int) - 2) + (15 * (r : Int) - 40) + 4 * (9 * (r : Int) + 6) =
          120 * ((r : Int) * (r : Int) * (r : Int)) + 590 * ((r : Int) * (r : Int)) +
          907 * (r : Int) + 288 := by grind
      have htar : 300 * (r : Int) * (r : Int) * (r : Int) + 700 * (r : Int) * (r : Int) =
          300 * ((r : Int) * (r : Int) * (r : Int)) + 700 * ((r : Int) * (r : Int)) := by grind
      omega
    have hNmul := Int.mul_le_mul_of_nonneg_right hcoef (show (0 : Int) ≤ N by omega)
    have heq :
        (15 * (r : Int) * (2 * (r : Int) + 2) +
          (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2)) * (N : Int) +
        3 * ((r : Int) + 4) * (5 * (N : Int)) + (6 * (r : Int) + 4) * (2 * (N : Int)) +
        (9 * (r : Int) - 24) * (N : Int) + 30 * (((r : Int) - 2) * (N : Int)) +
        (15 * (r : Int) - 40) * (N : Int) + (9 * (r : Int) + 6) * (4 * (N : Int)) =
        (15 * (r : Int) * (2 * (r : Int) + 2) +
          (30 * (r : Int) + 80) * (2 * (r : Int) + 2) * (2 * (r : Int) + 2) +
          15 * ((r : Int) + 4) + 2 * (6 * (r : Int) + 4) + (9 * (r : Int) - 24) +
          30 * ((r : Int) - 2) + (15 * (r : Int) - 40) + 4 * (9 * (r : Int) + 6)) * (N : Int) := by
      grind
    rw [heq]; exact hNmul
  rw [show ((r - 2 : Nat) : Int) = (r : Int) - 2 by omega] at mCh
  have hW : (bulkCount (isZeroRun 1) x p S K N : Int) =
      (K * N : Int) - (pooled x p S K N : Int) := by omega
  rw [hW] at mW5
  have hcombine := familyB_combine_id (r : Int) (K * N : Int) (pooled x p S K N : Int)
    (bulkCount (isZeroRun 3) x p S K N : Int) (bulkCount (isZeroRun 5) x p S K N : Int)
    (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int)
    (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int)
    (bulkCount is101 x p S K N : Int) (bulkCount is1001 x p S K N : Int)
    (bulkCount is10001 x p S K N : Int) (bulkCount (isOneRun 4) x p S K N : Int)
    (bulkCount (isOneRun01 3) x p S K N : Int) (bulkCount (isOneRun (2 * r + 2)) x p S K N : Int)
    (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int)
    (sumInt (fun j =>
      (bulkCount (isOneRun (5 + 2 * j - 1)) x p S K N : Int) +
      (bulkCount (isOneRun01 (5 + 2 * j - 2)) x p S K N : Int)) (r - 2))
    (K : Int) (N : Int)
  rw [← hsum_eq] at hcombine
  omega

/-- Simplified Family B bound dropping the nonnegative `101`, `10001`, and `0^{2r+3}` bonuses:
`30 K N ≤ 6(r + 9) B + (15r - 10) Z(0^{2r+1}) + O_r(K + N)`. -/
theorem unrestricted_white_run_price_five_simple (r : Nat) (hr : 3 ≤ r) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    30 * (K * N : Int) ≤
      6 * ((r : Int) + 9) * (pooled x p S K N : Int) +
      (15 * (r : Int) - 10) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      66 * (r : Int) * (K : Int) +
      (300 * (r : Int) * (r : Int) * (r : Int) + 700 * (r : Int) * (r : Int)) * (N : Int) := by
  have h := unrestricted_white_run_price_five r hr x p S K N
  have h101 : 0 ≤ 6 * ((r : Int) - 1) * (bulkCount is101 x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have h10001 : 0 ≤ (9 * (r : Int) + 6) * (bulkCount is10001 x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have h2r3 : 0 ≤ (15 * (r : Int) - 40) * (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  omega

/-! ### Section 6: Family C — Newborn splits and unrestricted `8 / (r + 17)`, `8 / (r + 16)` -/

private theorem bulkCountT_spacetime_shift (P : (Int → Bool) → Nat → Int → Bool) (x : Int → Bool)
    (p d : Int) (S dt K N : Nat) :
    (bulkCountT P x p S K N : Int) - (dt : Int) * (K : Int) - (d.natAbs : Int) * (N : Int) ≤
      (bulkCountT P x (p + d) (S + dt) K N : Int) ∧
    (bulkCountT P x (p + d) (S + dt) K N : Int) ≤
      (bulkCountT P x p S K N : Int) + (dt : Int) * (K : Int) + (d.natAbs : Int) * (N : Int) := by
  have ht := bulkCountT_time_shift P x p S dt K N
  have hs := bulkCountT_shift P x p d (S + dt) K N
  omega

private def isNewA101T (x : Int → Bool) (t : Nat) (i : Int) : Bool :=
  is101 (evol x (t + 3)) i && evol x (t + 2) (i + 1) && isZeroRun1 5 (evol x t) (i - 3)

private def isNew1001T (x : Int → Bool) (t : Nat) (i : Int) : Bool :=
  is1001 (evol x (t + 3)) i && evol x (t + 2) (i + 1)

private def isNewA1001T (x : Int → Bool) (t : Nat) (i : Int) : Bool :=
  isNew1001T x t i && isZeroRun1 5 (evol x t) (i - 3)

private def isNewB1001T (x : Int → Bool) (t : Nat) (i : Int) : Bool :=
  isNew1001T x t i && !isZeroRun1 5 (evol x t) (i - 3)

private def isNew10001T (x : Int → Bool) (t : Nat) (i : Int) : Bool :=
  is10001 (evol x (t + 1)) i && evol x t (i + 1)

private theorem inh_new_101_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (is1ZeroRun1 3) x p S K N : Int) + (bulkCountT isNewA101T x p S K N : Int) ≤
      (bulkCount (is1ZeroRun1 1) x p S K N : Int) + 5 * (K : Int) + (N : Int) := by
  have hpt : ∀ t i,
      (is1ZeroRun1 3 (evol x (t + 2)) (i - 1)).toNat + (isNewA101T x t i).toNat ≤
        (is1ZeroRun1 1 (evol x (t + 3)) i).toNat := by
    intro t i
    rw [is1ZeroRun1_3_eq, is1ZeroRun1_1_eq]
    unfold isNewA101T is10001 is101
    have hs0 : evol x (t + 3) i =
        rule (evol x (t + 2) (i - 1)) (evol x (t + 2) i) (evol x (t + 2) (i + 1)) := by
      simpa only [show t + 3 = t + 2 + 1 by omega] using evol_succ x (t + 2) i
    have hs1 : evol x (t + 3) (i + 1) =
        rule (evol x (t + 2) i) (evol x (t + 2) (i + 1)) (evol x (t + 2) (i + 2)) := by
      have h := evol_succ x (t + 2) (i + 1)
      simpa only [show t + 3 = t + 2 + 1 by omega, show i + 1 - 1 = i by omega,
        show i + 1 + 1 = i + 2 by omega] using h
    have hs2 : evol x (t + 3) (i + 2) =
        rule (evol x (t + 2) (i + 1)) (evol x (t + 2) (i + 2)) (evol x (t + 2) (i + 3)) := by
      have h := evol_succ x (t + 2) (i + 2)
      simpa only [show t + 3 = t + 2 + 1 by omega, show i + 2 - 1 = i + 1 by omega,
        show i + 2 + 1 = i + 3 by omega] using h
    rw [hs0, hs1, hs2, show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
        show i - 1 + 3 = i + 2 by omega, show i - 1 + 4 = i + 3 by omega]
    cases evol x (t + 2) (i - 1) <;> cases evol x (t + 2) i <;> cases evol x (t + 2) (i + 1) <;>
    cases evol x (t + 2) (i + 2) <;> cases evol x (t + 2) (i + 3) <;>
    cases isZeroRun1 5 (evol x t) (i - 3) <;> decide
  have hsum : ∀ n : Nat,
      bulkCount (is1ZeroRun1 3) x (p - 1) (S + 2) K n + bulkCountT isNewA101T x p S K n ≤
        bulkCount (is1ZeroRun1 1) x p (S + 3) K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => is1ZeroRun1 3 (evol x (S + 2 + n)) (p - 1 + (j : Int))) k +
          score (fun j => isNewA101T x (S + n) (p + (j : Int))) k ≤
            score (fun j => is1ZeroRun1 1 (evol x (S + 3 + n)) (p + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 2 = S + 2 + n by omega, show S + n + 3 = S + 3 + n by omega,
              show p + (k : Int) - 1 = p - 1 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hs3 := bulkCount_shift (is1ZeroRun1 3) x p (-1) (S + 2) K N
  rw [show p + (-1 : Int) = p - 1 by omega, show ((-1 : Int).natAbs : Int) = 1 by decide,
    Int.one_mul] at hs3
  have ht3 := bulkCount_time_shift (is1ZeroRun1 3) x p S 2 K N
  have ht1 := bulkCount_time_shift (is1ZeroRun1 1) x p S 3 K N
  omega

private theorem inh_new_1001_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (is1ZeroRun1 4) x p S K N : Int) + (bulkCountT isNewA1001T x p S K N : Int) +
      (bulkCountT isNewB1001T x p S K N : Int) ≤
      (bulkCount (is1ZeroRun1 2) x p S K N : Int) + 5 * (K : Int) + (N : Int) := by
  have hsplit : ∀ n : Nat,
      bulkCountT isNewA1001T x p S K n + bulkCountT isNewB1001T x p S K n =
        bulkCountT isNew1001T x p S K n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [bulkCountT]
      have hr : ∀ k : Nat,
          score (fun j => isNewA1001T x (S + n) (p + (j : Int))) k +
          score (fun j => isNewB1001T x (S + n) (p + (j : Int))) k =
            score (fun j => isNew1001T x (S + n) (p + (j : Int))) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [score]
          have hpt1 : (isNewA1001T x (S + n) (p + (k : Int))).toNat +
              (isNewB1001T x (S + n) (p + (k : Int))).toNat =
              (isNew1001T x (S + n) (p + (k : Int))).toNat := by
            unfold isNewA1001T isNewB1001T
            cases isNew1001T x (S + n) (p + (k : Int)) <;>
              cases isZeroRun1 5 (evol x (S + n)) (p + (k : Int) - 3) <;> decide
          omega
      have hrK := hr K
      omega
  have hpt : ∀ t i,
      (is1ZeroRun1 4 (evol x (t + 2)) (i - 1)).toNat + (isNew1001T x t i).toNat ≤
        (is1ZeroRun1 2 (evol x (t + 3)) i).toNat := by
    intro t i
    rw [is1ZeroRun1_2_eq]
    unfold isNew1001T is1ZeroRun1 is1001
    have hs0 : evol x (t + 3) i =
        rule (evol x (t + 2) (i - 1)) (evol x (t + 2) i) (evol x (t + 2) (i + 1)) := by
      simpa only [show t + 3 = t + 2 + 1 by omega] using evol_succ x (t + 2) i
    have hs1 : evol x (t + 3) (i + 1) =
        rule (evol x (t + 2) i) (evol x (t + 2) (i + 1)) (evol x (t + 2) (i + 2)) := by
      have h := evol_succ x (t + 2) (i + 1)
      simpa only [show t + 3 = t + 2 + 1 by omega, show i + 1 - 1 = i by omega,
        show i + 1 + 1 = i + 2 by omega] using h
    have hs2 : evol x (t + 3) (i + 2) =
        rule (evol x (t + 2) (i + 1)) (evol x (t + 2) (i + 2)) (evol x (t + 2) (i + 3)) := by
      have h := evol_succ x (t + 2) (i + 2)
      simpa only [show t + 3 = t + 2 + 1 by omega, show i + 2 - 1 = i + 1 by omega,
        show i + 2 + 1 = i + 3 by omega] using h
    have hs3 : evol x (t + 3) (i + 3) =
        rule (evol x (t + 2) (i + 2)) (evol x (t + 2) (i + 3)) (evol x (t + 2) (i + 4)) := by
      have h := evol_succ x (t + 2) (i + 3)
      simpa only [show t + 3 = t + 2 + 1 by omega, show i + 3 - 1 = i + 2 by omega,
        show i + 3 + 1 = i + 4 by omega] using h
    simp only [isZeroRun, Bool.and_true]
    rw [hs0, hs1, hs2, hs3,
        show i - 1 + 1 + ((3 : Nat) : Int) = i + 3 by omega,
        show i - 1 + 1 + ((2 : Nat) : Int) = i + 2 by omega,
        show i - 1 + 1 + ((1 : Nat) : Int) = i + 1 by omega,
        show i - 1 + 1 + ((0 : Nat) : Int) = i by omega,
        show i - 1 + ((4 : Nat) : Int) + 1 = i + 4 by omega]
    cases evol x (t + 2) (i - 1) <;> cases evol x (t + 2) i <;> cases evol x (t + 2) (i + 1) <;>
    cases evol x (t + 2) (i + 2) <;> cases evol x (t + 2) (i + 3) <;>
    cases evol x (t + 2) (i + 4) <;> decide
  have hsum : ∀ n : Nat,
      bulkCount (is1ZeroRun1 4) x (p - 1) (S + 2) K n + bulkCountT isNew1001T x p S K n ≤
        bulkCount (is1ZeroRun1 2) x p (S + 3) K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => is1ZeroRun1 4 (evol x (S + 2 + n)) (p - 1 + (j : Int))) k +
          score (fun j => isNew1001T x (S + n) (p + (j : Int))) k ≤
            score (fun j => is1ZeroRun1 2 (evol x (S + 3 + n)) (p + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 2 = S + 2 + n by omega, show S + n + 3 = S + 3 + n by omega,
              show p + (k : Int) - 1 = p - 1 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hspN := hsplit N
  have hs4 := bulkCount_shift (is1ZeroRun1 4) x p (-1) (S + 2) K N
  rw [show p + (-1 : Int) = p - 1 by omega, show ((-1 : Int).natAbs : Int) = 1 by decide,
    Int.one_mul] at hs4
  have ht4 := bulkCount_time_shift (is1ZeroRun1 4) x p S 2 K N
  have ht2 := bulkCount_time_shift (is1ZeroRun1 2) x p S 3 K N
  omega

private theorem inh_new_10001_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (is1ZeroRun1 5) x p S K N : Int) + (bulkCountT isNew10001T x p S K N : Int) ≤
      (bulkCount (is1ZeroRun1 3) x p S K N : Int) + (K : Int) + (N : Int) := by
  have hpt : ∀ t i,
      (is1ZeroRun1 5 (evol x t) (i - 1)).toNat + (isNew10001T x t i).toNat ≤
        (is1ZeroRun1 3 (evol x (t + 1)) i).toNat := by
    intro t i
    rw [is1ZeroRun1_3_eq]
    unfold isNew10001T is1ZeroRun1 is10001
    have hs0 : evol x (t + 1) i = rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) :=
      evol_succ x t i
    have hs1 : evol x (t + 1) (i + 1) = rule (evol x t i) (evol x t (i + 1)) (evol x t (i + 2)) := by
      have h := evol_succ x t (i + 1)
      simpa only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using h
    have hs2 : evol x (t + 1) (i + 2) =
        rule (evol x t (i + 1)) (evol x t (i + 2)) (evol x t (i + 3)) := by
      have h := evol_succ x t (i + 2)
      simpa only [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega] using h
    have hs3 : evol x (t + 1) (i + 3) =
        rule (evol x t (i + 2)) (evol x t (i + 3)) (evol x t (i + 4)) := by
      have h := evol_succ x t (i + 3)
      simpa only [show i + 3 - 1 = i + 2 by omega, show i + 3 + 1 = i + 4 by omega] using h
    have hs4 : evol x (t + 1) (i + 4) =
        rule (evol x t (i + 3)) (evol x t (i + 4)) (evol x t (i + 5)) := by
      have h := evol_succ x t (i + 4)
      simpa only [show i + 4 - 1 = i + 3 by omega, show i + 4 + 1 = i + 5 by omega] using h
    simp only [isZeroRun, Bool.and_true]
    rw [hs0, hs1, hs2, hs3, hs4,
        show i - 1 + 1 + ((4 : Nat) : Int) = i + 4 by omega,
        show i - 1 + 1 + ((3 : Nat) : Int) = i + 3 by omega,
        show i - 1 + 1 + ((2 : Nat) : Int) = i + 2 by omega,
        show i - 1 + 1 + ((1 : Nat) : Int) = i + 1 by omega,
        show i - 1 + 1 + ((0 : Nat) : Int) = i by omega,
        show i - 1 + ((5 : Nat) : Int) + 1 = i + 5 by omega]
    cases evol x t (i - 1) <;> cases evol x t i <;> cases evol x t (i + 1) <;>
    cases evol x t (i + 2) <;> cases evol x t (i + 3) <;> cases evol x t (i + 4) <;>
    cases evol x t (i + 5) <;> decide
  have hsum : ∀ n : Nat,
      bulkCount (is1ZeroRun1 5) x (p - 1) S K n + bulkCountT isNew10001T x p S K n ≤
        bulkCount (is1ZeroRun1 3) x p (S + 1) K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => is1ZeroRun1 5 (evol x (S + n)) (p - 1 + (j : Int))) k +
          score (fun j => isNew10001T x (S + n) (p + (j : Int))) k ≤
            score (fun j => is1ZeroRun1 3 (evol x (S + 1 + n)) (p + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 1 = S + 1 + n by omega,
              show p + (k : Int) - 1 = p - 1 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hs5 := bulkCount_shift (is1ZeroRun1 5) x p (-1) S K N
  rw [show p + (-1 : Int) = p - 1 by omega, show ((-1 : Int).natAbs : Int) = 1 by decide,
    Int.one_mul] at hs5
  have ht3 := bulkCount_time_shift (is1ZeroRun1 3) x p S 1 K N
  omega

/-- Forward light-cone evaluator: `fwdEval d f k` computes cell `k` after `d` ticks from initial
values `f`. -/
private def fwdEval : Nat → (Nat → Bool) → Nat → Bool
  | 0, f, k => f k
  | d + 1, f, k => rule (fwdEval d f k) (fwdEval d f (k + 1)) (fwdEval d f (k + 2))

private theorem evol_eq_fwdEval_at (x : Int → Bool) (t : Nat) (i : Int) (d w : Nat)
    (f : Nat → Bool) (h0 : ∀ k : Nat, k < w + 2 * d → evol x t (i + (k : Int)) = f k)
    (j : Nat) (hj : j < w) :
    evol x (t + d) (i + (d : Int) + (j : Int)) = fwdEval d f j := by
  induction d generalizing w j with
  | zero =>
    simpa only [Nat.add_zero, Int.ofNat_zero, Int.add_zero, fwdEval] using h0 j (by omega)
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, evol_succ, fwdEval]
    have h1 := ih (w + 2) (fun k hk => h0 k (by omega)) j (by omega)
    have h2 := ih (w + 2) (fun k hk => h0 k (by omega)) (j + 1) (by omega)
    have h3 := ih (w + 2) (fun k hk => h0 k (by omega)) (j + 2) (by omega)
    rw [show i + ((d + 1 : Nat) : Int) + (j : Int) - 1 = i + (d : Int) + (j : Int) by omega,
        show i + ((d + 1 : Nat) : Int) + (j : Int) + 1 =
          i + (d : Int) + ((j + 2 : Nat) : Int) by omega,
        show i + ((d + 1 : Nat) : Int) + (j : Int) =
          i + (d : Int) + ((j + 1 : Nat) : Int) by omega]
    rw [h1, h2, h3]

private def bitsOfTail (nZeros : Nat) (tail : Nat) (k : Nat) : Bool :=
  if k < nZeros then false
  else if k = nZeros then true
  else tail.testBit (k - (nZeros + 1))

private def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f 0 then 1 else 0) + 2 * packBits (fun j => f (j + 1)) n

private theorem packBits_lt (f : Nat → Bool) (n : Nat) : packBits f n < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [packBits]
  | succ n ih =>
    have hsub := ih (fun j => f (j + 1))
    simp only [packBits, Nat.pow_succ]
    cases f 0 <;> simp <;> omega

private theorem testBit_packBits (f : Nat → Bool) (n k : Nat) (hk : k < n) :
    (packBits f n).testBit k = f k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    simp only [packBits]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    | succ k' =>
      rw [Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * packBits (fun j => f (j + 1)) n) / 2 =
          packBits (fun j => f (j + 1)) n := by
        cases f 0 <;> simp <;> omega
      rw [hdiv]
      exact ih (fun j => f (j + 1)) k' (by omega)

private theorem toNat_ge_one_of_or2 (a b : Bool) (h : (a || b) = true) :
    1 ≤ a.toNat + b.toNat := by
  cases a <;> cases b <;> simp_all

private theorem toNat_ge_one_of_or3 (a b c : Bool) (h : (a || b || c) = true) :
    1 ≤ a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem toNat_ge_one_of_or4 (a b c d : Bool) (h : (a || b || c || d) = true) :
    1 ≤ a.toNat + b.toNat + c.toNat + d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem and5_rev (b0 b1 b2 b3 b4 : Bool) :
    (b4 && (b3 && (b2 && (b1 && b0)))) = (b0 && b1 && b2 && b3 && b4) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem check_A1_fin : ∀ tail : Fin 16,
    let f := bitsOfTail 5 tail.val
    let r2 := fwdEval 2 f
    let r3 := fwdEval 3 f
    (r3 0 && !r3 1 && r3 2 && r2 2) || (r3 0 && !r3 1 && !r3 2 && r3 3 && r2 2) = true := by
  decide +kernel

/-- 16-case check `(A1)`: every `0^5 1` spawns either a newborn `101` or a newborn `1001` three
ticks later: `Z(0^5 1) ≤ Z_A(101) + Z_A(1001) + 6 N`. -/
private theorem newborn_A1_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun1 5) x p S K N : Int) ≤
      (bulkCountT isNewA101T x p S K N : Int) + (bulkCountT isNewA1001T x p S K N : Int) +
      6 * (N : Int) := by
  have hpt : ∀ t i, (isZeroRun1 5 (evol x t) i).toNat ≤
      (isNewA101T x t (i + 3)).toNat + (isNewA1001T x t (i + 3)).toNat := by
    intro t i
    cases hz : isZeroRun1 5 (evol x t) i with
    | false => simp
    | true =>
      have h5 : isZeroRun 5 (evol x t) i = true ∧ evol x t (i + 5) = true := by
        simpa only [isZeroRun1, Bool.and_eq_true, show ((5 : Nat) : Int) = 5 by decide] using hz
      let tail := packBits (fun j => evol x t (i + 6 + (j : Int))) 4
      have hlt : tail < 16 := packBits_lt _ 4
      have hmatch : ∀ k : Nat, k < 10 → evol x t (i + (k : Int)) = bitsOfTail 5 tail k := by
        intro k hk
        unfold bitsOfTail
        by_cases hk5 : k < 5
        · simp only [hk5, ite_true]
          exact (isZeroRun_iff 5 _ _).mp h5.1 k hk5
        · by_cases hkeq : k = 5
          · subst hkeq; simp only [show ¬ (5 < 5) by decide, ite_false, ite_true]; exact h5.2
          · simp only [hk5, hkeq, ite_false]
            have htb := testBit_packBits (fun j => evol x t (i + 6 + (j : Int))) 4 (k - 6) (by omega)
            rw [htb, show i + 6 + ((k - 6 : Nat) : Int) = i + (k : Int) by omega]
      have hr2 : evol x (t + 2) (i + 4) = fwdEval 2 (bitsOfTail 5 tail) 2 := by
        have h := evol_eq_fwdEval_at x t i 2 6 (bitsOfTail 5 tail) (fun k hk => hmatch k (by omega))
          2 (by decide)
        simpa only [show i + ((2 : Nat) : Int) + ((2 : Nat) : Int) = i + 4 by omega] using h
      have hr3 : ∀ j : Nat, j < 4 →
          evol x (t + 3) (i + 3 + (j : Int)) = fwdEval 3 (bitsOfTail 5 tail) j := by
        intro j hj
        exact evol_eq_fwdEval_at x t i 3 4 (bitsOfTail 5 tail) (fun k hk => hmatch k (by omega)) j hj
      have hchk := check_A1_fin ⟨tail, hlt⟩
      dsimp only at hchk
      have h0 : evol x (t + 3) (i + 3) = fwdEval 3 (bitsOfTail 5 tail) 0 := by
        simpa only [Int.ofNat_zero, Int.add_zero] using hr3 0 (by decide)
      have h1' : evol x (t + 3) (i + 4) = fwdEval 3 (bitsOfTail 5 tail) 1 := by
        simpa only [show i + 3 + ((1 : Nat) : Int) = i + 4 by omega] using hr3 1 (by decide)
      have h2' : evol x (t + 3) (i + 3 + 2) = fwdEval 3 (bitsOfTail 5 tail) 2 := by
        simpa only [show ((2 : Nat) : Int) = 2 by decide] using hr3 2 (by decide)
      have h3' : evol x (t + 3) (i + 3 + 3) = fwdEval 3 (bitsOfTail 5 tail) 3 := by
        simpa only [show ((3 : Nat) : Int) = 3 by decide] using hr3 3 (by decide)
      unfold isNewA101T isNewA1001T isNew1001T is101 is1001
      rw [show i + 3 - 3 = i by omega, show i + 3 + 1 = i + 4 by omega, hz, h0,
          h1', h2', h3', hr2]
      simp only [Bool.and_true]
      exact toNat_ge_one_of_or2 _ _ hchk
  have hsum : ∀ n : Nat,
      bulkCount (isZeroRun1 5) x p S K n ≤
        bulkCountT isNewA101T x (p + 3) S K n + bulkCountT isNewA1001T x (p + 3) S K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => isZeroRun1 5 (evol x (S + n)) (p + (j : Int))) k ≤
            score (fun j => isNewA101T x (S + n) (p + 3 + (j : Int))) k +
            score (fun j => isNewA1001T x (S + n) (p + 3 + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show p + (k : Int) + 3 = p + 3 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hs1 := bulkCountT_shift isNewA101T x p 3 S K N
  have hs2 := bulkCountT_shift isNewA1001T x p 3 S K N
  rw [show ((3 : Int).natAbs : Int) = 3 by decide] at hs1 hs2
  omega

private theorem check_A2_fin : ∀ tail : Fin 64,
    let f := bitsOfTail 7 tail.val
    let r1 := fwdEval 1 f
    let r2 := fwdEval 2 f
    let r3 := fwdEval 3 f
    let r4 := fwdEval 4 f
    let c1 := r3 2 && !r3 3 && !r3 4 && r3 5 && r2 4
    let c2 := r4 0 && !r4 1 && !r4 2 && r4 3 && r3 2 &&
      (!r1 0 && !r1 1 && !r1 2 && !r1 3 && !r1 4 && r1 5)
    c1 || c2 = true := by
  decide +kernel

/-- 64-case check `(A2)`: every `0^7 1` forces a newborn A-type `1001` at `(t, i + 5)` or
`(t + 1, i + 4)`, giving `Z(0^7 1) ≤ 2 Z_A(1001) + K + 9 N`. -/
private theorem newborn_A2_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun1 7) x p S K N : Int) ≤
      2 * (bulkCountT isNewA1001T x p S K N : Int) + (K : Int) + 9 * (N : Int) := by
  have hpt : ∀ t i, (isZeroRun1 7 (evol x t) i).toNat ≤
      (isNewA1001T x t (i + 5)).toNat + (isNewA1001T x (t + 1) (i + 4)).toNat := by
    intro t i
    cases hz : isZeroRun1 7 (evol x t) i with
    | false => simp
    | true =>
      have h7 : isZeroRun 7 (evol x t) i = true ∧ evol x t (i + 7) = true := by
        simpa only [isZeroRun1, Bool.and_eq_true, show ((7 : Nat) : Int) = 7 by decide] using hz
      have hz5 : isZeroRun1 5 (evol x t) (i + 2) = true := by
        simp only [isZeroRun1, Bool.and_eq_true, isZeroRun_iff]
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [show i + 2 + (j : Int) = i + ((j + 2 : Nat) : Int) by omega]
          exact (isZeroRun_iff 7 _ _).mp h7.1 (j + 2) (by omega)
        · rw [show i + 2 + ((5 : Nat) : Int) = i + 7 by omega]; exact h7.2
      let tail := packBits (fun j => evol x t (i + 8 + (j : Int))) 6
      have hlt : tail < 64 := packBits_lt _ 6
      have hmatch : ∀ k : Nat, k < 14 → evol x t (i + (k : Int)) = bitsOfTail 7 tail k := by
        intro k hk
        unfold bitsOfTail
        by_cases hk7 : k < 7
        · simp only [hk7, ite_true]
          exact (isZeroRun_iff 7 _ _).mp h7.1 k hk7
        · by_cases hkeq : k = 7
          · subst hkeq; simp only [show ¬ (7 < 7) by decide, ite_false, ite_true]; exact h7.2
          · simp only [hk7, hkeq, ite_false]
            have htb := testBit_packBits (fun j => evol x t (i + 8 + (j : Int))) 6 (k - 8) (by omega)
            rw [htb, show i + 8 + ((k - 8 : Nat) : Int) = i + (k : Int) by omega]
      let f := bitsOfTail 7 tail
      have hr1 : ∀ j : Nat, j < 6 → evol x (t + 1) (i + 1 + (j : Int)) = fwdEval 1 f j := fun j hj =>
        evol_eq_fwdEval_at x t i 1 12 f (fun k hk => hmatch k (by omega)) j (by omega)
      have hr2 : evol x (t + 2) (i + 6) = fwdEval 2 f 4 := by
        have h := evol_eq_fwdEval_at x t i 2 10 f (fun k hk => hmatch k (by omega)) 4 (by decide)
        simpa only [show i + ((2 : Nat) : Int) + ((4 : Nat) : Int) = i + 6 by omega] using h
      have hr3 : ∀ j : Nat, j < 6 → evol x (t + 3) (i + 3 + (j : Int)) = fwdEval 3 f j := fun j hj =>
        evol_eq_fwdEval_at x t i 3 8 f (fun k hk => hmatch k (by omega)) j (by omega)
      have hr4 : ∀ j : Nat, j < 4 → evol x (t + 4) (i + 4 + (j : Int)) = fwdEval 4 f j := fun j hj =>
        evol_eq_fwdEval_at x t i 4 6 f (fun k hk => hmatch k (by omega)) j (by omega)
      have hz1 : isZeroRun1 5 (evol x (t + 1)) (i + 1) =
          (!fwdEval 1 f 0 && !fwdEval 1 f 1 && !fwdEval 1 f 2 && !fwdEval 1 f 3 &&
            !fwdEval 1 f 4 && fwdEval 1 f 5) := by
        simp only [isZeroRun1, isZeroRun, Bool.and_true]
        rw [hr1 0 (by decide), hr1 1 (by decide), hr1 2 (by decide), hr1 3 (by decide),
            hr1 4 (by decide), hr1 5 (by decide)]
        cases fwdEval 1 f 0 <;> cases fwdEval 1 f 1 <;> cases fwdEval 1 f 2 <;>
        cases fwdEval 1 f 3 <;> cases fwdEval 1 f 4 <;> cases fwdEval 1 f 5 <;> decide
      have hchk := check_A2_fin ⟨tail, hlt⟩
      dsimp only at hchk
      change (fwdEval 3 f 2 && !fwdEval 3 f 3 && !fwdEval 3 f 4 && fwdEval 3 f 5 &&
          fwdEval 2 f 4) ||
        (fwdEval 4 f 0 && !fwdEval 4 f 1 && !fwdEval 4 f 2 && fwdEval 4 f 3 && fwdEval 3 f 2 &&
          (!fwdEval 1 f 0 && !fwdEval 1 f 1 && !fwdEval 1 f 2 && !fwdEval 1 f 3 &&
            !fwdEval 1 f 4 && fwdEval 1 f 5)) = true at hchk
      unfold isNewA1001T isNew1001T is1001
      rw [show t + 1 + 3 = t + 4 by omega, show t + 1 + 2 = t + 3 by omega,
          show i + 5 - 3 = i + 2 by omega, show i + 4 - 3 = i + 1 by omega,
          show i + 5 + 1 = i + 6 by omega, show i + 5 + 2 = i + 7 by omega,
          show i + 5 + 3 = i + 8 by omega, show i + 4 + 1 = i + 5 by omega,
          show i + 4 + 2 = i + 6 by omega, show i + 4 + 3 = i + 7 by omega,
          hz5, hz1, hr2]
      have h32 : evol x (t + 3) (i + 5) = fwdEval 3 f 2 := by
        simpa only [show i + 3 + ((2 : Nat) : Int) = i + 5 by omega] using hr3 2 (by decide)
      have h33 : evol x (t + 3) (i + 6) = fwdEval 3 f 3 := by
        simpa only [show i + 3 + ((3 : Nat) : Int) = i + 6 by omega] using hr3 3 (by decide)
      have h34 : evol x (t + 3) (i + 7) = fwdEval 3 f 4 := by
        simpa only [show i + 3 + ((4 : Nat) : Int) = i + 7 by omega] using hr3 4 (by decide)
      have h35 : evol x (t + 3) (i + 8) = fwdEval 3 f 5 := by
        simpa only [show i + 3 + ((5 : Nat) : Int) = i + 8 by omega] using hr3 5 (by decide)
      have h40 : evol x (t + 4) (i + 4) = fwdEval 4 f 0 := by
        simpa only [Int.ofNat_zero, Int.add_zero] using hr4 0 (by decide)
      have h41 : evol x (t + 4) (i + 5) = fwdEval 4 f 1 := by
        simpa only [show i + 4 + ((1 : Nat) : Int) = i + 5 by omega] using hr4 1 (by decide)
      have h42 : evol x (t + 4) (i + 6) = fwdEval 4 f 2 := by
        simpa only [show i + 4 + ((2 : Nat) : Int) = i + 6 by omega] using hr4 2 (by decide)
      have h43 : evol x (t + 4) (i + 7) = fwdEval 4 f 3 := by
        simpa only [show i + 4 + ((3 : Nat) : Int) = i + 7 by omega] using hr4 3 (by decide)
      rw [h32, h33, h34, h35, h40, h41, h42, h43]
      simp only [Bool.and_true]
      exact toNat_ge_one_of_or2 _ _ hchk
  have hsum : ∀ n : Nat,
      bulkCount (isZeroRun1 7) x p S K n ≤
        bulkCountT isNewA1001T x (p + 5) S K n + bulkCountT isNewA1001T x (p + 4) (S + 1) K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => isZeroRun1 7 (evol x (S + n)) (p + (j : Int))) k ≤
            score (fun j => isNewA1001T x (S + n) (p + 5 + (j : Int))) k +
            score (fun j => isNewA1001T x (S + 1 + n) (p + 4 + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 1 = S + 1 + n by omega,
              show p + (k : Int) + 5 = p + 5 + (k : Int) by omega,
              show p + (k : Int) + 4 = p + 4 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hs1 := bulkCountT_shift isNewA1001T x p 5 S K N
  have hs2 := bulkCountT_spacetime_shift isNewA1001T x p 4 S 1 K N
  rw [show ((5 : Int).natAbs : Int) = 5 by decide] at hs1
  rw [show ((4 : Int).natAbs : Int) = 4 by decide, show ((1 : Nat) : Int) = 1 by decide,
    Int.one_mul] at hs2
  omega

/-- Linear-time right-to-left Rule 30 preimage reconstruction of a row of length `out.length + 2`
from its child `out` and two east boundary bits `(e0, e1)`. -/
private def revRowList : List Bool → Bool → Bool → List Bool
  | [], e0, e1 => [e0, e1]
  | o :: os, e0, e1 =>
    match revRowList os e0 e1 with
    | b0 :: b1 :: rest => xor o (b0 || b1) :: b0 :: b1 :: rest
    | rs => rs

private theorem revRowList_cons_eq (o : Bool) (os : List Bool) (e0 e1 : Bool) :
    ∃ b0 b1 rest, revRowList os e0 e1 = b0 :: b1 :: rest ∧
      revRowList (o :: os) e0 e1 = xor o (b0 || b1) :: b0 :: b1 :: rest := by
  induction os generalizing o with
  | nil => exact ⟨e0, e1, [], rfl, rfl⟩
  | cons o' os' ih =>
    rcases ih o' with ⟨b0, b1, rest, _, hrec⟩
    refine ⟨xor o' (b0 || b1), b0, b1 :: rest, hrec, ?_⟩
    rw [revRowList, hrec]

private theorem rule_invert_left (a b c d : Bool) (h : rule a b c = d) :
    a = xor d (b || c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]

private theorem evol_revList_eq (x : Int → Bool) (t : Nat) (p : Int) (out : List Bool)
    (e0 e1 : Bool)
    (hout : ∀ j : Nat, j < out.length → evol x (t + 1) (p + (j : Int)) = out.getD j false)
    (he0 : evol x t (p - 1 + (out.length : Int)) = e0)
    (he1 : evol x t (p - 1 + ((out.length + 1 : Nat) : Int)) = e1) :
    ∀ k : Nat, k < out.length + 2 →
      evol x t (p - 1 + (k : Int)) = (revRowList out e0 e1).getD k false := by
  induction out generalizing p with
  | nil =>
    intro k hk
    cases k with
    | zero =>
      simpa only [List.length_nil, Int.ofNat_zero, Int.add_zero, revRowList,
        List.getD_cons_zero] using he0
    | succ k' =>
      have hk1 : k' = 0 := by simp at hk; omega
      subst hk1
      simpa only [List.length_nil, Nat.zero_add, revRowList,
        List.getD_cons_succ, List.getD_cons_zero] using he1
  | cons o os ih =>
    have hnext : ∀ k : Nat, k < os.length + 2 →
        evol x t (p + (k : Int)) = (revRowList os e0 e1).getD k false := by
      have hsub := ih (p + 1)
        (fun j hj => by
          have h := hout (j + 1) (by simp; omega)
          simpa only [show p + ((j + 1 : Nat) : Int) = p + 1 + (j : Int) by omega,
            List.getD_cons_succ] using h)
        (by
          rw [show p + 1 - 1 + (os.length : Int) = p - 1 + ((o :: os).length : Int) by simp; omega]
          exact he0)
        (by
          rw [show p + 1 - 1 + ((os.length + 1 : Nat) : Int) =
            p - 1 + (((o :: os).length + 1 : Nat) : Int) by simp; omega]
          exact he1)
      intro k hk
      simpa only [show p + 1 - 1 = p by omega] using hsub k hk
    rcases revRowList_cons_eq o os e0 e1 with ⟨b0, b1, rest, htail, hcons⟩
    intro k hk
    rw [hcons]
    cases k with
    | zero =>
      simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero]
      have h0 : rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = o := by
        have h := hout 0 (by simp)
        simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero] at h
        rw [← h]; exact (evol_succ x t p).symm
      have hn0 : evol x t p = b0 := by
        have h := hnext 0 (by omega)
        simpa only [Int.ofNat_zero, Int.add_zero, htail, List.getD_cons_zero] using h
      have hn1 : evol x t (p + 1) = b1 := by
        have h := hnext 1 (by omega)
        simpa only [Int.ofNat_one, htail, List.getD_cons_succ, List.getD_cons_zero] using h
      rw [hn0, hn1] at h0
      exact rule_invert_left _ _ _ _ h0
    | succ k' =>
      rw [List.getD_cons_succ, ← htail,
        show p - 1 + ((k' + 1 : Nat) : Int) = p + (k' : Int) by omega]
      exact hnext k' (by simp at hk; omega)

private def isB1001ListAt (r3 r2 r0 : List Bool) (j : Nat) : Bool :=
  r3.getD j false && !r3.getD (j + 1) false && !r3.getD (j + 2) false &&
    r3.getD (j + 3) false && r2.getD (j + 2) false &&
    !(!r0.getD j false && !r0.getD (j + 1) false && !r0.getD (j + 2) false &&
      !r0.getD (j + 3) false && !r0.getD (j + 4) false && r0.getD (j + 5) false)

private theorem check_I5_fin : ∀ mask : Fin 256,
    let b := fun k => mask.val.testBit k
    let r3 := revRowList (List.replicate 12 true) (b 0) (b 1)
    let r2 := revRowList r3 (b 2) (b 3)
    let r1 := revRowList r2 (b 4) (b 5)
    let r0 := revRowList r1 (b 6) (b 7)
    isB1001ListAt r3 r2 r0 0 || isB1001ListAt r3 r2 r0 1 || isB1001ListAt r3 r2 r0 2 = true := by
  decide +kernel

private theorem revRowList_length (out : List Bool) (e0 e1 : Bool) :
    (revRowList out e0 e1).length = out.length + 2 := by
  induction out with
  | nil => rfl
  | cons o os ih =>
    rcases revRowList_cons_eq o os e0 e1 with ⟨b0, b1, rest, htail, hcons⟩
    rw [hcons, List.length_cons, ← htail, ih]; simp

/-- 256-case inverse-preimage check `(I5)`: every `1^{12}` at tick `t + 4` requires a newborn
non-A1 `1001` at offset `-1`, `0`, or `+1`: `Z(1^{12}) ≤ 3 Z_B(1001) + 4 K + 2 N`. -/
private theorem newborn_I5_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isOneRun 12) x p S K N : Int) ≤
      3 * (bulkCountT isNewB1001T x p S K N : Int) + 4 * (K : Int) + 2 * (N : Int) := by
  have hpt : ∀ t i, (isOneRun 12 (evol x (t + 4)) i).toNat ≤
      (isNewB1001T x t (i - 1)).toNat + (isNewB1001T x t i).toNat +
      (isNewB1001T x t (i + 1)).toNat := by
    intro t i
    cases ho : isOneRun 12 (evol x (t + 4)) i with
    | false => simp
    | true =>
      have h12 : ∀ j : Nat, j < 12 → evol x (t + 4) (i + (j : Int)) = true :=
        (isOneRun_iff 12 _ _).mp ho
      let b0 := evol x (t + 3) (i + 11)
      let b1 := evol x (t + 3) (i + 12)
      let b2 := evol x (t + 2) (i + 12)
      let b3 := evol x (t + 2) (i + 13)
      let b4 := evol x (t + 1) (i + 13)
      let b5 := evol x (t + 1) (i + 14)
      let b6 := evol x t (i + 14)
      let b7 := evol x t (i + 15)
      let bf : Nat → Bool := fun k =>
        if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 3 then b3
        else if k = 4 then b4 else if k = 5 then b5 else if k = 6 then b6 else b7
      let mask := packBits bf 8
      have hlt : mask < 256 := packBits_lt bf 8
      have htb : ∀ k : Nat, k < 8 → mask.testBit k = bf k := fun k hk => testBit_packBits bf 8 k hk
      let r3 := revRowList (List.replicate 12 true) (mask.testBit 0) (mask.testBit 1)
      let r2 := revRowList r3 (mask.testBit 2) (mask.testBit 3)
      let r1 := revRowList r2 (mask.testBit 4) (mask.testBit 5)
      let r0 := revRowList r1 (mask.testBit 6) (mask.testBit 7)
      have len3 : r3.length = 14 := by simp [r3, revRowList_length]
      have len2 : r2.length = 16 := by simp [r2, revRowList_length, len3]
      have len1 : r1.length = 18 := by simp [r1, revRowList_length, len2]
      have hrep_getD : ∀ (n j : Nat), j < n → (List.replicate n true).getD j false = true := by
        intro n
        induction n with
        | zero => intro j hj; omega
        | succ n ih =>
          intro j hj
          cases j with
          | zero => rfl
          | succ j' => simpa only [List.replicate_succ, List.getD_cons_succ] using ih j' (by omega)
      have hrep : ∀ j : Nat, j < (List.replicate 12 true).length →
          evol x (t + 3 + 1) (i + (j : Int)) = (List.replicate 12 true).getD j false := by
        intro j hj
        rw [List.length_replicate] at hj
        rw [show t + 3 + 1 = t + 4 by omega, h12 j hj, hrep_getD 12 j hj]
      have eq3 : ∀ k : Nat, k < 14 → evol x (t + 3) (i - 1 + (k : Int)) = r3.getD k false := by
        have h := evol_revList_eq x (t + 3) i (List.replicate 12 true)
          (mask.testBit 0) (mask.testBit 1) hrep
          (by rw [htb 0 (by decide)]; simp [bf, b0]; congr 1; omega)
          (by rw [htb 1 (by decide)]; simp [bf, b1]; congr 1; omega)
        intro k hk; exact h k (by simp; omega)
      have eq2 : ∀ k : Nat, k < 16 → evol x (t + 2) (i - 2 + (k : Int)) = r2.getD k false := by
        have h := evol_revList_eq x (t + 2) (i - 1) r3 (mask.testBit 2) (mask.testBit 3)
          (fun j hj => by rw [show t + 2 + 1 = t + 3 by omega]; exact eq3 j (by omega))
          (by rw [htb 2 (by decide), len3]; simp [bf, b2]; congr 1; omega)
          (by rw [htb 3 (by decide), len3]; simp [bf, b3]; congr 1; omega)
        intro k hk; simpa only [show i - 1 - 1 = i - 2 by omega] using h k (by omega)
      have eq1 : ∀ k : Nat, k < 18 → evol x (t + 1) (i - 3 + (k : Int)) = r1.getD k false := by
        have h := evol_revList_eq x (t + 1) (i - 2) r2 (mask.testBit 4) (mask.testBit 5)
          (fun j hj => by rw [show t + 1 + 1 = t + 2 by omega]; exact eq2 j (by omega))
          (by rw [htb 4 (by decide), len2]; simp [bf, b4]; congr 1; omega)
          (by rw [htb 5 (by decide), len2]; simp [bf, b5]; congr 1; omega)
        intro k hk; simpa only [show i - 2 - 1 = i - 3 by omega] using h k (by omega)
      have eq0 : ∀ k : Nat, k < 20 → evol x t (i - 4 + (k : Int)) = r0.getD k false := by
        have h := evol_revList_eq x t (i - 3) r1 (mask.testBit 6) (mask.testBit 7)
          (fun j hj => eq1 j (by omega))
          (by rw [htb 6 (by decide), len1]; simp [bf, b6]; congr 1; omega)
          (by rw [htb 7 (by decide), len1]; simp [bf, b7]; congr 1; omega)
        intro k hk; simpa only [show i - 3 - 1 = i - 4 by omega] using h k (by omega)
      have hlink : ∀ j : Nat, j < 3 →
          isNewB1001T x t (i - 1 + (j : Int)) = isB1001ListAt r3 r2 r0 j := by
        intro j hj
        unfold isNewB1001T isNew1001T is1001 isZeroRun1 isB1001ListAt
        simp only [isZeroRun, Bool.and_true]
        have a0 : evol x (t + 3) (i - 1 + (j : Int)) = r3.getD j false := eq3 j (by omega)
        have a1 : evol x (t + 3) (i - 1 + (j : Int) + 1) = r3.getD (j + 1) false := by
          simpa only [show i - 1 + ((j + 1 : Nat) : Int) = i - 1 + (j : Int) + 1 by omega] using
            eq3 (j + 1) (by omega)
        have a2 : evol x (t + 3) (i - 1 + (j : Int) + 2) = r3.getD (j + 2) false := by
          simpa only [show i - 1 + ((j + 2 : Nat) : Int) = i - 1 + (j : Int) + 2 by omega] using
            eq3 (j + 2) (by omega)
        have a3 : evol x (t + 3) (i - 1 + (j : Int) + 3) = r3.getD (j + 3) false := by
          simpa only [show i - 1 + ((j + 3 : Nat) : Int) = i - 1 + (j : Int) + 3 by omega] using
            eq3 (j + 3) (by omega)
        have b2j : evol x (t + 2) (i - 1 + (j : Int) + 1) = r2.getD (j + 2) false := by
          simpa only [show i - 2 + ((j + 2 : Nat) : Int) = i - 1 + (j : Int) + 1 by omega] using
            eq2 (j + 2) (by omega)
        have c0 : evol x t (i - 1 + (j : Int) - 3 + ((0 : Nat) : Int)) = r0.getD j false := by
          simpa only [show i - 4 + (j : Int) = i - 1 + (j : Int) - 3 + ((0 : Nat) : Int) by omega]
            using eq0 j (by omega)
        have c1 : evol x t (i - 1 + (j : Int) - 3 + ((1 : Nat) : Int)) = r0.getD (j + 1) false := by
          simpa only [show i - 4 + ((j + 1 : Nat) : Int) =
            i - 1 + (j : Int) - 3 + ((1 : Nat) : Int) by omega] using eq0 (j + 1) (by omega)
        have c2 : evol x t (i - 1 + (j : Int) - 3 + ((2 : Nat) : Int)) = r0.getD (j + 2) false := by
          simpa only [show i - 4 + ((j + 2 : Nat) : Int) =
            i - 1 + (j : Int) - 3 + ((2 : Nat) : Int) by omega] using eq0 (j + 2) (by omega)
        have c3 : evol x t (i - 1 + (j : Int) - 3 + ((3 : Nat) : Int)) = r0.getD (j + 3) false := by
          simpa only [show i - 4 + ((j + 3 : Nat) : Int) =
            i - 1 + (j : Int) - 3 + ((3 : Nat) : Int) by omega] using eq0 (j + 3) (by omega)
        have c4 : evol x t (i - 1 + (j : Int) - 3 + ((4 : Nat) : Int)) = r0.getD (j + 4) false := by
          simpa only [show i - 4 + ((j + 4 : Nat) : Int) =
            i - 1 + (j : Int) - 3 + ((4 : Nat) : Int) by omega] using eq0 (j + 4) (by omega)
        have c5 : evol x t (i - 1 + (j : Int) - 3 + ((5 : Nat) : Int)) = r0.getD (j + 5) false := by
          simpa only [show i - 4 + ((j + 5 : Nat) : Int) =
            i - 1 + (j : Int) - 3 + ((5 : Nat) : Int) by omega] using eq0 (j + 5) (by omega)
        rw [a0, a1, a2, a3, b2j, c0, c1, c2, c3, c4, c5, and5_rev]
      have hl0 : isNewB1001T x t (i - 1) = isB1001ListAt r3 r2 r0 0 := by
        simpa only [Int.ofNat_zero, Int.add_zero] using hlink 0 (by decide)
      have hl1 : isNewB1001T x t i = isB1001ListAt r3 r2 r0 1 := by
        simpa only [show i - 1 + ((1 : Nat) : Int) = i by omega] using hlink 1 (by decide)
      have hl2 : isNewB1001T x t (i + 1) = isB1001ListAt r3 r2 r0 2 := by
        simpa only [show i - 1 + ((2 : Nat) : Int) = i + 1 by omega] using hlink 2 (by decide)
      have hchk := check_I5_fin ⟨mask, hlt⟩
      dsimp only at hchk
      rw [hl0, hl1, hl2]
      exact toNat_ge_one_of_or3 _ _ _ hchk
  have hsum : ∀ n : Nat,
      bulkCount (isOneRun 12) x p (S + 4) K n ≤
        bulkCountT isNewB1001T x (p - 1) S K n + bulkCountT isNewB1001T x p S K n +
        bulkCountT isNewB1001T x (p + 1) S K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => isOneRun 12 (evol x (S + 4 + n)) (p + (j : Int))) k ≤
            score (fun j => isNewB1001T x (S + n) (p - 1 + (j : Int))) k +
            score (fun j => isNewB1001T x (S + n) (p + (j : Int))) k +
            score (fun j => isNewB1001T x (S + n) (p + 1 + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 4 = S + 4 + n by omega,
              show p + (k : Int) - 1 = p - 1 + (k : Int) by omega,
              show p + (k : Int) + 1 = p + 1 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have ht := bulkCount_time_shift (isOneRun 12) x p S 4 K N
  have hsL := bulkCountT_shift isNewB1001T x p (-1) S K N
  have hsR := bulkCountT_shift isNewB1001T x p 1 S K N
  rw [show p + (-1 : Int) = p - 1 by omega, show ((-1 : Int).natAbs : Int) = 1 by decide,
    Int.one_mul] at hsL
  rw [show ((1 : Int).natAbs : Int) = 1 by decide, Int.one_mul] at hsR
  omega

private def stepWord (w : Nat) : Nat :=
  w ^^^ ((w >>> 1) ||| (w >>> 2))

private def stepWordN : Nat → Nat → Nat
  | 0, w => w
  | n + 1, w => stepWordN n (stepWord w)

private theorem testBit_stepWord (w k : Nat) :
    (stepWord w).testBit k = rule (w.testBit k) (w.testBit (k + 1)) (w.testBit (k + 2)) := by
  unfold stepWord rule
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  rw [show 1 + k = k + 1 by omega, show 2 + k = k + 2 by omega]

private theorem testBit_stepWordN_eq (f : Nat → Bool) (W d k : Nat) (w : Nat)
    (hinit : ∀ j < W, w.testBit j = f j) (hfit : k + 2 * d < W) :
    (stepWordN d w).testBit k = fwdEval d f k := by
  induction d generalizing W w f k with
  | zero => simpa only [stepWordN, fwdEval] using hinit k (by omega)
  | succ d ih =>
    have hstep : ∀ j < W - 2, (stepWord w).testBit j = fwdEval 1 f j := by
      intro j hj
      rw [testBit_stepWord, fwdEval, fwdEval, fwdEval, fwdEval,
          hinit j (by omega), hinit (j + 1) (by omega), hinit (j + 2) (by omega)]
    have hfwd : ∀ d0 (f0 : Nat → Bool) j, fwdEval d0 (fwdEval 1 f0) j = fwdEval (d0 + 1) f0 j := by
      intro d0
      induction d0 with
      | zero => intro f0 j; rfl
      | succ d0 ih0 =>
        intro f0 j
        rw [fwdEval, ih0, ih0, ih0]; rfl
    simp only [stepWordN]
    rw [ih (fwdEval 1 f) (W - 2) k (stepWord w) hstep (by omega), hfwd]

private def isNew10001Word (wd wp : Nat) (idx pidx : Nat) : Bool :=
  wd.testBit idx && !wd.testBit (idx + 1) && !wd.testBit (idx + 2) &&
    !wd.testBit (idx + 3) && wd.testBit (idx + 4) && wp.testBit pidx

private theorem check_C1_fin : ∀ tail : Fin 256,
    let w0 : Nat := (1 <<< 16) ||| (tail.val <<< 17)
    let w6 := stepWordN 6 w0
    let w7 := stepWord w6
    let w8 := stepWord w7
    let w9 := stepWord w8
    let w10 := stepWord w9
    isNew10001Word w7 w6 6 8 || isNew10001Word w8 w7 4 6 ||
      isNew10001Word w9 w8 2 4 || isNew10001Word w10 w9 0 2 = true := by
  decide +kernel

/-- 256-case forward-cone check `(C1)` combined with `inh_new_10001_bulk`: every `0^{16} 1` spawns
a newborn `10001` at step `d ∈ {7, 8, 9, 10}`, giving
`Z(0^{16} 1) + 4 Z(10^5 1) ≤ 4 Z(10^3 1) + 34 K + 50 N`. -/
private theorem newborn_C1_bulk (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun1 16) x p S K N : Int) +
      4 * (bulkCount (is1ZeroRun1 5) x p S K N : Int) ≤
      4 * (bulkCount (is1ZeroRun1 3) x p S K N : Int) + 34 * (K : Int) + 50 * (N : Int) := by
  have hpt : ∀ t i, (isZeroRun1 16 (evol x t) i).toNat ≤
      (isNew10001T x (t + 6) (i + 13)).toNat + (isNew10001T x (t + 7) (i + 12)).toNat +
      (isNew10001T x (t + 8) (i + 11)).toNat + (isNew10001T x (t + 9) (i + 10)).toNat := by
    intro t i
    cases hz : isZeroRun1 16 (evol x t) i with
    | false => simp
    | true =>
      have h16 : isZeroRun 16 (evol x t) i = true ∧ evol x t (i + 16) = true := by
        simpa only [isZeroRun1, Bool.and_eq_true, show ((16 : Nat) : Int) = 16 by decide] using hz
      let tail := packBits (fun j => evol x t (i + 17 + (j : Int))) 8
      have hlt : tail < 256 := packBits_lt _ 8
      let f := bitsOfTail 16 tail
      let w0 : Nat := (1 <<< 16) ||| (tail <<< 17)
      have hmatch : ∀ k : Nat, k < 25 → evol x t (i + (k : Int)) = f k := by
        intro k hk
        unfold f bitsOfTail
        by_cases hk16 : k < 16
        · simp only [hk16, ite_true]
          exact (isZeroRun_iff 16 _ _).mp h16.1 k hk16
        · by_cases hkeq : k = 16
          · subst hkeq; simp only [show ¬ (16 < 16) by decide, ite_false, ite_true]; exact h16.2
          · simp only [hk16, hkeq, ite_false]
            have htb := testBit_packBits (fun j => evol x t (i + 17 + (j : Int))) 8 (k - 17)
              (by omega)
            rw [htb, show i + 17 + ((k - 17 : Nat) : Int) = i + (k : Int) by omega]
      have hw0 : ∀ k < 25, w0.testBit k = f k := by
        intro k hk
        unfold w0 f bitsOfTail
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hk16 : k < 16
        · simp only [hk16, ite_true, show ¬ (16 ≤ k) by omega, show ¬ (17 ≤ k) by omega,
            decide_false, Bool.false_and, Bool.or_self]
        · by_cases hkeq : k = 16
          · subst hkeq; simp [Nat.testBit_zero]
          · have h17 : 17 ≤ k := by omega
            have h16le : 16 ≤ k := by omega
            have hne0 : k - 16 ≠ 0 := by omega
            have h1tb : (1 : Nat).testBit (k - 16) = false := by
              have : (1 : Nat) < 2 ^ (k - 16) := by
                have : 1 ≤ k - 16 := by omega
                have h2 : 2 ^ 1 ≤ 2 ^ (k - 16) := Nat.pow_le_pow_right (by decide) this
                omega
              exact Nat.testBit_lt_two_pow this
            simp only [hk16, hkeq, ite_false, h16le, h17, decide_true, Bool.true_and, h1tb,
              Bool.false_or]
      have hstep : ∀ (d k : Nat), k + 2 * d < 25 →
          evol x (t + d) (i + (d : Int) + (k : Int)) = (stepWordN d w0).testBit k := by
        intro d k hk
        rw [evol_eq_fwdEval_at x t i d (25 - 2 * d) f
              (fun j hj => hmatch j (by omega)) k (by omega),
            testBit_stepWordN_eq f 25 d k w0 hw0 hk]
      have hstep_succ : ∀ d w, stepWordN (d + 1) w = stepWord (stepWordN d w) := by
        intro d
        induction d with
        | zero => intro w; rfl
        | succ d ih => intro w; rw [stepWordN, ih, ← stepWordN]
      have hlink : ∀ d, 7 ≤ d → d ≤ 10 →
          isNew10001T x (t + (d - 1)) (i + (20 - (d : Int))) =
            isNew10001Word (stepWordN d w0) (stepWordN (d - 1) w0) (20 - 2 * d) (22 - 2 * d) := by
        intro d hd1 hd2
        unfold isNew10001T is10001 isNew10001Word
        have e0 : evol x (t + (d - 1) + 1) (i + (20 - (d : Int))) =
            (stepWordN d w0).testBit (20 - 2 * d) := by
          have h := hstep d (20 - 2 * d) (by omega)
          simpa only [show t + (d - 1) + 1 = t + d by omega,
            show i + (d : Int) + ((20 - 2 * d : Nat) : Int) = i + (20 - (d : Int)) by omega] using h
        have e1 : evol x (t + (d - 1) + 1) (i + (20 - (d : Int)) + 1) =
            (stepWordN d w0).testBit (20 - 2 * d + 1) := by
          have h := hstep d (20 - 2 * d + 1) (by omega)
          simpa only [show t + (d - 1) + 1 = t + d by omega,
            show i + (d : Int) + ((20 - 2 * d + 1 : Nat) : Int) =
              i + (20 - (d : Int)) + 1 by omega] using h
        have e2 : evol x (t + (d - 1) + 1) (i + (20 - (d : Int)) + 2) =
            (stepWordN d w0).testBit (20 - 2 * d + 2) := by
          have h := hstep d (20 - 2 * d + 2) (by omega)
          simpa only [show t + (d - 1) + 1 = t + d by omega,
            show i + (d : Int) + ((20 - 2 * d + 2 : Nat) : Int) =
              i + (20 - (d : Int)) + 2 by omega] using h
        have e3 : evol x (t + (d - 1) + 1) (i + (20 - (d : Int)) + 3) =
            (stepWordN d w0).testBit (20 - 2 * d + 3) := by
          have h := hstep d (20 - 2 * d + 3) (by omega)
          simpa only [show t + (d - 1) + 1 = t + d by omega,
            show i + (d : Int) + ((20 - 2 * d + 3 : Nat) : Int) =
              i + (20 - (d : Int)) + 3 by omega] using h
        have e4 : evol x (t + (d - 1) + 1) (i + (20 - (d : Int)) + 4) =
            (stepWordN d w0).testBit (20 - 2 * d + 4) := by
          have h := hstep d (20 - 2 * d + 4) (by omega)
          simpa only [show t + (d - 1) + 1 = t + d by omega,
            show i + (d : Int) + ((20 - 2 * d + 4 : Nat) : Int) =
              i + (20 - (d : Int)) + 4 by omega] using h
        have ep : evol x (t + (d - 1)) (i + (20 - (d : Int)) + 1) =
            (stepWordN (d - 1) w0).testBit (22 - 2 * d) := by
          have h := hstep (d - 1) (22 - 2 * d) (by omega)
          simpa only [show i + ((d - 1 : Nat) : Int) + ((22 - 2 * d : Nat) : Int) =
            i + (20 - (d : Int)) + 1 by omega] using h
        rw [e0, e1, e2, e3, e4, ep]
      have hl7 := hlink 7 (by decide) (by decide)
      have hl8 := hlink 8 (by decide) (by decide)
      have hl9 := hlink 9 (by decide) (by decide)
      have hl10 := hlink 10 (by decide) (by decide)
      change isNew10001T x (t + 6) (i + 13) =
        isNew10001Word (stepWordN 7 w0) (stepWordN 6 w0) 6 8 at hl7
      change isNew10001T x (t + 7) (i + 12) =
        isNew10001Word (stepWordN 8 w0) (stepWordN 7 w0) 4 6 at hl8
      change isNew10001T x (t + 8) (i + 11) =
        isNew10001Word (stepWordN 9 w0) (stepWordN 8 w0) 2 4 at hl9
      change isNew10001T x (t + 9) (i + 10) =
        isNew10001Word (stepWordN 10 w0) (stepWordN 9 w0) 0 2 at hl10
      have hchk := check_C1_fin ⟨tail, hlt⟩
      dsimp only at hchk
      rw [← hstep_succ 6 w0, ← hstep_succ 7 w0, ← hstep_succ 8 w0, ← hstep_succ 9 w0] at hchk
      rw [hl7, hl8, hl9, hl10]
      exact toNat_ge_one_of_or4 _ _ _ _ hchk
  have hsum : ∀ n : Nat,
      bulkCount (isZeroRun1 16) x p S K n ≤
        bulkCountT isNew10001T x (p + 13) (S + 6) K n +
        bulkCountT isNew10001T x (p + 12) (S + 7) K n +
        bulkCountT isNew10001T x (p + 11) (S + 8) K n +
        bulkCountT isNew10001T x (p + 10) (S + 9) K n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      simp only [bulkCount, bulkCountT, rowCount]
      have hrow : ∀ k : Nat,
          score (fun j => isZeroRun1 16 (evol x (S + n)) (p + (j : Int))) k ≤
            score (fun j => isNew10001T x (S + 6 + n) (p + 13 + (j : Int))) k +
            score (fun j => isNew10001T x (S + 7 + n) (p + 12 + (j : Int))) k +
            score (fun j => isNew10001T x (S + 8 + n) (p + 11 + (j : Int))) k +
            score (fun j => isNew10001T x (S + 9 + n) (p + 10 + (j : Int))) k := by
        intro k
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [score]
          have hc := hpt (S + n) (p + (k : Int))
          rw [show S + n + 6 = S + 6 + n by omega, show S + n + 7 = S + 7 + n by omega,
              show S + n + 8 = S + 8 + n by omega, show S + n + 9 = S + 9 + n by omega,
              show p + (k : Int) + 13 = p + 13 + (k : Int) by omega,
              show p + (k : Int) + 12 = p + 12 + (k : Int) by omega,
              show p + (k : Int) + 11 = p + 11 + (k : Int) by omega,
              show p + (k : Int) + 10 = p + 10 + (k : Int) by omega] at hc
          omega
      have hrK := hrow K
      omega
  have hN := hsum N
  have hs6 := bulkCountT_spacetime_shift isNew10001T x p 13 S 6 K N
  have hs7 := bulkCountT_spacetime_shift isNew10001T x p 12 S 7 K N
  have hs8 := bulkCountT_spacetime_shift isNew10001T x p 11 S 8 K N
  have hs9 := bulkCountT_spacetime_shift isNew10001T x p 10 S 9 K N
  rw [show ((13 : Int).natAbs : Int) = 13 by decide] at hs6
  rw [show ((12 : Int).natAbs : Int) = 12 by decide] at hs7
  rw [show ((11 : Int).natAbs : Int) = 11 by decide] at hs8
  rw [show ((10 : Int).natAbs : Int) = 10 by decide] at hs9
  have hinh := inh_new_10001_bulk x p S K N
  omega

private theorem white_C_M_part (x : Int → Bool) (p : Int) (S K N : Nat) :
    -30 * (N : Int) ≤
      3 * (bulkCount (is1ZeroRun1 1) x p S K N : Int) +
      6 * (bulkCount (is1ZeroRun1 2) x p S K N : Int) +
      6 * (bulkCount (is1ZeroRun1 3) x p S K N : Int) -
      6 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) -
      8 * (bulkCount (is1ZeroRun1 5) x p S K N : Int) +
      (bulkCount (is1ZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 5) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 7) x p S K N : Int) -
      3 * (bulkCount (isZeroRun 1) x p S K N : Int) +
      3 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      12 * (bulkCount (isZeroRun 4) x p S K N : Int) -
      8 * (bulkCount (isZeroRun 5) x p S K N : Int) -
      12 * (bulkCount (isZeroRun 6) x p S K N : Int) +
      9 * (bulkCount (isZeroRun 7) x p S K N : Int) -
      (bulkCount (isZeroRun 9) x p S K N : Int) ∧
    3 * (bulkCount (is1ZeroRun1 1) x p S K N : Int) +
      6 * (bulkCount (is1ZeroRun1 2) x p S K N : Int) +
      6 * (bulkCount (is1ZeroRun1 3) x p S K N : Int) -
      6 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) -
      8 * (bulkCount (is1ZeroRun1 5) x p S K N : Int) +
      (bulkCount (is1ZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 5) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 7) x p S K N : Int) -
      3 * (bulkCount (isZeroRun 1) x p S K N : Int) +
      3 * (bulkCount (isZeroRun 3) x p S K N : Int) +
      12 * (bulkCount (isZeroRun 4) x p S K N : Int) -
      8 * (bulkCount (isZeroRun 5) x p S K N : Int) -
      12 * (bulkCount (isZeroRun 6) x p S K N : Int) +
      9 * (bulkCount (isZeroRun 7) x p S K N : Int) -
      (bulkCount (isZeroRun 9) x p S K N : Int) ≤ 30 * (N : Int) := by
  have z1 := bulk_zeroRun_step 1 x p S K N
  have z2 := bulk_zeroRun_step 2 x p S K N
  have z3 := bulk_zeroRun_step 3 x p S K N
  have z4 := bulk_zeroRun_step 4 x p S K N
  have z5 := bulk_zeroRun_step 5 x p S K N
  have z6 := bulk_zeroRun_step 6 x p S K N
  have z7 := bulk_zeroRun_step 7 x p S K N
  have z8 := bulk_zeroRun_step 8 x p S K N
  have r1 := bulk_zeroRun1_step 1 x p S K N
  have r2 := bulk_zeroRun1_step 2 x p S K N
  have r3 := bulk_zeroRun1_step 3 x p S K N
  have r4 := bulk_zeroRun1_step 4 x p S K N
  have r5 := bulk_zeroRun1_step 5 x p S K N
  have r7 := bulk_zeroRun1_step 7 x p S K N
  simp only [show 1 + 1 = 2 by decide, show 2 + 1 = 3 by decide,
    show 3 + 1 = 4 by decide, show 4 + 1 = 5 by decide, show 5 + 1 = 6 by decide,
    show 6 + 1 = 7 by decide, show 7 + 1 = 8 by decide, show 8 + 1 = 9 by decide]
    at z1 z2 z3 z4 z5 z6 z7 z8 r1 r2 r3 r4 r5 r7
  omega

private theorem white_C_0_part (x : Int → Bool) (p : Int) (S K N : Nat) :
    -9 * (N : Int) ≤
      2 * (bulkCount (is1ZeroRun1 1) x p S K N : Int) +
      4 * (bulkCount (is1ZeroRun1 2) x p S K N : Int) -
      2 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) -
      (bulkCount (is1ZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun 1) x p S K N : Int) +
      6 * (bulkCount (isZeroRun 3) x p S K N : Int) -
      2 * (bulkCount (isZeroRun 4) x p S K N : Int) -
      4 * (bulkCount (isZeroRun 5) x p S K N : Int) +
      2 * (bulkCount (isZeroRun 6) x p S K N : Int) +
      3 * (bulkCount (isZeroRun 7) x p S K N : Int) -
      4 * (bulkCount (isZeroRun 8) x p S K N : Int) +
      (bulkCount (isZeroRun 9) x p S K N : Int) ∧
    2 * (bulkCount (is1ZeroRun1 1) x p S K N : Int) +
      4 * (bulkCount (is1ZeroRun1 2) x p S K N : Int) -
      2 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) -
      (bulkCount (is1ZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 7) x p S K N : Int) -
      2 * (bulkCount (isZeroRun 1) x p S K N : Int) +
      6 * (bulkCount (isZeroRun 3) x p S K N : Int) -
      2 * (bulkCount (isZeroRun 4) x p S K N : Int) -
      4 * (bulkCount (isZeroRun 5) x p S K N : Int) +
      2 * (bulkCount (isZeroRun 6) x p S K N : Int) +
      3 * (bulkCount (isZeroRun 7) x p S K N : Int) -
      4 * (bulkCount (isZeroRun 8) x p S K N : Int) +
      (bulkCount (isZeroRun 9) x p S K N : Int) ≤ 9 * (N : Int) := by
  have z1 := bulk_zeroRun_step 1 x p S K N
  have z2 := bulk_zeroRun_step 2 x p S K N
  have z3 := bulk_zeroRun_step 3 x p S K N
  have z4 := bulk_zeroRun_step 4 x p S K N
  have z5 := bulk_zeroRun_step 5 x p S K N
  have z6 := bulk_zeroRun_step 6 x p S K N
  have z7 := bulk_zeroRun_step 7 x p S K N
  have z8 := bulk_zeroRun_step 8 x p S K N
  have r1 := bulk_zeroRun1_step 1 x p S K N
  have r2 := bulk_zeroRun1_step 2 x p S K N
  have r4 := bulk_zeroRun1_step 4 x p S K N
  have r7 := bulk_zeroRun1_step 7 x p S K N
  simp only [show 1 + 1 = 2 by decide, show 2 + 1 = 3 by decide,
    show 3 + 1 = 4 by decide, show 4 + 1 = 5 by decide, show 5 + 1 = 6 by decide,
    show 6 + 1 = 7 by decide, show 7 + 1 = 8 by decide, show 8 + 1 = 9 by decide]
    at z1 z2 z3 z4 z5 z6 z7 z8 r1 r2 r4 r7
  omega

private theorem white_C_16_part (x : Int → Bool) (p : Int) (S K N : Nat) :
    (bulkCount (isZeroRun 16) x p S K N : Int) - (bulkCount (isZeroRun 18) x p S K N : Int) -
      2 * (bulkCount (isZeroRun1 16) x p S K N : Int) +
      (bulkCount (is1ZeroRun1 16) x p S K N : Int) ≤ (N : Int) := by
  have z16 := bulk_zeroRun_step 16 x p S K N
  have z17 := bulk_zeroRun_step 17 x p S K N
  have r16 := bulk_zeroRun1_step 16 x p S K N
  simp only [show 16 + 1 = 17 by decide, show 17 + 1 = 18 by decide] at z16 z17 r16
  omega

private theorem zeroRun_discrete_convex (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * (bulkCount (isZeroRun (m + 1)) x p S K N : Int) ≤
      (bulkCount (isZeroRun m) x p S K N : Int) +
      (bulkCount (isZeroRun (m + 2)) x p S K N : Int) + (N : Int) := by
  have zm := bulk_zeroRun_step m x p S K N
  have zm1 := bulk_zeroRun_step (m + 1) x p S K N
  have rm := bulk_zeroRun1_step m x p S K N
  rw [show m + 1 + 1 = m + 2 by omega] at zm1
  omega

private def cWeightC (r : Nat) (M : Int) (m : Nat) : Int :=
  if m = 4 then -36 * M + 24
  else if m = 5 then 24 * M + 48
  else if m = 7 then -3 * M + 12
  else if m = 16 then 48 - 3 * M
  else if m = 2 * r + 1 then 24 * M - 48 * (r : Int) + 76
  else if 8 ≤ m ∧ m ≤ 2 * r ∧ m % 2 = 0 then 48
  else 0

private def alphaC (r : Nat) (M : Int) (m : Nat) : Int :=
  (if m = 12 then -(6 * M + 16) else 0) + (if 1 ≤ m then cWeightC r M (m - 1) else 0)

private def betaC (r : Nat) (M : Int) (m : Nat) : Int := cWeightC r M m

private theorem cWeightC_le16 (r m : Nat) (M : Int) (hr : 8 ≤ r) (hm : m ≤ 16) :
    cWeightC r M m =
      if m = 4 then -36 * M + 24
      else if m = 5 then 24 * M + 48
      else if m = 7 then -3 * M + 12
      else if m = 16 then 48 - 3 * M
      else if 8 ≤ m ∧ m % 2 = 0 then 48
      else 0 := by
  unfold cWeightC
  have hne : m ≠ 2 * r + 1 := by omega
  have hle : m ≤ 2 * r := by omega
  simp only [hne, hle, ite_false, true_and]

private theorem stepCoeff_alphaC (r u : Nat) (M : Int) (hr : 8 ≤ r) (hu : u ≤ 2 * r + 2) :
    stepCoeff (alphaC r M) (2 * r + 2) u =
      if u ≤ 4 then 0
      else if u = 5 then 24 - 36 * M
      else if u ≤ 7 then 72 - 12 * M
      else if u = 8 then 84 - 15 * M
      else if u ≤ 10 then 132 - 15 * M
      else if u = 11 then 180 - 15 * M
      else if u = 12 then 164 - 21 * M
      else if u ≤ 14 then 212 - 21 * M
      else if u ≤ 16 then 260 - 21 * M
      else if u ≤ 2 * r + 1 then 308 - 24 * M + 48 * (((u - 17) / 2 : Nat) : Int)
      else 0 := by
  induction u with
  | zero => simp [stepCoeff_zero]
  | succ u ih =>
    rw [stepCoeff_succ (alphaC r M) (2 * r + 2) u (by omega), ih (by omega)]
    by_cases h16 : u + 1 ≤ 16
    · have ha : alphaC r M (u + 1) =
          (if u + 1 = 12 then -(6 * M + 16) else 0) + cWeightC r M u := by
        unfold alphaC; simp
      rw [ha, cWeightC_le16 r u M hr (by omega)]
      have hcase : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨
          u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by omega
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; try omega)
    · by_cases h17 : u + 1 = 17
      · have hu16 : u = 16 := by omega
        rw [h17, hu16]
        have ha17 : alphaC r M 17 = 48 - 3 * M := by
          unfold alphaC cWeightC; simp
        rw [ha17]
        simp only [show ¬ (17 ≤ 4) by decide, show (17 : Nat) ≠ 5 by decide,
          show ¬ (17 ≤ 7) by decide, show (17 : Nat) ≠ 8 by decide, show ¬ (17 ≤ 10) by decide,
          show (17 : Nat) ≠ 11 by decide, show (17 : Nat) ≠ 12 by decide,
          show ¬ (17 ≤ 14) by decide, show ¬ (17 ≤ 16) by decide, show 17 ≤ 2 * r + 1 by omega,
          show ¬ (16 ≤ 4) by decide, show (16 : Nat) ≠ 5 by decide, show ¬ (16 ≤ 7) by decide,
          show (16 : Nat) ≠ 8 by decide, show ¬ (16 ≤ 10) by decide, show (16 : Nat) ≠ 11 by decide,
          show (16 : Nat) ≠ 12 by decide, show ¬ (16 ≤ 14) by decide, show 16 ≤ 16 by decide,
          show (17 - 17) / 2 = 0 by decide, ite_true, ite_false]
        omega
      · by_cases htop : u + 1 = 2 * r + 2
        · have hu1 : u = 2 * r + 1 := by omega
          rw [htop, hu1]
          have hat : alphaC r M (2 * r + 2) = 24 * M - 48 * (r : Int) + 76 := by
            unfold alphaC cWeightC
            simp [show 2 * r + 2 ≠ 12 by omega, show 1 ≤ 2 * r + 2 by omega,
              show 2 * r + 1 ≠ 4 by omega, show 2 * r + 1 ≠ 5 by omega,
              show 2 * r + 1 ≠ 7 by omega, show 2 * r + 1 ≠ 16 by omega]
          rw [hat]
          simp only [show ¬ (2 * r + 2 ≤ 4) by omega, show 2 * r + 2 ≠ 5 by omega,
            show ¬ (2 * r + 2 ≤ 7) by omega, show 2 * r + 2 ≠ 8 by omega,
            show ¬ (2 * r + 2 ≤ 10) by omega, show 2 * r + 2 ≠ 11 by omega,
            show 2 * r + 2 ≠ 12 by omega, show ¬ (2 * r + 2 ≤ 14) by omega,
            show ¬ (2 * r + 2 ≤ 16) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
            show ¬ (2 * r + 1 ≤ 4) by omega, show 2 * r + 1 ≠ 5 by omega,
            show ¬ (2 * r + 1 ≤ 7) by omega, show 2 * r + 1 ≠ 8 by omega,
            show ¬ (2 * r + 1 ≤ 10) by omega, show 2 * r + 1 ≠ 11 by omega,
            show 2 * r + 1 ≠ 12 by omega, show ¬ (2 * r + 1 ≤ 14) by omega,
            show ¬ (2 * r + 1 ≤ 16) by omega, show 2 * r + 1 ≤ 2 * r + 1 by omega,
            ite_true, ite_false]
          have hd : (2 * r + 1 - 17) / 2 = r - 8 := by omega
          rw [hd, show ((r - 8 : Nat) : Int) = (r : Int) - 8 by omega]
          omega
        · -- Here `18 ≤ u + 1 ≤ 2 * r + 1`, so `17 ≤ u ≤ 2 * r`.
          have ha : alphaC r M (u + 1) = if u % 2 = 0 then 48 else 0 := by
            unfold alphaC cWeightC
            simp only [show u + 1 ≠ 12 by omega, show 1 ≤ u + 1 by omega, show u + 1 - 1 = u by omega,
              show u ≠ 4 by omega, show u ≠ 5 by omega, show u ≠ 7 by omega, show u ≠ 16 by omega,
              show u ≠ 2 * r + 1 by omega, ite_true, ite_false, Int.zero_add]
            by_cases hp : u % 2 = 0
            · simp [hp, show 8 ≤ u by omega, show u ≤ 2 * r by omega]
            · simp [hp]
          rw [ha]
          simp only [show ¬ (u + 1 ≤ 4) by omega, show u + 1 ≠ 5 by omega,
            show ¬ (u + 1 ≤ 7) by omega, show u + 1 ≠ 8 by omega, show ¬ (u + 1 ≤ 10) by omega,
            show u + 1 ≠ 11 by omega, show u + 1 ≠ 12 by omega, show ¬ (u + 1 ≤ 14) by omega,
            show ¬ (u + 1 ≤ 16) by omega, show u + 1 ≤ 2 * r + 1 by omega,
            show ¬ (u ≤ 4) by omega, show u ≠ 5 by omega, show ¬ (u ≤ 7) by omega,
            show u ≠ 8 by omega, show ¬ (u ≤ 10) by omega, show u ≠ 11 by omega,
            show u ≠ 12 by omega, show ¬ (u ≤ 14) by omega, show ¬ (u ≤ 16) by omega,
            show u ≤ 2 * r + 1 by omega, ite_true, ite_false]
          by_cases hpar : u % 2 = 0
          · have hd : (u + 1 - 17) / 2 = (u - 17) / 2 + 1 := by omega
            simp only [hpar, ite_true, hd, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
            omega
          · have hd : (u + 1 - 17) / 2 = (u - 17) / 2 := by omega
            simp only [hpar, ite_false, hd]
            omega

private theorem stepCoeff_betaC (r u : Nat) (M : Int) (hr : 8 ≤ r) (hu : u ≤ 2 * r + 2) :
    stepCoeff (betaC r M) (2 * r + 2) u =
      if u ≤ 10 then stepCoeff (alphaC r M) (2 * r + 2) (u + 1)
      else if u ≤ 2 * r then stepCoeff (alphaC r M) (2 * r + 2) (u + 1) + (6 * M + 16)
      else 6 * M + 16 := by
  induction u with
  | zero =>
    rw [stepCoeff_zero, stepCoeff_alphaC r 1 M hr (by omega)]
    simp
  | succ u ih =>
    rw [stepCoeff_succ (betaC r M) (2 * r + 2) u (by omega), ih (by omega)]
    by_cases h10 : u + 1 ≤ 10
    · simp only [h10, show u ≤ 10 by omega, ite_true]
      rw [stepCoeff_succ (alphaC r M) (2 * r + 2) (u + 1) (by omega)]
      have hab : alphaC r M (u + 2) = betaC r M (u + 1) := by
        unfold alphaC betaC
        simp [show u + 2 ≠ 12 by omega, show 1 ≤ u + 2 by omega]
      rw [hab]
    · by_cases h11 : u + 1 = 11
      · have hu10 : u = 10 := by omega
        rw [h11, hu10]
        simp only [show ¬ (11 ≤ 10) by decide, show 11 ≤ 2 * r by omega, show 10 ≤ 10 by decide,
          ite_true, ite_false]
        rw [stepCoeff_succ (alphaC r M) (2 * r + 2) 11 (by omega)]
        have hab : alphaC r M 12 = -(6 * M + 16) + betaC r M 11 := by
          unfold alphaC betaC; simp
        rw [hab]; omega
      · by_cases h2r : u + 1 ≤ 2 * r
        · simp only [h10, h2r, show ¬ (u ≤ 10) by omega, show u ≤ 2 * r by omega, ite_false, ite_true]
          rw [stepCoeff_succ (alphaC r M) (2 * r + 2) (u + 1) (by omega)]
          have hab : alphaC r M (u + 2) = betaC r M (u + 1) := by
            unfold alphaC betaC
            simp [show u + 2 ≠ 12 by omega, show 1 ≤ u + 2 by omega]
          rw [hab]; omega
        · by_cases h2r1 : u + 1 = 2 * r + 1
          · have hu2r : u = 2 * r := by omega
            rw [h2r1, hu2r]
            simp only [show ¬ (2 * r + 1 ≤ 10) by omega, show ¬ (2 * r + 1 ≤ 2 * r) by omega,
              show ¬ (2 * r ≤ 10) by omega, show 2 * r ≤ 2 * r by omega, ite_false, ite_true]
            have ha := stepCoeff_alphaC r (2 * r + 1) M hr (by omega)
            have hb : betaC r M (2 * r + 1) = 24 * M - 48 * (r : Int) + 76 := by
              unfold betaC cWeightC
              simp [show 2 * r + 1 ≠ 4 by omega, show 2 * r + 1 ≠ 5 by omega,
                show 2 * r + 1 ≠ 7 by omega, show 2 * r + 1 ≠ 16 by omega]
            rw [ha, hb]
            simp only [show ¬ (2 * r + 1 ≤ 4) by omega, show 2 * r + 1 ≠ 5 by omega,
              show ¬ (2 * r + 1 ≤ 7) by omega, show 2 * r + 1 ≠ 8 by omega,
              show ¬ (2 * r + 1 ≤ 10) by omega, show 2 * r + 1 ≠ 11 by omega,
              show 2 * r + 1 ≠ 12 by omega, show ¬ (2 * r + 1 ≤ 14) by omega,
              show ¬ (2 * r + 1 ≤ 16) by omega, show 2 * r + 1 ≤ 2 * r + 1 by omega,
              ite_false, ite_true]
            have hd : (2 * r + 1 - 17) / 2 = r - 8 := by omega
            rw [hd, show ((r - 8 : Nat) : Int) = (r : Int) - 8 by omega]
            omega
          · have h2r2 : u + 1 = 2 * r + 2 := by omega
            have hu1 : u = 2 * r + 1 := by omega
            rw [h2r2, hu1]
            have hb : betaC r M (2 * r + 2) = 0 := by
              unfold betaC cWeightC
              simp [show 2 * r + 2 ≠ 4 by omega, show 2 * r + 2 ≠ 5 by omega,
                show 2 * r + 2 ≠ 7 by omega, show 2 * r + 2 ≠ 16 by omega,
                show ¬ (2 * r + 2 ≤ 2 * r) by omega]
            rw [hb]
            simp only [show ¬ (2 * r + 2 ≤ 10) by omega, show ¬ (2 * r + 2 ≤ 2 * r) by omega,
              show ¬ (2 * r + 1 ≤ 10) by omega, show ¬ (2 * r + 1 ≤ 2 * r) by omega, ite_false]
            omega

private theorem cumBlack_alphaC_le17 (r : Nat) (M : Int) (hr : 8 ≤ r) :
    cumBlack (alphaC r M) (2 * r + 2) 0 = 0 ∧
    cumBlack (alphaC r M) (2 * r + 2) 1 = 0 ∧
    cumBlack (alphaC r M) (2 * r + 2) 2 = 0 ∧
    cumBlack (alphaC r M) (2 * r + 2) 3 = 0 ∧
    cumBlack (alphaC r M) (2 * r + 2) 4 = 0 ∧
    cumBlack (alphaC r M) (2 * r + 2) 5 = 24 - 36 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 6 = 96 - 48 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 7 = 168 - 60 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 8 = 252 - 75 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 9 = 384 - 90 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 10 = 516 - 105 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 11 = 696 - 120 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 12 = 860 - 141 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 13 = 1072 - 162 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 14 = 1284 - 183 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 15 = 1544 - 204 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 16 = 1804 - 225 * M ∧
    cumBlack (alphaC r M) (2 * r + 2) 17 = 2112 - 249 * M := by
  have hs := fun u (hu : u ≤ 17) => stepCoeff_alphaC r u M hr (by omega)
  have c0 : cumBlack (alphaC r M) (2 * r + 2) 0 = 0 := rfl
  have c1 : cumBlack (alphaC r M) (2 * r + 2) 1 = 0 := by
    rw [cumBlack, c0, hs 1 (by decide)]; simp
  have c2 : cumBlack (alphaC r M) (2 * r + 2) 2 = 0 := by
    rw [cumBlack, c1, hs 2 (by decide)]; simp
  have c3 : cumBlack (alphaC r M) (2 * r + 2) 3 = 0 := by
    rw [cumBlack, c2, hs 3 (by decide)]; simp
  have c4 : cumBlack (alphaC r M) (2 * r + 2) 4 = 0 := by
    rw [cumBlack, c3, hs 4 (by decide)]; simp
  have c5 : cumBlack (alphaC r M) (2 * r + 2) 5 = 24 - 36 * M := by
    rw [cumBlack, c4, hs 5 (by decide)]; simp
  have c6 : cumBlack (alphaC r M) (2 * r + 2) 6 = 96 - 48 * M := by
    rw [cumBlack, c5, hs 6 (by decide)]; simp; omega
  have c7 : cumBlack (alphaC r M) (2 * r + 2) 7 = 168 - 60 * M := by
    rw [cumBlack, c6, hs 7 (by decide)]; simp; omega
  have c8 : cumBlack (alphaC r M) (2 * r + 2) 8 = 252 - 75 * M := by
    rw [cumBlack, c7, hs 8 (by decide)]; simp; omega
  have c9 : cumBlack (alphaC r M) (2 * r + 2) 9 = 384 - 90 * M := by
    rw [cumBlack, c8, hs 9 (by decide)]; simp; omega
  have c10 : cumBlack (alphaC r M) (2 * r + 2) 10 = 516 - 105 * M := by
    rw [cumBlack, c9, hs 10 (by decide)]; simp; omega
  have c11 : cumBlack (alphaC r M) (2 * r + 2) 11 = 696 - 120 * M := by
    rw [cumBlack, c10, hs 11 (by decide)]; simp; omega
  have c12 : cumBlack (alphaC r M) (2 * r + 2) 12 = 860 - 141 * M := by
    rw [cumBlack, c11, hs 12 (by decide)]; simp; omega
  have c13 : cumBlack (alphaC r M) (2 * r + 2) 13 = 1072 - 162 * M := by
    rw [cumBlack, c12, hs 13 (by decide)]; simp; omega
  have c14 : cumBlack (alphaC r M) (2 * r + 2) 14 = 1284 - 183 * M := by
    rw [cumBlack, c13, hs 14 (by decide)]; simp; omega
  have c15 : cumBlack (alphaC r M) (2 * r + 2) 15 = 1544 - 204 * M := by
    rw [cumBlack, c14, hs 15 (by decide)]; simp; omega
  have c16 : cumBlack (alphaC r M) (2 * r + 2) 16 = 1804 - 225 * M := by
    rw [cumBlack, c15, hs 16 (by decide)]; simp; omega
  have c17 : cumBlack (alphaC r M) (2 * r + 2) 17 = 2112 - 249 * M := by
    rw [cumBlack, c16, hs 17 (by decide)]
    simp only [show ¬ (17 ≤ 4) by decide, show (17 : Nat) ≠ 5 by decide,
      show ¬ (17 ≤ 7) by decide, show (17 : Nat) ≠ 8 by decide, show ¬ (17 ≤ 10) by decide,
      show (17 : Nat) ≠ 11 by decide, show (17 : Nat) ≠ 12 by decide,
      show ¬ (17 ≤ 14) by decide, show ¬ (17 ≤ 16) by decide, show 17 ≤ 2 * r + 1 by omega,
      show (17 - 17) / 2 = 0 by decide, ite_true, ite_false]
    omega
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩

private theorem cumBlack_alphaC_odd (r k : Nat) (M : Int) (hr : 8 ≤ r) (hk8 : 8 ≤ k)
    (hkr : k ≤ r) :
    cumBlack (alphaC r M) (2 * r + 2) (2 * k + 1) =
      -48 * M * (k : Int) + 135 * M + 48 * (k : Int) * (k : Int) - 152 * (k : Int) + 256 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = 7
    · subst hbase
      have h17 := (cumBlack_alphaC_le17 r M hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [show 2 * (7 + 1) + 1 = 17 by decide, h17]; grind
    · have ih' := ih (by omega) (by omega)
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, cumBlack, cumBlack, ih']
      have ha1 := stepCoeff_alphaC r (2 * k + 1 + 1) M hr (by omega)
      have ha2 := stepCoeff_alphaC r (2 * k + 1 + 2) M hr (by omega)
      rw [ha1, ha2]
      have hd1 : (2 * k + 1 + 1 - 17) / 2 = k - 8 := by omega
      have hd2 : (2 * k + 1 + 2 - 17) / 2 = k - 7 := by omega
      simp only [show ¬ (2 * k + 1 + 1 ≤ 4) by omega, show 2 * k + 1 + 1 ≠ 5 by omega,
        show ¬ (2 * k + 1 + 1 ≤ 7) by omega, show 2 * k + 1 + 1 ≠ 8 by omega,
        show ¬ (2 * k + 1 + 1 ≤ 10) by omega, show 2 * k + 1 + 1 ≠ 11 by omega,
        show 2 * k + 1 + 1 ≠ 12 by omega, show ¬ (2 * k + 1 + 1 ≤ 14) by omega,
        show ¬ (2 * k + 1 + 1 ≤ 16) by omega, show 2 * k + 1 + 1 ≤ 2 * r + 1 by omega,
        show ¬ (2 * k + 1 + 2 ≤ 4) by omega, show 2 * k + 1 + 2 ≠ 5 by omega,
        show ¬ (2 * k + 1 + 2 ≤ 7) by omega, show 2 * k + 1 + 2 ≠ 8 by omega,
        show ¬ (2 * k + 1 + 2 ≤ 10) by omega, show 2 * k + 1 + 2 ≠ 11 by omega,
        show 2 * k + 1 + 2 ≠ 12 by omega, show ¬ (2 * k + 1 + 2 ≤ 14) by omega,
        show ¬ (2 * k + 1 + 2 ≤ 16) by omega, show 2 * k + 1 + 2 ≤ 2 * r + 1 by omega,
        ite_false, ite_true, hd1, hd2,
        show ((k - 8 : Nat) : Int) = (k : Int) - 8 by omega,
        show ((k - 7 : Nat) : Int) = (k : Int) - 7 by omega]
      grind

private theorem familyC_combine_id
    (r M KN B Z03 Z04 Z05 Z06 Z07 Z08 Z09 Z016 Z018 Z2r1 Z2r2 Z2r3
     R1 R2 R3 R4 R5 R7 R16 Rg5 Rg7 Rg16 ZA1 ZA2 ZB2 Z1_12
     Blk4 Blk5 Blk7 Blk16 BlkCh BlkTop : Int) :
    48 * KN + 24 * R4 + (3 * M - 12) * R7 + 3 * M * R16 + (48 * r - 24 * M - 76) * Z2r3 -
      6 * (M + 16) * B - (48 * r - 24 * M - 76) * Z2r1 - 48 * Z2r2 =
    (3 * M + 24) * (3 * KN - 5 * B - 3 * Z03 - R1) +
    (6 * M) * (R3 + ZA1 - R1) +
    (6 * M) * (Rg5 - ZA1 - ZA2) +
    (18 * M + 48) * (R4 + ZA2 + ZB2 - R2) +
    (6 * M + 24) * (Rg7 - 2 * ZA2) +
    (6 * M + 16) * (Z1_12 - 3 * ZB2) +
    (6 * M) * (Rg16 + 4 * R5 - 4 * R3) +
    (36 * M - 24) * (Z06 + Blk4 - Z04) +
    (24 * M + 48) * (Z05 - Z07 - Blk5) +
    (3 * M - 12) * (Z09 + Blk7 - Z07) +
    48 * (Z08 - Z2r2 - BlkCh) +
    (3 * M) * (Z018 + Blk16 - Z016) +
    (48 * r - 24 * M - 76) * (Z2r3 + BlkTop - Z2r1) +
    (-(6 * M + 16) * Z1_12 + (-36 * M + 24) * Blk4 + (24 * M + 48) * Blk5 +
      (-3 * M + 12) * Blk7 + 48 * BlkCh + (-3 * M) * Blk16 +
      (24 * M - 48 * r + 76) * BlkTop) +
    (3 * M) * (3 * R1 + 6 * R2 + 6 * R3 - 6 * R4 - 8 * R5 + R7 - 2 * Rg5 - 2 * Rg7 -
      3 * (KN - B) + 3 * Z03 + 12 * Z04 - 8 * Z05 - 12 * Z06 + 9 * Z07 - Z09) +
    12 * (2 * R1 + 4 * R2 - 2 * R4 - R7 - 2 * Rg7 - 2 * (KN - B) + 6 * Z03 - 2 * Z04 -
      4 * Z05 + 2 * Z06 + 3 * Z07 - 4 * Z08 + Z09) +
    (3 * M) * (Z016 - Z018 - 2 * Rg16 + R16) := by
  grind

private theorem black_potential_C (r : Nat) (M : Int)
    (hr : 8 ≤ r) (hMlo : (r : Int) ≤ M) (hMhi : M ≤ (r : Int) + 1) (hM9 : 9 ≤ M)
    (htop : -48 * M * (r : Int) + 141 * M + 48 * (r : Int) * (r : Int) -
      152 * (r : Int) + 272 ≤ 0)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    sumInt (fun m => alphaC r M m * (bulkCount (isOneRun m) x p S K N : Int)) (2 * r + 2) +
    sumInt (fun m => betaC r M m * (bulkCount (isOneRun01 m) x p S K N : Int)) (2 * r + 2) ≤
      (36 * M * (2 * (r : Int) + 2) +
        72 * M * (2 * (r : Int) + 2) * (2 * (r : Int) + 2)) * (N : Int) := by
  have hconv : ∀ u, 17 ≤ u → u + 2 ≤ 2 * r + 1 →
      (cumBlack (alphaC r M) (2 * r + 2) (u + 1) + (6 * M + 16)) -
      (cumBlack (alphaC r M) (2 * r + 2) u + (6 * M + 16)) ≤
      (cumBlack (alphaC r M) (2 * r + 2) (u + 2) + (6 * M + 16)) -
      (cumBlack (alphaC r M) (2 * r + 2) (u + 1) + (6 * M + 16)) := by
    intro u hu1 hu2
    simp only [cumBlack]
    rw [stepCoeff_alphaC r (u + 1) M hr (by omega), stepCoeff_alphaC r (u + 2) M hr (by omega)]
    simp only [show ¬ (u + 1 ≤ 4) by omega, show u + 1 ≠ 5 by omega,
      show ¬ (u + 1 ≤ 7) by omega, show u + 1 ≠ 8 by omega, show ¬ (u + 1 ≤ 10) by omega,
      show u + 1 ≠ 11 by omega, show u + 1 ≠ 12 by omega, show ¬ (u + 1 ≤ 14) by omega,
      show ¬ (u + 1 ≤ 16) by omega, show u + 1 ≤ 2 * r + 1 by omega,
      show ¬ (u + 2 ≤ 4) by omega, show u + 2 ≠ 5 by omega,
      show ¬ (u + 2 ≤ 7) by omega, show u + 2 ≠ 8 by omega, show ¬ (u + 2 ≤ 10) by omega,
      show u + 2 ≠ 11 by omega, show u + 2 ≠ 12 by omega, show ¬ (u + 2 ≤ 14) by omega,
      show ¬ (u + 2 ≤ 16) by omega, show u + 2 ≤ 2 * r + 1 by omega, ite_false, ite_true]
    have hdiv : (u + 1 - 17) / 2 ≤ (u + 2 - 17) / 2 := by omega
    omega
  have h17all := cumBlack_alphaC_le17 r M hr
  have hcb17 : cumBlack (alphaC r M) (2 * r + 2) 17 + (6 * M + 16) ≤ 0 := by
    rw [h17all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; omega
  have hcbTop : cumBlack (alphaC r M) (2 * r + 2) (2 * r + 1) + (6 * M + 16) ≤ 0 := by
    rw [cumBlack_alphaC_odd r r M hr hr (Nat.le_refl r)]; omega
  have hmid : ∀ v, 17 ≤ v → v ≤ 2 * r + 1 →
      cumBlack (alphaC r M) (2 * r + 2) v + (6 * M + 16) ≤ 0 :=
    discrete_convex_le_endpoints
      (fun v => cumBlack (alphaC r M) (2 * r + 2) v + (6 * M + 16))
      17 (2 * r + 1) (by omega) hconv hcb17 hcbTop
  have hcb_le17 : ∀ u ≤ 17, cumBlack (alphaC r M) (2 * r + 2) u ≤ 0 := by
    intro u hu
    have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨
      u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hcb_m5_12_17 : ∀ u, 12 ≤ u → u ≤ 17 →
      cumBlack (alphaC r M) (2 * r + 2) u + (6 * M + 16) ≤ 0 := by
    intro u h1 h2
    have hcases : u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hTop : stepCoeff (alphaC r M) (2 * r + 2) (2 * r + 2) ≤ 0 := by
    rw [stepCoeff_alphaC r (2 * r + 2) M hr (Nat.le_refl _)]
    simp [show ¬ (2 * r + 2 ≤ 4) by omega, show 2 * r + 2 ≠ 5 by omega,
      show ¬ (2 * r + 2 ≤ 7) by omega, show 2 * r + 2 ≠ 8 by omega,
      show ¬ (2 * r + 2 ≤ 10) by omega, show 2 * r + 2 ≠ 11 by omega,
      show 2 * r + 2 ≠ 12 by omega, show ¬ (2 * r + 2 ≤ 14) by omega,
      show ¬ (2 * r + 2 ≤ 16) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega]
  have hS : ∀ u ≤ 2 * r + 2, cumBlack (alphaC r M) (2 * r + 2) u ≤ 0 := by
    intro u hu
    by_cases h17 : u ≤ 17
    · exact hcb_le17 u h17
    · by_cases h2r2 : u = 2 * r + 2
      · rw [h2r2, cumBlack, stepCoeff_alphaC r (2 * r + 2) M hr (Nat.le_refl _)]
        simp only [show ¬ (2 * r + 2 ≤ 4) by omega, show 2 * r + 2 ≠ 5 by omega,
          show ¬ (2 * r + 2 ≤ 7) by omega, show 2 * r + 2 ≠ 8 by omega,
          show ¬ (2 * r + 2 ≤ 10) by omega, show 2 * r + 2 ≠ 11 by omega,
          show 2 * r + 2 ≠ 12 by omega, show ¬ (2 * r + 2 ≤ 14) by omega,
          show ¬ (2 * r + 2 ≤ 16) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
          ite_false, Int.add_zero]
        have := hmid (2 * r + 1) (by omega) (Nat.le_refl _); omega
      · have := hmid u (by omega) (by omega); omega
  have hSE : ∀ u ≤ 2 * r + 2,
      cumBlack (alphaC r M) (2 * r + 2) u + stepCoeff (betaC r M) (2 * r + 2) u ≤ 0 := by
    intro u hu
    rw [stepCoeff_betaC r u M hr hu]
    by_cases h10 : u ≤ 10
    · simp only [h10, ite_true]
      have hstep : cumBlack (alphaC r M) (2 * r + 2) (u + 1) =
          cumBlack (alphaC r M) (2 * r + 2) u + stepCoeff (alphaC r M) (2 * r + 2) (u + 1) := rfl
      have := hcb_le17 (u + 1) (by omega)
      omega
    · by_cases h2r : u ≤ 2 * r
      · simp only [h10, h2r, ite_false, ite_true]
        have hstep : cumBlack (alphaC r M) (2 * r + 2) (u + 1) =
            cumBlack (alphaC r M) (2 * r + 2) u + stepCoeff (alphaC r M) (2 * r + 2) (u + 1) := rfl
        by_cases h16 : u + 1 ≤ 17
        · have := hcb_m5_12_17 (u + 1) (by omega) h16; omega
        · have := hmid (u + 1) (by omega) (by omega); omega
      · simp only [h10, h2r, ite_false]
        by_cases h2r1 : u = 2 * r + 1
        · rw [h2r1]; exact hcbTop
        · have h2r2 : u = 2 * r + 2 := by omega
          rw [h2r2, cumBlack, stepCoeff_alphaC r (2 * r + 2) M hr (Nat.le_refl _)]
          simp only [show ¬ (2 * r + 2 ≤ 4) by omega, show 2 * r + 2 ≠ 5 by omega,
            show ¬ (2 * r + 2 ≤ 7) by omega, show 2 * r + 2 ≠ 8 by omega,
            show ¬ (2 * r + 2 ≤ 10) by omega, show 2 * r + 2 ≠ 11 by omega,
            show 2 * r + 2 ≠ 12 by omega, show ¬ (2 * r + 2 ≤ 14) by omega,
            show ¬ (2 * r + 2 ≤ 16) by omega, show ¬ (2 * r + 2 ≤ 2 * r + 1) by omega,
            ite_false, Int.add_zero]
          exact hcbTop
  have hPhi : ∀ u ≤ 2 * r + 2,
      -cumBlack (alphaC r M) (2 * r + 2) u ≤ 36 * M * (2 * (r : Int) + 2) := by
    have hlow : ∀ u ≤ 2 * r + 2,
        -cumBlack (alphaC r M) (2 * r + 2) u ≤ 36 * M * (u : Int) := by
      intro u
      induction u with
      | zero => intro _; simp [cumBlack]
      | succ u ih =>
        intro hu
        rw [cumBlack, stepCoeff_alphaC r (u + 1) M hr hu]
        have hprev := ih (by omega)
        have hmul : 36 * M * ((u + 1 : Nat) : Int) = 36 * M * (u : Int) + 36 * M := by
          rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split
              · omega
              · split
                · omega
                · split
                  · omega
                  · split
                    · omega
                    · split
                      · omega
                      · split
                        · omega
                        · split <;> omega
    intro u hu
    have h1 := hlow u hu
    have h2 := Int.mul_le_mul_of_nonneg_left (show (u : Int) ≤ 2 * (r : Int) + 2 by omega)
      (show (0 : Int) ≤ 36 * M by omega)
    omega
  have hShift :
      sumInt (fun m => ((alphaC r M m).natAbs : Int) * (m : Int) +
                       ((betaC r M m).natAbs : Int) * (m : Int)) (2 * r + 2) ≤
        72 * M * (2 * (r : Int) + 2) * (2 * (r : Int) + 2) := by
    have hcw : ∀ j, ((cWeightC r M j).natAbs : Int) ≤ 36 * M := by
      intro j; unfold cWeightC
      split
      · omega
      · split
        · omega
        · split
          · omega
          · split
            · omega
            · split
              · omega
              · split <;> omega
    have hterm : ∀ k, 1 ≤ k → k ≤ 2 * r + 2 →
        ((alphaC r M k).natAbs : Int) * (k : Int) + ((betaC r M k).natAbs : Int) * (k : Int) ≤
          72 * M * (2 * (r : Int) + 2) := by
      intro k hk1 hk2
      have ha : ((alphaC r M k).natAbs : Int) ≤ 36 * M := by
        unfold alphaC
        by_cases h12 : k = 12
        · subst h12
          simp only [ite_true, show (1 : Nat) ≤ 12 by decide, show (12 : Nat) - 1 = 11 by decide]
          have h11 : cWeightC r M 11 = 0 := by
            unfold cWeightC; simp [show 11 ≠ 2 * r + 1 by omega]
          rw [h11]; omega
        · simp only [h12, ite_false, show 1 ≤ k by omega, ite_true, Int.zero_add]
          exact hcw (k - 1)
      have hb : ((betaC r M k).natAbs : Int) ≤ 36 * M := hcw k
      have h1 := Int.mul_le_mul ha (show (k : Int) ≤ 2 * (r : Int) + 2 by omega)
        (by omega) (by omega)
      have h2 := Int.mul_le_mul hb (show (k : Int) ≤ 2 * (r : Int) + 2 by omega)
        (by omega) (by omega)
      grind
    have hle := sumInt_le _ (fun _ => 72 * M * (2 * (r : Int) + 2)) (2 * r + 2) hterm
    rw [sumInt_const, show ((2 * r + 2 : Nat) : Int) = 2 * (r : Int) + 2 by omega] at hle
    exact hle
  exact black_run_potential_bulk (alphaC r M) (betaC r M) (2 * r + 2)
    (36 * M * (2 * (r : Int) + 2)) (72 * M * (2 * (r : Int) + 2) * (2 * (r : Int) + 2))
    hS hSE hTop hPhi hShift x p S K N

private theorem sumInt_alphaC_base17 (r : Nat) (M : Int) (hr : 8 ≤ r) (f g : Nat → Int) :
    sumInt (fun m => alphaC r M m * f m) 17 + sumInt (fun m => betaC r M m * g m) 16 =
      -(6 * M + 16) * f 12 +
      (-36 * M + 24) * (f 5 + g 4) + (24 * M + 48) * (f 6 + g 5) + (-3 * M + 12) * (f 8 + g 7) +
      48 * sumInt (fun j => f (8 + 2 * j - 1) + g (8 + 2 * j - 2)) 5 +
      (-3 * M) * (f 17 + g 16) := by
  have hc := fun m (hm : m ≤ 16) => cWeightC_le16 r m M hr hm
  have a1 : alphaC r M 1 = 0 := by unfold alphaC; rw [hc 0 (by decide)]; simp
  have a2 : alphaC r M 2 = 0 := by unfold alphaC; rw [hc 1 (by decide)]; simp
  have a3 : alphaC r M 3 = 0 := by unfold alphaC; rw [hc 2 (by decide)]; simp
  have a4 : alphaC r M 4 = 0 := by unfold alphaC; rw [hc 3 (by decide)]; simp
  have a5 : alphaC r M 5 = -36 * M + 24 := by unfold alphaC; rw [hc 4 (by decide)]; simp
  have a6 : alphaC r M 6 = 24 * M + 48 := by unfold alphaC; rw [hc 5 (by decide)]; simp
  have a7 : alphaC r M 7 = 0 := by unfold alphaC; rw [hc 6 (by decide)]; simp
  have a8 : alphaC r M 8 = -3 * M + 12 := by unfold alphaC; rw [hc 7 (by decide)]; simp
  have a9 : alphaC r M 9 = 48 := by unfold alphaC; rw [hc 8 (by decide)]; simp
  have a10 : alphaC r M 10 = 0 := by unfold alphaC; rw [hc 9 (by decide)]; simp
  have a11 : alphaC r M 11 = 48 := by unfold alphaC; rw [hc 10 (by decide)]; simp
  have a12 : alphaC r M 12 = -(6 * M + 16) := by unfold alphaC; rw [hc 11 (by decide)]; simp
  have a13 : alphaC r M 13 = 48 := by unfold alphaC; rw [hc 12 (by decide)]; simp
  have a14 : alphaC r M 14 = 0 := by unfold alphaC; rw [hc 13 (by decide)]; simp
  have a15 : alphaC r M 15 = 48 := by unfold alphaC; rw [hc 14 (by decide)]; simp
  have a16 : alphaC r M 16 = 0 := by unfold alphaC; rw [hc 15 (by decide)]; simp
  have a17 : alphaC r M 17 = 48 - 3 * M := by unfold alphaC; rw [hc 16 (by decide)]; simp
  have b1 : betaC r M 1 = 0 := by unfold betaC; rw [hc 1 (by decide)]; simp
  have b2 : betaC r M 2 = 0 := by unfold betaC; rw [hc 2 (by decide)]; simp
  have b3 : betaC r M 3 = 0 := by unfold betaC; rw [hc 3 (by decide)]; simp
  have b4 : betaC r M 4 = -36 * M + 24 := by unfold betaC; rw [hc 4 (by decide)]; simp
  have b5 : betaC r M 5 = 24 * M + 48 := by unfold betaC; rw [hc 5 (by decide)]; simp
  have b6 : betaC r M 6 = 0 := by unfold betaC; rw [hc 6 (by decide)]; simp
  have b7 : betaC r M 7 = -3 * M + 12 := by unfold betaC; rw [hc 7 (by decide)]; simp
  have b8 : betaC r M 8 = 48 := by unfold betaC; rw [hc 8 (by decide)]; simp
  have b9 : betaC r M 9 = 0 := by unfold betaC; rw [hc 9 (by decide)]; simp
  have b10 : betaC r M 10 = 48 := by unfold betaC; rw [hc 10 (by decide)]; simp
  have b11 : betaC r M 11 = 0 := by unfold betaC; rw [hc 11 (by decide)]; simp
  have b12 : betaC r M 12 = 48 := by unfold betaC; rw [hc 12 (by decide)]; simp
  have b13 : betaC r M 13 = 0 := by unfold betaC; rw [hc 13 (by decide)]; simp
  have b14 : betaC r M 14 = 48 := by unfold betaC; rw [hc 14 (by decide)]; simp
  have b15 : betaC r M 15 = 0 := by unfold betaC; rw [hc 15 (by decide)]; simp
  have b16 : betaC r M 16 = 48 - 3 * M := by unfold betaC; rw [hc 16 (by decide)]; simp
  simp only [sumInt, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
    Int.zero_mul, Int.zero_add, Int.add_zero]
  change (-36 * M + 24) * f 5 + (24 * M + 48) * f 6 + (-3 * M + 12) * f 8 + 48 * f 9 +
      48 * f 11 + -(6 * M + 16) * f 12 + 48 * f 13 + 48 * f 15 + (48 - 3 * M) * f 17 +
      ((-36 * M + 24) * g 4 + (24 * M + 48) * g 5 + (-3 * M + 12) * g 7 + 48 * g 8 +
        48 * g 10 + 48 * g 12 + 48 * g 14 + (48 - 3 * M) * g 16) =
    -(6 * M + 16) * f 12 + (-36 * M + 24) * (f 5 + g 4) + (24 * M + 48) * (f 6 + g 5) +
      (-3 * M + 12) * (f 8 + g 7) +
      48 * ((f 9 + g 8) + (f 11 + g 10) + (f 13 + g 12) + (f 15 + g 14) + (f 17 + g 16)) +
      (-3 * M) * (f 17 + g 16)
  grind

private theorem sumInt_alphaC_betaC_eq (r : Nat) (M : Int) (hr : 8 ≤ r) (f g : Nat → Int) :
    sumInt (fun m => alphaC r M m * f m) (2 * r + 2) +
    sumInt (fun m => betaC r M m * g m) (2 * r + 2) =
      -(6 * M + 16) * f 12 +
      (-36 * M + 24) * (f 5 + g 4) + (24 * M + 48) * (f 6 + g 5) + (-3 * M + 12) * (f 8 + g 7) +
      48 * sumInt (fun j => f (8 + 2 * j - 1) + g (8 + 2 * j - 2)) (r - 3) +
      (-3 * M) * (f 17 + g 16) +
      (24 * M - 48 * (r : Int) + 76) * (f (2 * r + 2) + g (2 * r + 1)) := by
  have hpart : ∀ k : Nat, 8 ≤ k → k ≤ r →
      sumInt (fun m => alphaC r M m * f m) (2 * k + 1) +
      sumInt (fun m => betaC r M m * g m) (2 * k) =
      -(6 * M + 16) * f 12 +
      (-36 * M + 24) * (f 5 + g 4) + (24 * M + 48) * (f 6 + g 5) + (-3 * M + 12) * (f 8 + g 7) +
      48 * sumInt (fun j => f (8 + 2 * j - 1) + g (8 + 2 * j - 2)) (k - 3) +
      (-3 * M) * (f 17 + g 16) := by
    intro k
    induction k with
    | zero => intro h8 _; omega
    | succ k ih =>
      intro h8 hkr
      by_cases hbase : k = 7
      · subst hbase; exact sumInt_alphaC_base17 r M hr f g
      · have ih' := ih (by omega) (by omega)
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
        have h3 : (k + 1) - 3 = (k - 3) + 1 := by omega
        have hsum2 : ∀ (h : Nat → Int) (n : Nat),
            sumInt h (n + 2) = sumInt h n + h (n + 1) + h (n + 2) := fun _ _ => rfl
        rw [h1, h2, h3]
        conv => lhs; arg 1; rw [hsum2]
        conv => lhs; arg 2; rw [hsum2]
        have hsc : sumInt (fun j => f (8 + 2 * j - 1) + g (8 + 2 * j - 2)) ((k - 3) + 1) =
            sumInt (fun j => f (8 + 2 * j - 1) + g (8 + 2 * j - 2)) (k - 3) +
              (f (2 * k + 3) + g (2 * k + 2)) := by
          rw [sumInt, show 8 + 2 * (k - 3 + 1) - 1 = 2 * k + 3 by omega,
            show 8 + 2 * (k - 3 + 1) - 2 = 2 * k + 2 by omega]
        rw [hsc]
        have ha1 : alphaC r M (2 * k + 1 + 1) = 0 := by
          unfold alphaC cWeightC
          simp only [show 2 * k + 1 + 1 ≠ 12 by omega, show 1 ≤ 2 * k + 1 + 1 by omega,
            show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, show 2 * k + 1 ≠ 4 by omega,
            show 2 * k + 1 ≠ 5 by omega, show 2 * k + 1 ≠ 7 by omega,
            show 2 * k + 1 ≠ 16 by omega, show 2 * k + 1 ≠ 2 * r + 1 by omega,
            ite_false, ite_true, Int.zero_add]
          split
          · omega
          · rfl
        have ha2 : alphaC r M (2 * k + 1 + 2) = 48 := by
          unfold alphaC cWeightC
          simp only [show 2 * k + 1 + 2 ≠ 12 by omega, show 1 ≤ 2 * k + 1 + 2 by omega,
            show 2 * k + 1 + 2 - 1 = 2 * k + 2 by omega, show 2 * k + 2 ≠ 4 by omega,
            show 2 * k + 2 ≠ 5 by omega, show 2 * k + 2 ≠ 7 by omega,
            show 2 * k + 2 ≠ 16 by omega, show 2 * k + 2 ≠ 2 * r + 1 by omega,
            ite_false, ite_true, Int.zero_add]
          split
          · rfl
          · omega
        have hb1 : betaC r M (2 * k + 1) = 0 := by
          unfold betaC cWeightC
          simp only [show 2 * k + 1 ≠ 4 by omega, show 2 * k + 1 ≠ 5 by omega,
            show 2 * k + 1 ≠ 7 by omega, show 2 * k + 1 ≠ 16 by omega,
            show 2 * k + 1 ≠ 2 * r + 1 by omega, ite_false]
          split
          · omega
          · rfl
        have hb2 : betaC r M (2 * k + 2) = 48 := by
          unfold betaC cWeightC
          simp only [show 2 * k + 2 ≠ 4 by omega, show 2 * k + 2 ≠ 5 by omega,
            show 2 * k + 2 ≠ 7 by omega, show 2 * k + 2 ≠ 16 by omega,
            show 2 * k + 2 ≠ 2 * r + 1 by omega, ite_false]
          split
          · rfl
          · omega
        rw [ha1, ha2, hb1, hb2, show 2 * k + 1 + 2 = 2 * k + 3 by omega]
        grind
  have hp_end := hpart r hr (Nat.le_refl r)
  have hsum1 : ∀ (h : Nat → Int) (n : Nat), sumInt h (n + 1) = sumInt h n + h (n + 1) :=
    fun _ _ => rfl
  have hsum2 : ∀ (h : Nat → Int) (n : Nat),
      sumInt h (n + 2) = sumInt h n + h (n + 1) + h (n + 2) := fun _ _ => rfl
  have hat : alphaC r M (2 * r + 2) = 24 * M - 48 * (r : Int) + 76 := by
    unfold alphaC cWeightC
    simp [show 2 * r + 2 ≠ 12 by omega, show 1 ≤ 2 * r + 2 by omega,
      show 2 * r + 1 ≠ 4 by omega, show 2 * r + 1 ≠ 5 by omega,
      show 2 * r + 1 ≠ 7 by omega, show 2 * r + 1 ≠ 16 by omega]
  have hb1 : betaC r M (2 * r + 1) = 24 * M - 48 * (r : Int) + 76 := by
    unfold betaC cWeightC
    simp [show 2 * r + 1 ≠ 4 by omega, show 2 * r + 1 ≠ 5 by omega,
      show 2 * r + 1 ≠ 7 by omega, show 2 * r + 1 ≠ 16 by omega]
  have hb2 : betaC r M (2 * r + 2) = 0 := by
    unfold betaC cWeightC
    simp [show 2 * r + 2 ≠ 4 by omega, show 2 * r + 2 ≠ 5 by omega,
      show 2 * r + 2 ≠ 7 by omega, show 2 * r + 2 ≠ 16 by omega,
      show ¬ (2 * r + 2 ≤ 2 * r) by omega]
  rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, hsum1]
  conv => lhs; arg 2; rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega, hsum2]
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega, hat, hb1, hb2]
  grind

private theorem unrestricted_white_run_price_eight_gen (r : Nat) (M : Int)
    (hr : 8 ≤ r) (hMlo : (r : Int) ≤ M) (hMhi : M ≤ (r : Int) + 1) (hM9 : 9 ≤ M)
    (htop : -48 * M * (r : Int) + 141 * M + 48 * (r : Int) * (r : Int) -
      152 * (r : Int) + 272 ≤ 0)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) + 12 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) +
      (24 * (r : Int) - 12 * M - 50) * (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) ≤
      3 * (M + 16) * (pooled x p S K N : Int) +
      (24 * (r : Int) - 12 * M - 26) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      (201 * M + 48 * (r : Int) + 84) * (K : Int) +
      (144 * M * (r : Int) * (r : Int) + 324 * M * (r : Int) + 468 * M +
        48 * (r : Int) + 170) * (N : Int) := by
  have hblk := black_potential_C r M hr hMlo hMhi hM9 htop x p S K N
  have hsum_eq := sumInt_alphaC_betaC_eq r M hr
    (fun m => (bulkCount (isOneRun m) x p S K N : Int))
    (fun m => (bulkCount (isOneRun01 m) x p S K N : Int))
  -- 3. Gather all inequalities and scale by exact nonnegative integer multipliers.
  have hbal := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hbal
  have hz1 : (bulkCount (isZeroRun 1) x p S K N : Int) = (K * N : Int) - (pooled x p S K N : Int) := by
    have := bulk_zeroRun1_eq_white x p S K N; omega
  have hinh1 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh2 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hC1 := newborn_C1_bulk x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp7 := zeroRun_preimage_bulk 7 (by decide) x p S K N
  have hp16 := zeroRun_preimage_bulk 16 (by decide) x p S K N
  have hpTop := zeroRun_preimage_bulk (2 * r + 1) (by omega) x p S K N
  have hch := zeroRun_preimage_chain 8 (r - 3) (by decide) x p S K N
  rw [show 8 + 2 * (r - 3) = 2 * r + 2 by omega] at hch
  have hwM := white_C_M_part x p S K N
  have hw0 := white_C_0_part x p S K N
  have hw16 := white_C_16_part x p S K N
  rw [hz1] at hwM hw0
  have hcv := zeroRun_discrete_convex (2 * r + 1) x p S K N
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega, show 2 * r + 1 + 2 = 2 * r + 3 by omega] at hcv
  -- Scale each inequality by its nonnegative multiplier.
  have e_bal := Int.mul_le_mul_of_nonneg_left
    (show 3 * (K * N : Int) - 5 * (pooled x p S K N : Int) -
      3 * (bulkCount (isZeroRun 3) x p S K N : Int) -
      (bulkCount (is1ZeroRun1 1) x p S K N : Int) ≤ 2 * (K : Int) + 5 * (N : Int) by omega)
    (show (0 : Int) ≤ 3 * M + 24 by omega)
  have e_inh1 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (is1ZeroRun1 3) x p S K N : Int) + (bulkCountT isNewA101T x p S K N : Int) -
      (bulkCount (is1ZeroRun1 1) x p S K N : Int) ≤ 5 * (K : Int) + (N : Int) by omega)
    (show (0 : Int) ≤ 6 * M by omega)
  have e_A1 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun1 5) x p S K N : Int) - (bulkCountT isNewA101T x p S K N : Int) -
      (bulkCountT isNewA1001T x p S K N : Int) ≤ 6 * (N : Int) by omega)
    (show (0 : Int) ≤ 6 * M by omega)
  have e_inh2 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (is1ZeroRun1 4) x p S K N : Int) + (bulkCountT isNewA1001T x p S K N : Int) +
      (bulkCountT isNewB1001T x p S K N : Int) - (bulkCount (is1ZeroRun1 2) x p S K N : Int) ≤
      5 * (K : Int) + (N : Int) by omega)
    (show (0 : Int) ≤ 18 * M + 48 by omega)
  have e_A2 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun1 7) x p S K N : Int) -
      2 * (bulkCountT isNewA1001T x p S K N : Int) ≤ (K : Int) + 9 * (N : Int) by omega)
    (show (0 : Int) ≤ 6 * M + 24 by omega)
  have e_I5 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isOneRun 12) x p S K N : Int) -
      3 * (bulkCountT isNewB1001T x p S K N : Int) ≤ 4 * (K : Int) + 2 * (N : Int) by omega)
    (show (0 : Int) ≤ 6 * M + 16 by omega)
  have e_C1 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun1 16) x p S K N : Int) +
      4 * (bulkCount (is1ZeroRun1 5) x p S K N : Int) -
      4 * (bulkCount (is1ZeroRun1 3) x p S K N : Int) ≤ 34 * (K : Int) + 50 * (N : Int) by omega)
    (show (0 : Int) ≤ 6 * M by omega)
  have e_p4 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun 6) x p S K N : Int) +
      ((bulkCount (isOneRun 5) x p S K N : Int) + (bulkCount (isOneRun01 4) x p S K N : Int)) -
      (bulkCount (isZeroRun 4) x p S K N : Int) ≤ (K : Int) + (N : Int) by
        simp only [show 4 + 2 = 6 by decide, show 4 + 1 = 5 by decide] at hp4; omega)
    (show (0 : Int) ≤ 36 * M - 24 by omega)
  have e_p5 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun 5) x p S K N : Int) -
      (bulkCount (isZeroRun 7) x p S K N : Int) -
      ((bulkCount (isOneRun 6) x p S K N : Int) + (bulkCount (isOneRun01 5) x p S K N : Int)) ≤
      (K : Int) + (N : Int) by
        simp only [show 5 + 2 = 7 by decide, show 5 + 1 = 6 by decide] at hp5; omega)
    (show (0 : Int) ≤ 24 * M + 48 by omega)
  have e_p7 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun 9) x p S K N : Int) +
      ((bulkCount (isOneRun 8) x p S K N : Int) + (bulkCount (isOneRun01 7) x p S K N : Int)) -
      (bulkCount (isZeroRun 7) x p S K N : Int) ≤ (K : Int) + (N : Int) by
        simp only [show 7 + 2 = 9 by decide, show 7 + 1 = 8 by decide] at hp7; omega)
    (show (0 : Int) ≤ 3 * M - 12 by omega)
  have e_ch := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun 8) x p S K N : Int) -
      (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int) -
      sumInt (fun j =>
        (bulkCount (isOneRun (8 + 2 * j - 1)) x p S K N : Int) +
        (bulkCount (isOneRun01 (8 + 2 * j - 2)) x p S K N : Int)) (r - 3) ≤
      ((r : Int) - 3) * ((K : Int) + (N : Int)) by
        rw [show ((r - 3 : Nat) : Int) = (r : Int) - 3 by omega] at hch; omega)
    (show (0 : Int) ≤ 48 by decide)
  have e_p16 := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun 18) x p S K N : Int) +
      ((bulkCount (isOneRun 17) x p S K N : Int) + (bulkCount (isOneRun01 16) x p S K N : Int)) -
      (bulkCount (isZeroRun 16) x p S K N : Int) ≤ (K : Int) + (N : Int) by
        simp only [show 16 + 2 = 18 by decide, show 16 + 1 = 17 by decide] at hp16; omega)
    (show (0 : Int) ≤ 3 * M by omega)
  have e_pTop := Int.mul_le_mul_of_nonneg_left
    (show (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) +
      ((bulkCount (isOneRun (2 * r + 2)) x p S K N : Int) +
        (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int)) -
      (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) ≤ (K : Int) + (N : Int) by
        rw [show 2 * r + 1 + 2 = 2 * r + 3 by omega,
          show 2 * r + 1 + 1 = 2 * r + 2 by omega] at hpTop
        omega)
    (show (0 : Int) ≤ 48 * (r : Int) - 24 * M - 76 by omega)
  have e_wM := Int.mul_le_mul_of_nonneg_left hwM.2 (show (0 : Int) ≤ 3 * M by omega)
  have e_w0 := Int.mul_le_mul_of_nonneg_left hw0.2 (show (0 : Int) ≤ 12 by decide)
  have e_w16 := Int.mul_le_mul_of_nonneg_left hw16 (show (0 : Int) ≤ 3 * M by omega)
  rw [hsum_eq] at hblk
  have hcomb := familyC_combine_id (r : Int) M (K * N : Int) (pooled x p S K N : Int)
    (bulkCount (isZeroRun 3) x p S K N : Int) (bulkCount (isZeroRun 4) x p S K N : Int)
    (bulkCount (isZeroRun 5) x p S K N : Int) (bulkCount (isZeroRun 6) x p S K N : Int)
    (bulkCount (isZeroRun 7) x p S K N : Int) (bulkCount (isZeroRun 8) x p S K N : Int)
    (bulkCount (isZeroRun 9) x p S K N : Int) (bulkCount (isZeroRun 16) x p S K N : Int)
    (bulkCount (isZeroRun 18) x p S K N : Int) (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int)
    (bulkCount (isZeroRun (2 * r + 2)) x p S K N : Int)
    (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int)
    (bulkCount (is1ZeroRun1 1) x p S K N : Int) (bulkCount (is1ZeroRun1 2) x p S K N : Int)
    (bulkCount (is1ZeroRun1 3) x p S K N : Int) (bulkCount (is1ZeroRun1 4) x p S K N : Int)
    (bulkCount (is1ZeroRun1 5) x p S K N : Int) (bulkCount (is1ZeroRun1 7) x p S K N : Int)
    (bulkCount (is1ZeroRun1 16) x p S K N : Int) (bulkCount (isZeroRun1 5) x p S K N : Int)
    (bulkCount (isZeroRun1 7) x p S K N : Int) (bulkCount (isZeroRun1 16) x p S K N : Int)
    (bulkCountT isNewA101T x p S K N : Int) (bulkCountT isNewA1001T x p S K N : Int)
    (bulkCountT isNewB1001T x p S K N : Int) (bulkCount (isOneRun 12) x p S K N : Int)
    ((bulkCount (isOneRun 5) x p S K N : Int) + (bulkCount (isOneRun01 4) x p S K N : Int))
    ((bulkCount (isOneRun 6) x p S K N : Int) + (bulkCount (isOneRun01 5) x p S K N : Int))
    ((bulkCount (isOneRun 8) x p S K N : Int) + (bulkCount (isOneRun01 7) x p S K N : Int))
    ((bulkCount (isOneRun 17) x p S K N : Int) + (bulkCount (isOneRun01 16) x p S K N : Int))
    (sumInt (fun j =>
      (bulkCount (isOneRun (8 + 2 * j - 1)) x p S K N : Int) +
      (bulkCount (isOneRun01 (8 + 2 * j - 2)) x p S K N : Int)) (r - 3))
    ((bulkCount (isOneRun (2 * r + 2)) x p S K N : Int) +
      (bulkCount (isOneRun01 (2 * r + 1)) x p S K N : Int))
  have hhalve_B : 2 * (3 * (M + 16) * (pooled x p S K N : Int)) =
      6 * (M + 16) * (pooled x p S K N : Int) := by grind
  have hhalve_Z1 : 2 * ((24 * (r : Int) - 12 * M - 26) *
      (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int)) =
      (48 * (r : Int) - 24 * M - 76) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      24 * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) := by grind
  have hhalve_Z3 : 2 * ((24 * (r : Int) - 12 * M - 50) *
      (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int)) =
      (48 * (r : Int) - 24 * M - 76) * (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) -
      24 * (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) := by grind
  have herr :
      (3 * M + 24) * (2 * (K : Int) + 5 * (N : Int)) +
      (6 * M) * (5 * (K : Int) + (N : Int)) + (6 * M) * (6 * (N : Int)) +
      (18 * M + 48) * (5 * (K : Int) + (N : Int)) + (6 * M + 24) * ((K : Int) + 9 * (N : Int)) +
      (6 * M + 16) * (4 * (K : Int) + 2 * (N : Int)) +
      (6 * M) * (34 * (K : Int) + 50 * (N : Int)) +
      (36 * M - 24) * ((K : Int) + (N : Int)) + (24 * M + 48) * ((K : Int) + (N : Int)) +
      (3 * M - 12) * ((K : Int) + (N : Int)) + 48 * (((r : Int) - 3) * ((K : Int) + (N : Int))) +
      (3 * M) * ((K : Int) + (N : Int)) + (48 * (r : Int) - 24 * M - 76) * ((K : Int) + (N : Int)) +
      (36 * M * (2 * (r : Int) + 2) + 72 * M * (2 * (r : Int) + 2) * (2 * (r : Int) + 2)) *
        (N : Int) +
      (3 * M) * (30 * (N : Int)) + 12 * (9 * (N : Int)) + (3 * M) * (N : Int) + 24 * (N : Int) =
      2 * ((201 * M + 48 * (r : Int) + 84) * (K : Int) +
        (144 * M * (r : Int) * (r : Int) + 324 * M * (r : Int) + 468 * M +
          48 * (r : Int) + 170) * (N : Int)) := by
    grind
  have hR7 : 0 ≤ (3 * M - 12) * (bulkCount (is1ZeroRun1 7) x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hR16 : 0 ≤ 3 * M * (bulkCount (is1ZeroRun1 16) x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  omega

/-- Family C (`8 / (r + 17)`) — Table-free unrestricted white-run price inequality for every
`r ≥ 8`, every initial row, and every `K × N` rectangle, using only finite local cones of width
at most `25` (no cap hypothesis and no life-geometry):
`24 K N ≤ 3(r + 17) B + (12r - 38) Z(0^{2r+1}) + O_r(K + N)`. -/
theorem unrestricted_white_run_price_eight_17 (r : Nat) (hr : 8 ≤ r) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    24 * (K * N : Int) ≤
      3 * ((r : Int) + 17) * (pooled x p S K N : Int) +
      (12 * (r : Int) - 38) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      (249 * (r : Int) + 285) * (K : Int) +
      (144 * (r : Int) * (r : Int) * (r : Int) + 468 * (r : Int) * (r : Int) +
        840 * (r : Int) + 638) * (N : Int) := by
  have h := unrestricted_white_run_price_eight_gen r ((r : Int) + 1) hr (by omega) (by omega)
    (by omega) (by grind) x p S K N
  have hR4 : 0 ≤ 12 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) :=
    Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have hZ3 : 0 ≤ (24 * (r : Int) - 12 * ((r : Int) + 1) - 50) *
      (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hK : (201 * ((r : Int) + 1) + 48 * (r : Int) + 84) * (K : Int) =
      (249 * (r : Int) + 285) * (K : Int) := by grind
  have hN : (144 * ((r : Int) + 1) * (r : Int) * (r : Int) + 324 * ((r : Int) + 1) * (r : Int) +
      468 * ((r : Int) + 1) + 48 * (r : Int) + 170) * (N : Int) =
      (144 * (r : Int) * (r : Int) * (r : Int) + 468 * (r : Int) * (r : Int) +
        840 * (r : Int) + 638) * (N : Int) := by grind
  have hB : 3 * (((r : Int) + 1) + 16) * (pooled x p S K N : Int) =
      3 * ((r : Int) + 17) * (pooled x p S K N : Int) := by grind
  have hZ1 : (24 * (r : Int) - 12 * ((r : Int) + 1) - 26) *
      (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) =
      (12 * (r : Int) - 38) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) := by grind
  rw [hK, hN, hB, hZ1] at h
  omega

/-- Family C (`8 / (r + 16)`) — Table-free unrestricted white-run price inequality for every
`r ≥ 25`, every initial row, and every `K × N` rectangle:
`24 K N ≤ 3(r + 16) B + (12r - 26) Z(0^{2r+1}) + O_r(K + N)`. -/
theorem unrestricted_white_run_price_eight_16 (r : Nat) (hr : 25 ≤ r) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    24 * (K * N : Int) ≤
      3 * ((r : Int) + 16) * (pooled x p S K N : Int) +
      (12 * (r : Int) - 26) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      (249 * (r : Int) + 84) * (K : Int) +
      (144 * (r : Int) * (r : Int) * (r : Int) + 324 * (r : Int) * (r : Int) +
        516 * (r : Int) + 170) * (N : Int) := by
  have h := unrestricted_white_run_price_eight_gen r (r : Int) (by omega) (by omega) (by omega)
    (by omega) (by grind) x p S K N
  have hR4 : 0 ≤ 12 * (bulkCount (is1ZeroRun1 4) x p S K N : Int) :=
    Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
  have hZ3 : 0 ≤ (24 * (r : Int) - 12 * (r : Int) - 50) *
      (bulkCount (isZeroRun (2 * r + 3)) x p S K N : Int) :=
    Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hK : (201 * (r : Int) + 48 * (r : Int) + 84) * (K : Int) =
      (249 * (r : Int) + 84) * (K : Int) := by grind
  have hN : (144 * (r : Int) * (r : Int) * (r : Int) + 324 * (r : Int) * (r : Int) +
      468 * (r : Int) + 48 * (r : Int) + 170) * (N : Int) =
      (144 * (r : Int) * (r : Int) * (r : Int) + 324 * (r : Int) * (r : Int) +
        516 * (r : Int) + 170) * (N : Int) := by grind
  have hZ1 : (24 * (r : Int) - 12 * (r : Int) - 26) *
      (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) =
      (12 * (r : Int) - 26) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) := by grind
  rw [hK, hN, hZ1] at h
  omega

end Ruliology.CellularAutomata.Rule30WhiteRunAlgebra
