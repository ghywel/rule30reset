module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Sharp bulk lower density bounds for Rule 30 under excluded white runs, periodicity, and western strips

This module establishes the lower-bound companion to `Rule30BulkStationaryDensity`
(`5 B ≤ 3 K N + 8 N + 2 K`, sharp ceiling `3/5`):

1. Exact 2D bulk imbalance identity (`bulk_imbalance_bounds`):
   On every stationary `K × N` Rule 30 rectangle (`pooled x p S K N`), the signed black-minus-white
   margin `2 B - K N` equals `#(100) - #(000)` up to exact telescoping boundary terms of magnitude
   at most `K + N`.
2. All-`r` unconditional lower density family (`bulk_lower_no_white_run_all`, pure algebra):
   If no horizontal white run `0^(2r+1)` occurs (`r ≥ 2`), an explicit closed-form quadratic
   potential on maximal white-run counts yields
   `3 * K * N ≤ (r + 4) * pooled x p S K N + (3 r^2 + r + 1) * K + (6 r^3 + 28 r^2 + r + 1) * N`,
   limiting floor `3 / (r + 4)` (six times the combinatorial `1 / (2r + 1)` floor).
   At `r = 2` (`NoWhiteRun x 5`), this gives the sharp limiting floor `1/2` (`bulk_lower_no_five_whites`),
   attained by the stationary checkerboard `altZ` (`altZ_attains`).
3. Sharp 2D space-time potential certificates for `0^6`-free (`12/25`) and `0^7`-free (`13/28`)
   evolutions (`bulk_lower_no_six_whites`, `bulk_lower_no_seven_whites`) with attaining orbits:
   - Avoiding `0^6`: `12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N`, sharp via the
     25-site shift-10 travelling wave `wave25Row` (`1100000100101000111110110`, temporal period `5`,
     exact density `12/25`, `wave25_attains`).
   - Avoiding `0^7`: `13 * (K * N) ≤ 28 * pooled x p S K N + 48 * K + 30 * N`, sharp via the
     `7 × 4` ether `ether7Row` (`0100000`, temporal period `4`, exact density `13/28`, `ether7_attains`).
4. Universal horizontal run ceilings and bulk density floors for every nonzero time-periodic
   Rule 30 evolution (`periodic_no_white_run`, `periodic_no_black_run`):
   - Every nonzero evolution of temporal period `P ≥ 2` avoids `0^(2P - 1)` (sharp at `P = 4`)
     and `1^(2P + 1)`; period `1` avoids `0^2`; period `5` avoids `0^6` (`periodic_five_no_six_whites`).
   - Sharp limiting bulk floors: `1/2` for `P ∈ {1, 2, 3}`, `13/28` for `P = 4`, `12/25` for `P = 5`,
     and `3 / (P + 3)` for every `P ≥ 3` (`periodic_all_bulk_lower`).
5. Settled western strips of left-bounded configurations:
   - No horizontal `0^(2P + 1)` occurs inside any settled moving-edge period-`P` western strip
     with a black moving edge (`western_strip_no_white_run`), yielding a `3 / (P + 4)` floor on
     every stationary rectangle inside the settled strip (`western_strip_rect_bulk_lower`).
   - Every doubling quartet `(d_J, d_{J+1}, d_{J+2}, d_{J+3})` has exact `50%` unweighted black
     count over every `2p`-tick period (`doubling_quartet_exact_balance`).
   - On the finite period-`P` wheel graph, the westward predecessor is unique (`wheel_west_unique`),
     so no fixed-period western strip starting from `(1^P, 1^P)` can lock into a repeating spatial
     cycle (`no_period_lock_from_left_edge`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BulkLowerDensity

set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)

/-! ### Shared counting definitions (matching `Rule30BulkStationaryDensity`) -/

def score (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => score v k + (v k).toNat

def pooled (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pooled x p S K n + score (fun j => evol x (S + n) (p + j)) K

/-- No horizontal run of `L` consecutive white cells occurs at any tick on the full line. -/
def NoWhiteRun (x : Int → Bool) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), ∃ j : Nat, j < L ∧ evol x t (i + j) = true

/-- Local version: no horizontal run of `L` consecutive white cells occurs inside `[S, S+N] × [p, p+K)`. -/
def NoWhiteRunOn (x : Int → Bool) (p : Int) (S K N : Nat) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), S ≤ t → t ≤ S + N → p ≤ i → i + (L : Int) ≤ p + (K : Int) →
    ∃ j : Nat, j < L ∧ evol x t (i + j) = true

private theorem rule_eq_xor_or (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero (x : Int → Bool) (i : Int) : evol x 0 i = x i := rfl

private theorem evol_succ (x : Int → Bool) (t : Nat) (i : Int) :
    evol x (t + 1) i = rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) := rfl

private theorem score_congr (v w : Nat → Bool) (K : Nat) (h : ∀ j < K, v j = w j) :
    score v K = score w K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [score, score, h K (Nat.lt_succ_self K), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem score_le (v : Nat → Bool) (K : Nat) : score v K ≤ K := by
  induction K with
  | zero => exact Nat.le_refl 0
  | succ K ih =>
    rw [score]
    cases v K <;> simp <;> omega

private theorem score_append (v : Nat → Bool) (A B : Nat) :
    score v (A + B) = score v A + score (fun j => v (A + j)) B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change score v (A + B) + (v (A + B)).toNat =
      score v A + (score (fun j => v (A + j)) B + (v (A + B)).toNat)
    rw [ih, Nat.add_assoc]

/-! ### Section 1: Exact 2D bulk imbalance identity -/

def is100 (row : Int → Bool) (i : Int) : Bool :=
  row (i - 1) && !row i && !row (i + 1)

def is000 (row : Int → Bool) (i : Int) : Bool :=
  !row (i - 1) && !row i && !row (i + 1)

def rowCount100 (row : Int → Bool) (p : Int) (K : Nat) : Nat :=
  score (fun j => is100 row (p + j)) K

def rowCount000 (row : Int → Bool) (p : Int) (K : Nat) : Nat :=
  score (fun j => is000 row (p + j)) K

def count100 (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count100 x p S K n + rowCount100 (evol x (S + n)) p K

def count000 (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count000 x p S K n + rowCount000 (evol x (S + n)) p K

private def spin (b : Bool) : Int := if b then 1 else -1

private theorem spin_step_eq (a b c : Bool) :
    spin (rule a b c) + spin a =
      2 * ((a && !b && !c).toNat : Int) - 2 * ((!a && !b && !c).toNat : Int) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem row_imbalance_step (x : Int → Bool) (p : Int) (t K : Nat) :
    (2 * (score (fun j => evol x (t + 1) (p + j)) K : Int) - (K : Int)) +
    (2 * (score (fun j => evol x t (p + j)) K : Int) - (K : Int)) +
    spin (evol x t (p - 1)) - spin (evol x t (p + K - 1)) =
      2 * (rowCount100 (evol x t) p K : Int) - 2 * (rowCount000 (evol x t) p K : Int) := by
  induction K with
  | zero =>
    simp [score, rowCount100, rowCount000]
  | succ K ih =>
    simp only [rowCount100, rowCount000] at ih ⊢
    simp only [score]
    have hcell := spin_step_eq (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1))
    have hev : evol x (t + 1) (p + K) =
        rule (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1)) := by
      rw [evol_succ]
    have h100 : is100 (evol x t) (p + K) =
        (evol x t (p + K - 1) && !evol x t (p + K) && !evol x t (p + K + 1)) := rfl
    have h000 : is000 (evol x t) (p + K) =
        (!evol x t (p + K - 1) && !evol x t (p + K) && !evol x t (p + K + 1)) := rfl
    have hsub : p + ↑(K + 1) - 1 = p + ↑K := by omega
    rw [hsub, hev, h100, h000]
    have hspin1 : spin (rule (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1))) =
        2 * ((rule (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1))).toNat : Int) - 1 := by
      cases rule (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1)) <;> decide
    have hspin0 : spin (evol x t (p + K)) = 2 * ((evol x t (p + K)).toNat : Int) - 1 := by
      cases evol x t (p + K) <;> decide
    omega

/-- Exact 2D telescoping imbalance bounds on every stationary `K × N` rectangle:
`|(2 B - K N) - (C100 - C000)| ≤ K + N`. -/
theorem bulk_imbalance_bounds (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) - (K : Int) - (N : Int)
      ≤ 2 * (pooled x p S K N : Int) ∧
    2 * (pooled x p S K N : Int)
      ≤ (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) + (K : Int) + (N : Int) := by
  suffices h :
      ∃ colDiff : Int, -(N : Int) ≤ colDiff ∧ colDiff ≤ (N : Int) ∧
        2 * (pooled x p S K N : Int) - (K * N : Int) +
          ((score (fun j => evol x (S + N) (p + j)) K : Int) -
           (score (fun j => evol x S (p + j)) K : Int)) + colDiff =
        (count100 x p S K N : Int) - (count000 x p S K N : Int) by
    rcases h with ⟨cd, hcdL, hcdU, heq⟩
    have hs0 : score (fun j => evol x S (p + j)) K ≤ K := score_le _ K
    have hsN : score (fun j => evol x (S + N) (p + j)) K ≤ K := score_le _ K
    omega
  induction N with
  | zero =>
    refine ⟨0, by omega, by omega, ?_⟩
    simp [pooled, count100, count000]
  | succ N ih =>
    rcases ih with ⟨cd, hcdL, hcdU, heq⟩
    have hstep := row_imbalance_step x p (S + N) K
    let stepHalf : Int := (spin (evol x (S + N) (p - 1)) - spin (evol x (S + N) (p + K - 1))) / 2
    have hhalf_mul : 2 * stepHalf = spin (evol x (S + N) (p - 1)) - spin (evol x (S + N) (p + K - 1)) := by
      dsimp only [stepHalf]
      cases evol x (S + N) (p - 1) <;> cases evol x (S + N) (p + K - 1) <;> decide
    have hhalf_bnd : -1 ≤ stepHalf ∧ stepHalf ≤ 1 := by
      dsimp only [stepHalf]
      cases evol x (S + N) (p - 1) <;> cases evol x (S + N) (p + K - 1) <;> decide
    refine ⟨cd + stepHalf, by omega, by omega, ?_⟩
    simp only [pooled, count100, count000]
    have hmul : (K : Int) * ((N + 1 : Nat) : Int) = (K : Int) * (N : Int) + (K : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    have hSN : S + (N + 1) = (S + N) + 1 := by omega
    rw [hmul, hSN]
    omega

/-! ### Section 2: Universal all-`r` bulk density lower bound via exact quadratic white-run potential -/

private def isAllFalse (row : Int → Bool) (i : Int) : Nat → Bool
  | 0 => true
  | k + 1 => !row (i + k) && isAllFalse row i k

private theorem isAllFalse_iff (row : Int → Bool) (i : Int) (k : Nat) :
    isAllFalse row i k = true ↔ ∀ j < k, row (i + j) = false := by
  induction k with
  | zero => simp [isAllFalse]
  | succ k ih =>
    simp only [isAllFalse, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hk, hprev⟩ j hj
      by_cases hjk : j = k
      · subst hjk; exact hk
      · exact hprev j (by omega)
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

private def isWhiteRunStart (row : Int → Bool) (i : Int) (k : Nat) : Bool :=
  (decide (0 < k)) && row (i - 1) && isAllFalse row i k && row (i + k)

private theorem isWhiteRunStart_iff (row : Int → Bool) (i : Int) (k : Nat) :
    isWhiteRunStart row i k = true ↔
      0 < k ∧ row (i - 1) = true ∧ (∀ j < k, row (i + j) = false) ∧ row (i + k) = true := by
  simp only [isWhiteRunStart, Bool.and_eq_true, decide_eq_true_eq, isAllFalse_iff]
  grind

/-- 1-step contraction: a maximal white run of length `k + 2` at `(t, i)` produces a maximal
white run of length `k` at `(t + 1, i + 1)`. -/
private theorem whiteRunStart_shrink (x : Int → Bool) (t : Nat) (i : Int) (k : Nat) (hk : 0 < k)
    (h : isWhiteRunStart (evol x t) i (k + 2) = true) :
    isWhiteRunStart (evol x (t + 1)) (i + 1) k = true := by
  rw [isWhiteRunStart_iff] at h ⊢
  rcases h with ⟨_, hL, hZ, hR⟩
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [show i + 1 - 1 = i by omega, evol_succ]
    have h0 := hZ 0 (by omega)
    have h1 := hZ 1 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at h0
    simp only [Int.ofNat_one] at h1
    rw [hL, h0, h1]; rfl
  · intro j hj
    rw [evol_succ]
    have ha := hZ j (by omega)
    have hb := hZ (j + 1) (by omega)
    have hc := hZ (j + 2) (by omega)
    rw [show i + 1 + ↑j - 1 = i + ↑j by omega,
        show i + 1 + ↑j + 1 = i + ↑(j + 2) by omega,
        show i + 1 + ↑j = i + ↑(j + 1) by omega, ha, hb, hc]
    rfl
  · rw [evol_succ]
    have ha := hZ k (by omega)
    have hb := hZ (k + 1) (by omega)
    rw [show i + 1 + ↑k - 1 = i + ↑k by omega,
        show i + 1 + ↑k + 1 = i + ↑(k + 2) by omega,
        show i + 1 + ↑k = i + ↑(k + 1) by omega, ha, hb, hR]
    rfl

private def runCount (row : Int → Bool) (p : Int) (K k : Nat) : Nat :=
  score (fun j => isWhiteRunStart row (p + j) k) K

private theorem runCount_shrink (x : Int → Bool) (p : Int) (t K k : Nat) (hk : 0 < k) :
    runCount (evol x t) p K (k + 2) ≤ runCount (evol x (t + 1)) p K k + 1 := by
  cases K with
  | zero => simp [runCount, score]
  | succ K =>
    have hmain : ∀ m : Nat, m ≤ K →
        score (fun j => isWhiteRunStart (evol x t) (p + ↑j) (k + 2)) m ≤
        score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) m := by
      intro m _
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        simp only [score]
        have hstep : (isWhiteRunStart (evol x t) (p + ↑m) (k + 2)).toNat ≤
            (isWhiteRunStart (evol x (t + 1)) (p + ↑(m + 1)) k).toNat := by
          cases h0 : isWhiteRunStart (evol x t) (p + ↑m) (k + 2) with
          | false => simp
          | true =>
            have h1 := whiteRunStart_shrink x t (p + ↑m) k hk h0
            rw [show p + ↑m + 1 = p + ↑(m + 1) by omega] at h1
            rw [h1]; simp
        omega
    have hshift : score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) K ≤
        score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑j) k) (K + 1) := by
      have h1 := score_append (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑j) k) 1 K
      rw [Nat.add_comm 1 K] at h1
      rw [h1]
      have hcongr : score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(1 + j)) k) K =
          score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) K := by
        apply score_congr; intro j _; rw [show p + ↑(1 + j) = p + ↑(j + 1) by omega]
      rw [hcongr]
      omega
    have hlast : (isWhiteRunStart (evol x t) (p + ↑K) (k + 2)).toNat ≤ 1 := by
      cases isWhiteRunStart (evol x t) (p + ↑K) (k + 2) <;> decide
    unfold runCount
    rw [score]
    have hle := hmain K (Nat.le_refl K)
    omega

/-- Weighted sum over run lengths `1 .. M` on a row interval `[p, p + K)`. -/
private def weightedRuns (f : Nat → Int) (row : Int → Bool) (p : Int) (K : Nat) : Nat → Int
  | 0 => 0
  | M + 1 => weightedRuns f row p K M + f (M + 1) * (runCount row p K (M + 1) : Int)

private theorem weightedRuns_congr (f g : Nat → Int) (row : Int → Bool) (p : Int) (K M : Nat)
    (h : ∀ k, 1 ≤ k → k ≤ M → f k = g k) :
    weightedRuns f row p K M = weightedRuns g row p K M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, h (M + 1) (by omega) (by omega),
      ih (fun k h1 h2 => h k h1 (by omega))]

private theorem weightedRuns_sub (f g : Nat → Int) (row : Int → Bool) (p : Int) (K M : Nat) :
    weightedRuns (fun k => f k - g k) row p K M =
      weightedRuns f row p K M - weightedRuns g row p K M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, ih]
    rw [Int.sub_mul]; omega

private theorem weightedRuns_mul (c : Int) (f : Nat → Int) (row : Int → Bool) (p : Int) (K M : Nat) :
    weightedRuns (fun k => c * f k) row p K M = c * weightedRuns f row p K M := by
  induction M with
  | zero => simp [weightedRuns]
  | succ M ih =>
    simp only [weightedRuns, ih, Int.mul_add, Int.mul_assoc]

private theorem weightedRuns_append (f : Nat → Int) (row : Int → Bool) (p : Int) (A B M : Nat) :
    weightedRuns f row p (A + B) M =
      weightedRuns f row p A M + weightedRuns f row (p + A) B M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, ih, runCount]
    rw [score_append]
    have hcongr : score (fun j => isWhiteRunStart row (p + ↑(A + j)) (M + 1)) B =
        score (fun j => isWhiteRunStart row (p + ↑A + ↑j) (M + 1)) B := by
      apply score_congr; intro j _; rw [show p + ↑(A + j) = p + ↑A + ↑j by omega]
    rw [hcongr, Int.natCast_add, Int.mul_add]
    omega

private def imbalanceWeight (k : Nat) : Int := if k ≤ 1 then 0 else (k : Int) - 3

/-- Exact white-run decomposition on any interval `[a, a + L)` bounded by black cells
`row (a - 1) = true` and `row (a + L) = true` when no white run of length `M + 1` occurs on `[a, a + L)`. -/
private theorem run_decomp_exact (row : Int → Bool) (M : Nat)
    (L : Nat) (a : Int)
    (hno : ∀ i : Int, a ≤ i → i + (M + 1 : Int) ≤ a + (L : Int) + 1 →
      ∃ j < M + 1, row (i + j) = true)
    (hL : row (a - 1) = true) (hR : row (a + L) = true) :
    ((L : Int) - (score (fun j => row (a + j)) L : Int) =
      weightedRuns (fun k => (k : Int)) row a L M) ∧
    ((rowCount000 row a L : Int) - (rowCount100 row a L : Int) =
      weightedRuns imbalanceWeight row a L M) := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    cases L with
    | zero =>
      have hz : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row a 0 U = 0 := by
        intro f U; induction U with
        | zero => rfl
        | succ m ihm => simp [weightedRuns, runCount, score, ihm]
      simp [score, rowCount000, rowCount100, hz]
    | succ L' =>
      by_cases ha : row a = true
      · have h1 := ih L' (Nat.lt_succ_self L') (a + 1)
          (fun i hi1 hi2 => hno i (by omega) (by omega))
          (by simpa using ha)
          (by simpa [show a + 1 + ↑L' = a + ↑(L' + 1) by omega] using hR)
        have hsc : score (fun j => row (a + j)) (1 + L') =
            score (fun j => row (a + j)) 1 + score (fun j => row (a + 1 + j)) L' := by
          rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have h100 : rowCount100 row a (1 + L') =
            rowCount100 row a 1 + rowCount100 row (a + 1) L' := by
          unfold rowCount100; rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have h000 : rowCount000 row a (1 + L') =
            rowCount000 row a 1 + rowCount000 row (a + 1) L' := by
          unfold rowCount000; rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have hw1 : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row a 1 U = 0 := by
          intro f U; induction U with
          | zero => rfl
          | succ m ihm =>
            simp only [weightedRuns, ihm, runCount, score, Int.ofNat_zero, Int.add_zero]
            have hfalse : isWhiteRunStart row a (m + 1) = false := by
              cases heq : isWhiteRunStart row a (m + 1) with
              | false => rfl
              | true =>
                have h0 := ((isWhiteRunStart_iff row a (m + 1)).mp heq).2.2.1 0 (by omega)
                simp only [Int.ofNat_zero, Int.add_zero] at h0
                rw [ha] at h0; cases h0
            rw [hfalse]; simp
        have ha100 : rowCount100 row a 1 = 0 := by simp [rowCount100, score, is100, ha]
        have ha000 : rowCount000 row a 1 = 0 := by simp [rowCount000, score, is000, ha]
        have ha1 : score (fun j => row (a + j)) 1 = 1 := by simp [score, ha]
        rw [show L' + 1 = 1 + L' by omega, hsc, h100, h000,
            weightedRuns_append _ row a 1 L' M, weightedRuns_append _ row a 1 L' M,
            Int.ofNat_one, hw1, hw1, ha100, ha000, ha1]
        omega
      · have haF : row a = false := Bool.eq_false_iff.mpr ha
        have hfind : ∃ k : Nat, 1 ≤ k ∧ k ≤ L' + 1 ∧ k ≤ M ∧
            (∀ j < k, row (a + j) = false) ∧ row (a + k) = true := by
          have hleast : ∀ B : Nat, (∃ j < B, row (a + j) = true) →
              ∃ k < B, (∀ j < k, row (a + j) = false) ∧ row (a + k) = true := by
            intro B
            induction B with
            | zero => rintro ⟨j, hj, _⟩; omega
            | succ B ihB =>
              intro hB
              by_cases hprev : ∃ j < B, row (a + j) = true
              · obtain ⟨k, hk, hfz, hkt⟩ := ihB hprev
                exact ⟨k, by omega, hfz, hkt⟩
              · refine ⟨B, Nat.lt_succ_self B, ?_, ?_⟩
                · intro j hj
                  cases he : row (a + j) with
                  | false => rfl
                  | true => exact False.elim (hprev ⟨j, hj, he⟩)
                · obtain ⟨j, hj, hjt⟩ := hB
                  have hjeq : j = B := by
                    by_cases hlt : j < B
                    · exact False.elim (hprev ⟨j, hlt, hjt⟩)
                    · omega
                  subst hjeq; exact hjt
          -- Find least black in `[0, min(M + 1, L' + 2))`!
          have hex : ∃ j < min (M + 1) (L' + 2), row (a + j) = true := by
            by_cases hle : M + 1 ≤ L' + 2
            · obtain ⟨j0, hj0, hjT⟩ := hno a (Int.le_refl a) (by omega)
              exact ⟨j0, by omega, hjT⟩
            · exact ⟨L' + 1, by omega, hR⟩
          obtain ⟨k, hkB, hfz, hkt⟩ := hleast (min (M + 1) (L' + 2)) hex
          have hk1 : 1 ≤ k := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [Int.ofNat_zero, Int.add_zero] at hkt; rw [haF] at hkt; cases hkt
            · omega
          exact ⟨k, hk1, by omega, by omega, hfz, hkt⟩
        obtain ⟨k, hk1, hkL, hkM, hfz, hkt⟩ := hfind
        let rem := L' + 1 - k
        have hblk : score (fun j => row (a + j)) k = 0 := by
          have haux : ∀ m ≤ k, score (fun j => row (a + j)) m = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [score, ihm (by omega), hfz m (by omega)]; rfl
          exact haux k (Nat.le_refl k)
        have hrun_k : ∀ f : Nat → Int, weightedRuns f row a k M = f k := by
          intro f
          have hcnt : ∀ m, 1 ≤ m → runCount row a k m = if m = k then 1 else 0 := by
            intro m hm1
            unfold runCount
            have h1 := score_append (fun j => isWhiteRunStart row (a + j) m) 1 (k - 1)
            rw [show 1 + (k - 1) = k by omega] at h1
            rw [h1]
            have hrest : ∀ u, u ≤ k - 1 →
                score (fun j => isWhiteRunStart row (a + ↑(1 + j)) m) u = 0 := by
              intro u hu
              induction u with
              | zero => rfl
              | succ u ihu =>
                rw [score, ihu (by omega)]
                have hfl : isWhiteRunStart row (a + ↑(1 + u)) m = false := by
                  cases he : isWhiteRunStart row (a + ↑(1 + u)) m with
                  | false => rfl
                  | true =>
                    have hprev := ((isWhiteRunStart_iff _ _ _).mp he).2.1
                    have hprevF := hfz u (by omega)
                    rw [show a + ↑(1 + u) - 1 = a + ↑u by omega, hprevF] at hprev
                    cases hprev
                rw [hfl]; rfl
            rw [hrest (k - 1) (Nat.le_refl _), Nat.add_zero]
            simp only [score, Int.ofNat_zero, Int.add_zero]
            by_cases hmk : m = k
            · subst hmk
              have ht : isWhiteRunStart row a m = true :=
                (isWhiteRunStart_iff row a m).mpr ⟨hk1, hL, hfz, hkt⟩
              rw [ht]; simp
            · have hf : isWhiteRunStart row a m = false := by
                cases he : isWhiteRunStart row a m with
                | false => rfl
                | true =>
                  rcases (isWhiteRunStart_iff row a m).mp he with ⟨_, _, hmz, hmt⟩
                  by_cases hlt : m < k
                  · have := hfz m hlt; rw [hmt] at this; cases this
                  · have := hmz k (by omega); rw [hkt] at this; cases this
              rw [hf]; simp [hmk]
          have hsum : ∀ B, B ≤ M → weightedRuns f row a k B = if k ≤ B then f k else 0 := by
            intro B hBM
            induction B with
            | zero =>
              simp only [weightedRuns, show ¬ (k ≤ 0) by omega, ite_false]
            | succ B ihB =>
              simp only [weightedRuns, ihB (by omega), hcnt (B + 1) (by omega)]
              by_cases hkB : B + 1 = k
              · subst hkB
                simp only [ite_true, show ¬ (B + 1 ≤ B) by omega, ite_false, Nat.le_refl]
                omega
              · simp only [hkB, ite_false]
                by_cases hle : k ≤ B
                · simp only [hle, show k ≤ B + 1 by omega, ite_true]; omega
                · simp only [hle, show ¬ (k ≤ B + 1) by omega, ite_false]; omega
          simp [hsum M (Nat.le_refl M), hkM]
        have h100_000_k : (rowCount000 row a k : Int) - (rowCount100 row a k : Int) = imbalanceWeight k := by
          cases k with
          | zero => omega
          | succ k1 =>
            cases k1 with
            | zero =>
              have h1t : row (a + 1) = true := by simpa using hkt
              simp [rowCount000, rowCount100, score, is000, is100, hL, haF, h1t,
                    imbalanceWeight]
            | succ k2 =>
              have h100_eq : rowCount100 row a (k2 + 2) = 1 := by
                unfold rowCount100
                rw [show k2 + 2 = 1 + (k2 + 1) by omega, score_append]
                have h0 : score (fun j => is100 row (a + j)) 1 = 1 := by
                  have hz0 := hfz 0 (by omega)
                  have hz1 := hfz 1 (by omega)
                  simp only [Int.ofNat_zero, Int.add_zero] at hz0
                  simp only [Int.ofNat_one] at hz1
                  simp [score, is100, hL, hz0, hz1]
                have hr : ∀ u ≤ k2 + 1, score (fun j => is100 row (a + ↑(1 + j))) u = 0 := by
                  intro u hu
                  induction u with
                  | zero => rfl
                  | succ u ihu =>
                    rw [score, ihu (by omega)]
                    have hpm := hfz u (by omega)
                    have hfl : is100 row (a + ↑(1 + u)) = false := by
                      unfold is100
                      rw [show a + ↑(1 + u) - 1 = a + ↑u by omega, hpm]
                      rfl
                    rw [hfl]; rfl
                rw [h0, hr (k2 + 1) (Nat.le_refl _)]
              have h000_eq : rowCount000 row a (k2 + 2) = k2 := by
                unfold rowCount000
                rw [show k2 + 2 = 1 + k2 + 1 by omega, score_append, score_append]
                have h0 : score (fun j => is000 row (a + j)) 1 = 0 := by
                  simp [score, is000, hL]
                have hm : ∀ u ≤ k2, score (fun j => is000 row (a + ↑(1 + j))) u = u := by
                  intro u hu
                  induction u with
                  | zero => rfl
                  | succ u ihu =>
                    rw [score, ihu (by omega)]
                    have ha0 := hfz u (by omega)
                    have hb0 := hfz (u + 1) (by omega)
                    have hc0 := hfz (u + 2) (by omega)
                    have ht : is000 row (a + ↑(1 + u)) = true := by
                      unfold is000
                      rw [show a + ↑(1 + u) - 1 = a + ↑u by omega,
                          show a + ↑(1 + u) + 1 = a + ↑(u + 2) by omega,
                          show a + ↑(1 + u) = a + ↑(u + 1) by omega, ha0, hb0, hc0]
                      rfl
                    rw [ht]; rfl
                have hlast : score (fun j => is000 row (a + ↑(1 + k2 + j))) 1 = 0 := by
                  have hfl : is000 row (a + ↑(1 + k2 + 0)) = false := by
                    unfold is000
                    rw [show a + ↑(1 + k2 + 0) + 1 = a + ↑(k2 + 2) by omega, hkt]
                    simp
                  rw [score, score, hfl]; rfl
                rw [h0, hm k2 (Nat.le_refl _), hlast]; omega
              rw [h100_eq, h000_eq]
              simp only [imbalanceWeight, show ¬ (k2 + 2 ≤ 1) by omega, ite_false]
              omega
        cases hrem : rem with
        | zero =>
          have hkeq : L' + 1 = k := by omega
          rw [hkeq, hblk, hrun_k, hrun_k, h100_000_k]
          omega
        | succ rem' =>
          have hsplit3 : L' + 1 = k + (1 + rem') := by omega
          have hih := ih rem' (by omega) (a + k + 1)
            (fun i hi1 hi2 => hno i (by omega) (by omega))
            (by simpa [show a + k + 1 - 1 = a + k by omega] using hkt)
            (by simpa [show a + k + 1 + ↑rem' = a + ↑(L' + 1) by omega] using hR)
          have h1b : score (fun j => row (a + ↑k + j)) 1 = 1 := by simp [score, hkt]
          have h100b : rowCount100 row (a + ↑k) 1 = 0 := by simp [rowCount100, score, is100, hkt]
          have h000b : rowCount000 row (a + ↑k) 1 = 0 := by simp [rowCount000, score, is000, hkt]
          have hwb : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row (a + ↑k) 1 U = 0 := by
            intro f U; induction U with
            | zero => rfl
            | succ m ihm =>
              simp only [weightedRuns, ihm, runCount, score, Int.ofNat_zero, Int.add_zero]
              have hfl : isWhiteRunStart row (a + ↑k) (m + 1) = false := by
                cases he : isWhiteRunStart row (a + ↑k) (m + 1) with
                | false => rfl
                | true =>
                  have h0 := ((isWhiteRunStart_iff _ _ _).mp he).2.2.1 0 (by omega)
                  simp only [Int.ofNat_zero, Int.add_zero] at h0
                  rw [hkt] at h0; cases h0
              rw [hfl]; simp
          have hsc3 : score (fun j => row (a + j)) (k + (1 + rem')) =
              score (fun j => row (a + j)) k + score (fun j => row (a + ↑k + j)) 1 +
              score (fun j => row (a + ↑k + 1 + j)) rem' := by
            rw [score_append]
            have hc1 : score (fun j => row (a + ↑(k + j))) (1 + rem') =
                score (fun j => row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have h100_3 : rowCount100 row a (k + (1 + rem')) =
              rowCount100 row a k + rowCount100 row (a + ↑k) 1 + rowCount100 row (a + ↑k + 1) rem' := by
            unfold rowCount100; rw [score_append]
            have hc1 : score (fun j => is100 row (a + ↑(k + j))) (1 + rem') =
                score (fun j => is100 row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => is100 row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => is100 row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have h000_3 : rowCount000 row a (k + (1 + rem')) =
              rowCount000 row a k + rowCount000 row (a + ↑k) 1 + rowCount000 row (a + ↑k + 1) rem' := by
            unfold rowCount000; rw [score_append]
            have hc1 : score (fun j => is000 row (a + ↑(k + j))) (1 + rem') =
                score (fun j => is000 row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => is000 row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => is000 row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have hw3 : ∀ f, weightedRuns f row a (k + (1 + rem')) M =
              weightedRuns f row a k M + weightedRuns f row (a + ↑k) 1 M +
              weightedRuns f row (a + ↑k + 1) rem' M := by
            intro f
            rw [weightedRuns_append, weightedRuns_append,
                show a + ↑k + ↑(1 : Nat) = a + ↑k + 1 by omega, ← Int.add_assoc]
          rw [hsplit3, hsc3, h100_3, h000_3, hw3, hw3,
              hblk, h1b, h100b, h000b, hwb, hwb, hrun_k, hrun_k]
          omega

/-- Exact closed-form quadratic potential `quadPot r k` for all `r ≥ 2`, `0 ≤ k ≤ 2r`:
- Even `k = 2m`: `3 * m * (r - m)`
- Odd  `k = 2m + 1`: `(r - 2) + 3 * m * (r - 1 - m)` -/
private def quadPot (r k : Nat) : Int :=
  if k = 0 then 0
  else if k % 2 = 0 then
    let m := k / 2
    3 * (m : Int) * ((r : Int) - m)
  else
    let m := (k - 1) / 2
    ((r : Int) - 2) + 3 * (m : Int) * ((r : Int) - 1 - m)

private theorem quadPot_nonneg (r k : Nat) (hr : 2 ≤ r) (hk : k ≤ 2 * r) :
    0 ≤ quadPot r k := by
  unfold quadPot
  split
  · omega
  · split
    · have h1 : (0 : Int) ≤ (k / 2 : Nat) := by omega
      have h2 : (0 : Int) ≤ (r : Int) - (k / 2 : Nat) := by omega
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
    · dsimp only
      have h1 : (0 : Int) ≤ (((k - 1) / 2 : Nat) : Int) := by omega
      have h2 : (0 : Int) ≤ (r : Int) - 1 - (((k - 1) / 2 : Nat) : Int) := by omega
      have hmul : 0 ≤ 3 * (((k - 1) / 2 : Nat) : Int) * ((r : Int) - 1 - (((k - 1) / 2 : Nat) : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
      omega

private theorem quadPot_le (r k : Nat) (hr : 2 ≤ r) (hk : k ≤ 2 * r) :
    quadPot r k ≤ 3 * (r : Int) * (r : Int) := by
  unfold quadPot
  split
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · split
    · have h1 : (k / 2 : Int) ≤ (r : Int) := by omega
      have h2 : ((r : Int) - (k / 2 : Int)) ≤ (r : Int) := by omega
      have h3 : (k / 2 : Int) * ((r : Int) - (k / 2 : Int)) ≤ (r : Int) * (r : Int) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ 3 by omega)
      grind
    · have h1 : ((k - 1) / 2 : Int) ≤ (r : Int) - 1 := by omega
      have h2 : ((r : Int) - 1 - ((k - 1) / 2 : Int)) ≤ (r : Int) - 1 := by omega
      have h3 : ((k - 1) / 2 : Int) * ((r : Int) - 1 - ((k - 1) / 2 : Int)) ≤
          ((r : Int) - 1) * ((r : Int) - 1) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have h4 : 3 * (((r : Int) - 1) * ((r : Int) - 1)) + ((r : Int) - 2) ≤
          3 * ((r : Int) * (r : Int)) := by
        have hrr : (r : Int) ≥ 2 := by omega
        have h5 : 0 ≤ 5 * (r : Int) - 1 := by omega
        grind
      have h3' := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ 3 by omega)
      grind

private theorem quadPot_diff (r k : Nat) (hk1 : 1 ≤ k) :
    quadPot r (k - 2) - quadPot r k =
      ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int) := by
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; simp [quadPot, imbalanceWeight]
  · by_cases hk_eq2 : k = 2
    · subst hk_eq2; simp [quadPot, imbalanceWeight]; omega
    · by_cases hev : k % 2 = 0
      · have hev2 : (k - 2) % 2 = 0 := by omega
        have hdiv : (k - 2) / 2 = k / 2 - 1 := by omega
        simp only [quadPot, show k ≠ 0 by omega, show k - 2 ≠ 0 by omega, hev, hev2, ite_false,
          ite_true, imbalanceWeight, show ¬ (k ≤ 1) by omega, hdiv]
        have hcast : ((k / 2 - 1 : Nat) : Int) = (k / 2 : Int) - 1 := by omega
        have hkcast : (k : Int) = 2 * (k / 2 : Int) := by omega
        rw [hcast, hkcast]
        grind
      · have hodd2 : (k - 2) % 2 ≠ 0 := by omega
        have hdiv : (k - 2 - 1) / 2 = (k - 1) / 2 - 1 := by omega
        simp only [quadPot, show k ≠ 0 by omega, show k - 2 ≠ 0 by omega, hev, hodd2, ite_false,
          imbalanceWeight, show ¬ (k ≤ 1) by omega, hdiv]
        have hcast : (((k - 1) / 2 - 1 : Nat) : Int) = ((k - 1) / 2 : Int) - 1 := by omega
        have hkcast : (k : Int) = 2 * ((k - 1) / 2 : Int) + 1 := by omega
        rw [hcast, hkcast]
        grind

private theorem quadPot_row_step (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (t K : Nat) :
    weightedRuns (fun k => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int))
      (evol x t) p K (2 * r)
      ≤ weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) -
        weightedRuns (quadPot r) (evol x t) p K (2 * r) +
        6 * (r : Int) * (r : Int) * (r : Int) := by
  rw [weightedRuns_congr _ (fun k => quadPot r (k - 2) - quadPot r k) _ _ _ _
    (fun k hk1 _ => (quadPot_diff r k hk1).symm)]
  rw [weightedRuns_sub]
  suffices h : weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (2 * r) ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) + 6 * (r : Int) * (r : Int) * (r : Int) by
    omega
  have hB : ∀ B : Nat, B ≤ 2 * r →
      weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K B ≤
        weightedRuns (quadPot r) (evol x (t + 1)) p K (B - 2) +
          ((B - 2 : Nat) : Int) * (3 * (r : Int) * (r : Int)) := by
    intro B hBM
    induction B with
    | zero => simp [weightedRuns]
    | succ B ihB =>
      cases B with
      | zero => simp [weightedRuns, quadPot]
      | succ B1 =>
        cases B1 with
        | zero => simp [weightedRuns, quadPot]
        | succ B2 =>
          have hprev := ihB (by omega)
          have hshrink : runCount (evol x t) p K (B2 + 3) ≤ runCount (evol x (t + 1)) p K (B2 + 1) + 1 :=
            runCount_shrink x p t K (B2 + 1) (by omega)
          have hqp_nn := quadPot_nonneg r (B2 + 1) hr (by omega)
          have hqp_le := quadPot_le r (B2 + 1) hr (by omega)
          have h1 : quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
              quadPot r (B2 + 1) * ((runCount (evol x (t + 1)) p K (B2 + 1) : Int) + 1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) hqp_nn
          have hmul : quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
              quadPot r (B2 + 1) * (runCount (evol x (t + 1)) p K (B2 + 1) : Int) +
              3 * (r : Int) * (r : Int) := by
            rw [Int.mul_add, Int.mul_one] at h1; omega
          have hprev' : weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (B2 + 2) ≤
              weightedRuns (quadPot r) (evol x (t + 1)) p K B2 +
                (B2 : Int) * (3 * (r : Int) * (r : Int)) := by
            simpa [show B2 + 1 + 1 - 2 = B2 by omega] using hprev
          change weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (B2 + 2) +
              quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
            weightedRuns (quadPot r) (evol x (t + 1)) p K B2 +
              quadPot r (B2 + 1) * (runCount (evol x (t + 1)) p K (B2 + 1) : Int) +
              ((B2 + 1 : Nat) : Int) * (3 * (r : Int) * (r : Int))
          have hcast : ((B2 + 1 : Nat) : Int) = (B2 : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul]
          omega
  have h2r := hB (2 * r) (Nat.le_refl _)
  have hmono : ∀ A B : Nat, A ≤ B → B ≤ 2 * r →
      weightedRuns (quadPot r) (evol x (t + 1)) p K A ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K B := by
    intro A B hAB hB2r
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; exact Int.le_refl _
    | succ B ih =>
      by_cases hA : A = B + 1
      · subst hA; exact Int.le_refl _
      · have h1 := ih (by omega) (by omega)
        simp only [weightedRuns]
        have hnn := Int.mul_nonneg (quadPot_nonneg r (B + 1) hr (by omega))
          (Int.natCast_nonneg (runCount (evol x (t + 1)) p K (B + 1)))
        omega
  have hm := hmono (2 * r - 2) (2 * r) (by omega) (Nat.le_refl _)
  have hnn : 0 ≤ 3 * (r : Int) * (r : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hbound : ((2 * r - 2 : Nat) : Int) * (3 * (r : Int) * (r : Int)) ≤
      (2 * (r : Int)) * (3 * (r : Int) * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hnn
  have h6 : (2 * (r : Int)) * (3 * (r : Int) * (r : Int)) = 6 * (r : Int) * (r : Int) * (r : Int) := by
    grind
  omega

private theorem runCount_sum_le (row : Int → Bool) (p : Int) (K M : Nat) :
    weightedRuns (fun _ => 1) row p K M ≤ (K : Int) := by
  induction K with
  | zero =>
    have hz : ∀ m, weightedRuns (fun _ => 1) row p 0 m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [weightedRuns, runCount, score, ihm]
    rw [hz]; omega
  | succ K ih =>
    have huniq : ∀ m1 m2, isWhiteRunStart row (p + K) m1 = true →
        isWhiteRunStart row (p + K) m2 = true → m1 = m2 := by
      intro m1 m2 h1 h2
      rcases (isWhiteRunStart_iff _ _ _).mp h1 with ⟨_, _, hz1, ht1⟩
      rcases (isWhiteRunStart_iff _ _ _).mp h2 with ⟨_, _, hz2, ht2⟩
      by_cases hlt : m1 < m2
      · have := hz2 m1 hlt; rw [ht1] at this; cases this
      · by_cases hgt : m2 < m1
        · have := hz1 m2 hgt; rw [ht2] at this; cases this
        · omega
    have h1 : ∀ B : Nat, weightedRuns (fun _ => 1) row (p + K) 1 B ≤ 1 := by
      intro B
      by_cases hex : ∃ m, 1 ≤ m ∧ m ≤ B ∧ isWhiteRunStart row (p + K) m = true
      · rcases hex with ⟨m0, hm01, hm0B, hm0T⟩
        have hsum : ∀ U, U ≤ B → weightedRuns (fun _ => 1) row (p + K) 1 U =
            if m0 ≤ U then 1 else 0 := by
          intro U hUB
          induction U with
          | zero => simp [weightedRuns, show ¬ (m0 ≤ 0) by omega]
          | succ U ihU =>
            simp only [weightedRuns, ihU (by omega), runCount, score, Int.ofNat_zero, Int.add_zero]
            by_cases hU : U + 1 = m0
            · subst hU
              simp [hm0T, show ¬ (U + 1 ≤ U) by omega]
            · have hf : isWhiteRunStart row (p + K) (U + 1) = false := by
                cases he : isWhiteRunStart row (p + K) (U + 1) with
                | false => rfl
                | true => exact False.elim (hU (huniq (U + 1) m0 he hm0T))
              rw [hf]
              by_cases hle : m0 ≤ U
              · simp [hle, show m0 ≤ U + 1 by omega]
              · simp [hle, show ¬ (m0 ≤ U + 1) by omega]
        simp [hsum B (Nat.le_refl B), hm0B]
      · have hsum : ∀ U, U ≤ B → weightedRuns (fun _ => 1) row (p + K) 1 U = 0 := by
          intro U hUB
          induction U with
          | zero => rfl
          | succ U ihU =>
            simp only [weightedRuns, ihU (by omega), runCount, score, Int.ofNat_zero, Int.add_zero]
            have hf : isWhiteRunStart row (p + K) (U + 1) = false := by
              cases he : isWhiteRunStart row (p + K) (U + 1) with
              | false => rfl
              | true => exact False.elim (hex ⟨U + 1, by omega, hUB, he⟩)
            rw [hf]; decide
        rw [hsum B (Nat.le_refl B)]; omega
    rw [weightedRuns_append (fun _ => 1) row p K 1 M]
    have := h1 M
    omega

private theorem quadPot_row_bounds (row : Int → Bool) (r : Nat) (hr : 2 ≤ r) (p : Int) (K : Nat) :
    0 ≤ weightedRuns (quadPot r) row p K (2 * r) ∧
    weightedRuns (quadPot r) row p K (2 * r) ≤ 3 * (r : Int) * (r : Int) * (K : Int) := by
  have haux : ∀ B ≤ 2 * r,
      0 ≤ weightedRuns (quadPot r) row p K B ∧
      weightedRuns (quadPot r) row p K B ≤
        3 * (r : Int) * (r : Int) * weightedRuns (fun _ => 1) row p K B := by
    intro B hB
    induction B with
    | zero => simp [weightedRuns]
    | succ B ih =>
      rcases ih (by omega) with ⟨h0, hU⟩
      simp only [weightedRuns]
      have hnn := quadPot_nonneg r (B + 1) hr (by omega)
      have hle := quadPot_le r (B + 1) hr (by omega)
      have hc : (0 : Int) ≤ (runCount row p K (B + 1) : Int) := Int.natCast_nonneg _
      constructor
      · have := Int.mul_nonneg hnn hc; omega
      · have hmul := Int.mul_le_mul_of_nonneg_right hle hc
        rw [Int.mul_add, Int.one_mul]; omega
  rcases haux (2 * r) (Nat.le_refl _) with ⟨h0, hU⟩
  refine ⟨h0, ?_⟩
  have hsum := runCount_sum_le row p K (2 * r)
  have hnn : 0 ≤ 3 * (r : Int) * (r : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left hsum hnn
  omega

/-- Local per-row comparison requiring `NoWhiteRun` only on `[p - 2r - 1, p + K + 2r + 1)`. -/
private theorem row_weighted_approx_local (row : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (K : Nat)
    (hno : ∀ i : Int, p - (2 * r : Int) - 1 ≤ i → i + (2 * r + 1 : Int) ≤ p + (K : Int) + (2 * r + 1 : Int) →
      ∃ j < 2 * r + 1, row (i + j) = true) :
    ((r : Int) + 1) * ((rowCount000 row p K : Int) - (rowCount100 row p K : Int)) -
    ((r : Int) - 2) * ((K : Int) - (score (fun j => row (p + j)) K : Int))
      ≤ weightedRuns (fun k => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int))
          row p K (2 * r) + 28 * (r : Int) * (r : Int) := by
  -- Find black within 2r left of p and within 2r right of p + K!
  obtain ⟨jL, hjL, hTL⟩ := hno (p - 2 * r - 1) (by omega) (by omega)
  let dL : Nat := 2 * r - jL
  have hdL : dL ≤ 2 * r := by dsimp [dL]; omega
  have hTL' : row (p - dL - 1) = true := by
    simpa [dL, show p - ↑(2 * r - jL) - 1 = p - 2 * ↑r - 1 + ↑jL by omega] using hTL
  obtain ⟨dR, hdR_lt, hTR⟩ := hno (p + K) (by omega) (by omega)
  have hdR : dR ≤ 2 * r := by omega
  let a := p - dL
  let L := dL + K + dR
  have hdec := run_decomp_exact row (2 * r) L a
    (fun i hi1 hi2 => hno i (by dsimp [a] at hi1; omega) (by dsimp [a, L] at hi2; omega))
    (by simpa [a] using hTL')
    (by rw [show a + ↑L = p + ↑K + ↑dR by dsimp [a, L]; omega]; exact hTR)
  have hscL : score (fun j => row (a + j)) L =
      score (fun j => row (a + j)) dL + score (fun j => row (p + j)) K +
      score (fun j => row (p + ↑K + j)) dR := by
    have h1 : score (fun j => row (a + j)) (dL + K + dR) =
        score (fun j => row (a + j)) (dL + K) + score (fun j => row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => row (a + j)) (dL + K) =
        score (fun j => row (a + j)) dL + score (fun j => row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h100L : rowCount100 row a L =
      rowCount100 row a dL + rowCount100 row p K + rowCount100 row (p + ↑K) dR := by
    unfold rowCount100
    have h1 : score (fun j => is100 row (a + j)) (dL + K + dR) =
        score (fun j => is100 row (a + j)) (dL + K) + score (fun j => is100 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is100 row (a + j)) (dL + K) =
        score (fun j => is100 row (a + j)) dL + score (fun j => is100 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h000L : rowCount000 row a L =
      rowCount000 row a dL + rowCount000 row p K + rowCount000 row (p + ↑K) dR := by
    unfold rowCount000
    have h1 : score (fun j => is000 row (a + j)) (dL + K + dR) =
        score (fun j => is000 row (a + j)) (dL + K) + score (fun j => is000 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is000 row (a + j)) (dL + K) =
        score (fun j => is000 row (a + j)) dL + score (fun j => is000 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr; intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  let g := fun k : Nat => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int)
  have hg_comb : ((r : Int) + 1) * ((rowCount000 row a L : Int) - (rowCount100 row a L : Int)) -
      ((r : Int) - 2) * ((L : Int) - (score (fun j => row (a + j)) L : Int)) =
      weightedRuns g row a L (2 * r) := by
    rw [hdec.1, hdec.2, ← weightedRuns_mul, ← weightedRuns_mul, ← weightedRuns_sub]
  have hwg_split : weightedRuns g row a L (2 * r) =
      weightedRuns g row a dL (2 * r) + weightedRuns g row p K (2 * r) +
      weightedRuns g row (p + ↑K) dR (2 * r) := by
    rw [show L = dL + K + dR from rfl, weightedRuns_append, weightedRuns_append]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have hg_le : ∀ k, k ≤ 2 * r → g k ≤ 3 * (r : Int) + 3 := by
    intro k hk
    dsimp only [g, imbalanceWeight]
    split
    · have h1 : ((r : Int) - 2) * (k : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega
    · have h1 : (k : Int) ≤ 2 * (r : Int) := by omega
      have h2 : 3 * (k : Int) ≤ 6 * (r : Int) := by omega
      grind
  have hwg_piece : ∀ (q : Int) (W : Nat), W ≤ 2 * r →
      weightedRuns g row q W (2 * r) ≤ (3 * (r : Int) + 3) * (2 * (r : Int)) := by
    intro q W hW
    have haux : ∀ B ≤ 2 * r, weightedRuns g row q W B ≤
        (3 * (r : Int) + 3) * weightedRuns (fun _ => 1) row q W B := by
      intro B hB
      induction B with
      | zero => simp [weightedRuns]
      | succ B ih =>
        simp only [weightedRuns]
        have h1 := ih (by omega)
        have h2 := Int.mul_le_mul_of_nonneg_right (hg_le (B + 1) (by omega))
          (Int.natCast_nonneg (runCount row q W (B + 1)))
        rw [Int.mul_add, Int.one_mul]; omega
    have hle1 := haux (2 * r) (Nat.le_refl _)
    have hsum := runCount_sum_le row q W (2 * r)
    have hmul : (3 * (r : Int) + 3) * weightedRuns (fun _ => 1) row q W (2 * r) ≤
        (3 * (r : Int) + 3) * (2 * (r : Int)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hp1 := hwg_piece a dL hdL
  have hp2 := hwg_piece (p + ↑K) dR hdR
  have hsc_dL := score_le (fun j => row (a + j)) dL
  have hsc_dR := score_le (fun j => row (p + ↑K + j)) dR
  have h100_dL : rowCount100 row a dL ≤ dL := score_le _ dL
  have h100_dR : rowCount100 row (p + ↑K) dR ≤ dR := score_le _ dR
  have h000_dL : rowCount000 row a dL ≤ dL := score_le _ dL
  have h000_dR : rowCount000 row (p + ↑K) dR ≤ dR := score_le _ dR
  have hdiff1 : ((r : Int) + 1) * ((rowCount100 row a dL : Int) - (rowCount000 row a dL : Int)) ≤
      ((r : Int) + 1) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff2 : ((r : Int) + 1) * ((rowCount100 row (p + ↑K) dR : Int) - (rowCount000 row (p + ↑K) dR : Int)) ≤
      ((r : Int) + 1) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff3 : ((r : Int) - 2) * ((dL : Int) - (score (fun j => row (a + j)) dL : Int)) ≤
      ((r : Int) - 2) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff4 : ((r : Int) - 2) * ((dR : Int) - (score (fun j => row (p + ↑K + j)) dR : Int)) ≤
      ((r : Int) - 2) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [hwg_split] at hg_comb
  rw [hscL, h100L, h000L] at hg_comb
  have hLcast : (L : Int) = (dL : Int) + (K : Int) + (dR : Int) := by omega
  rw [hLcast] at hg_comb
  have hbound_r : 2 * ((3 * (r : Int) + 3) * (2 * (r : Int))) +
      2 * (((r : Int) + 1) * (2 * (r : Int))) +
      2 * (((r : Int) - 2) * (2 * (r : Int))) ≤ 28 * (r : Int) * (r : Int) := by
    have hrr : (r : Int) ≥ 2 := by omega
    have h4 : 8 * (r : Int) * (r : Int) - 8 * (r : Int) ≥ 0 := by
      have := Int.mul_nonneg (show 0 ≤ 8 * (r : Int) by omega) (show 0 ≤ (r : Int) - 1 by omega)
      grind
    grind
  grind

/-- Local all-`r` bulk black density lower bound (`bulk_lower_no_white_run_local`):
requires no `0^(2r+1)` only on the padded rectangle `[S, S + N) × [p - 2r - 1, p + K + 2r + 1)`. -/
theorem bulk_lower_no_white_run_local (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x (p - (2 * r : Int) - 1) S (K + 4 * r + 2) N (2 * r + 1)) :
    3 * ((K * N : Nat) : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      (3 * (r : Int) * (r : Int) + (r : Int) + 1) * (K : Int) +
      (6 * (r : Int) * (r : Int) * (r : Int) + 28 * (r : Int) * (r : Int) + (r : Int) + 1) * (N : Int) := by
  have hsum : ∀ n ≤ N,
      ((r : Int) + 1) * ((count000 x p S K n : Int) - (count100 x p S K n : Int)) -
      ((r : Int) - 2) * (((K * n : Nat) : Int) - (pooled x p S K n : Int)) ≤
        weightedRuns (quadPot r) (evol x (S + n)) p K (2 * r) -
        weightedRuns (quadPot r) (evol x S) p K (2 * r) +
        (6 * (r : Int) * (r : Int) * (r : Int) + 28 * (r : Int) * (r : Int)) * (n : Int) := by
    intro n hn
    induction n with
    | zero => simp [count000, count100, pooled]
    | succ n ih =>
      have happ := row_weighted_approx_local (evol x (S + n)) r hr p K (fun i hi1 hi2 =>
        hno (S + n) i (by omega) (by omega) (by omega) (by omega))
      have hpot := quadPot_row_step x r hr p (S + n) K
      have hih := ih (by omega)
      simp only [count000, count100, pooled]
      have hmul : ((K * (n + 1) : Nat) : Int) = ((K * n : Nat) : Int) + (K : Int) := by
        rw [Nat.mul_succ]; omega
      have hSn : S + (n + 1) = (S + n) + 1 := by omega
      rw [hmul, hSn]
      grind
  have hN := hsum N (Nat.le_refl N)
  have hV0 := (quadPot_row_bounds (evol x S) r hr p K).1
  have hVN := (quadPot_row_bounds (evol x (S + N)) r hr p K).2
  have himb := (bulk_imbalance_bounds x p S K N).1
  have hmul_imb : ((r : Int) + 1) * (((K * N : Nat) : Int) - 2 * (pooled x p S K N : Int) - (K : Int) - (N : Int)) ≤
      ((r : Int) + 1) * ((count000 x p S K N : Int) - (count100 x p S K N : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  grind

/-- Universal all-`r` bulk black density lower bound (`bulk_lower_no_white_run_all`):
for every Rule 30 evolution `x : Int → Bool` and every `r ≥ 2`, if `NoWhiteRun x (2 * r + 1)`,
then on every stationary `K × N` rectangle:
`3 * K * N ≤ (r + 4) * pooled x p S K N + (3 r^2 + r + 1) * K + (6 r^3 + 28 r^2 + r + 1) * N`.
Limiting bulk black density floor: `3 / (r + 4)`. -/
theorem bulk_lower_no_white_run_all (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (hno : NoWhiteRun x (2 * r + 1)) (p : Int) (S K N : Nat) :
    3 * ((K * N : Nat) : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      (3 * (r : Int) * (r : Int) + (r : Int) + 1) * (K : Int) +
      (6 * (r : Int) * (r : Int) * (r : Int) + 28 * (r : Int) * (r : Int) + (r : Int) + 1) * (N : Int) :=
  bulk_lower_no_white_run_local x r hr p S K N (fun t i _ _ _ _ => hno t i)

/-- Sharp `1/2` bulk floor under `NoWhiteRun x 5` (`bulk_lower_no_five_whites`):
every Rule 30 evolution avoiding `0^5` satisfies `K * N ≤ 2 * pooled x p S K N + 5 * K + 55 * N`,
giving the sharp limiting bulk floor `1/2` (attained by the stationary checkerboard `altZ`). -/
theorem bulk_lower_no_five_whites (x : Int → Bool) (hno : NoWhiteRun x 5)
    (p : Int) (S K N : Nat) :
    ((K * N : Nat) : Int) ≤ 2 * (pooled x p S K N : Int) + 5 * (K : Int) + 55 * (N : Int) := by
  have h := bulk_lower_no_white_run_all x 2 (by decide) hno p S K N
  omega

/-- Stationary checkerboard `altZ p := (p % 2 == 1)` attains the sharp `1/2` floor on every `2a × N` rectangle. -/
def altZ (p : Int) : Bool := p % 2 == 1

theorem altZ_evol (t : Nat) (p : Int) : evol altZ t p = altZ p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1), rule_eq_xor_or]
    unfold altZ
    by_cases h : p % 2 = 1
    · have hm : (p - 1) % 2 = 0 := by omega
      have hp : (p + 1) % 2 = 0 := by omega
      simp [h, hm, hp]
    · have h0 : p % 2 = 0 := by omega
      have hm : (p - 1) % 2 = 1 := by omega
      have hp : (p + 1) % 2 = 1 := by omega
      simp [h0, hm, hp]

theorem altZ_no_two_whites : NoWhiteRun altZ 2 := by
  intro t i
  by_cases h : i % 2 = 1
  · exact ⟨0, by omega, by rw [altZ_evol]; simp [altZ, h]⟩
  · refine ⟨1, by omega, ?_⟩
    rw [altZ_evol]
    simp [altZ, show (i + 1) % 2 = 1 by omega]

theorem altZ_attains (p : Int) (S a N : Nat) :
    pooled altZ p S (2 * a) N = a * N := by
  have hrow : ∀ q : Int, score (fun j => altZ (q + j)) (2 * a) = a := by
    intro q
    induction a generalizing q with
    | zero => rfl
    | succ a ih =>
      rw [show 2 * (a + 1) = 2 + 2 * a by omega, score_append]
      have h2 : score (fun j => altZ (q + j)) 2 = 1 := by
        simp only [score, Int.ofNat_zero, Int.add_zero, Int.ofNat_one, altZ]
        by_cases h : q % 2 = 1
        · have h1 : (q + 1) % 2 = 0 := by omega
          simp [h, h1]
        · have h0 : q % 2 = 0 := by omega
          have h1 : (q + 1) % 2 = 1 := by omega
          simp [h0, h1]
      have htail : score (fun j => altZ (q + ↑(2 + j))) (2 * a) =
          score (fun j => altZ (q + 2 + j)) (2 * a) := by
        apply score_congr; intro j _; congr 1; omega
      rw [h2, htail, ih (q + 2)]; omega
  induction N with
  | zero => simp [pooled]
  | succ N ih =>
    simp only [pooled, ih, Nat.mul_succ]
    have hcongr : score (fun j => evol altZ (S + N) (p + j)) (2 * a) =
        score (fun j => altZ (p + j)) (2 * a) := by
      apply score_congr; intro j _; exact altZ_evol (S + N) (p + j)
    rw [hcongr, hrow p]

/-! ### Section 3: General 2D space-time potential engine and sharp `12/25` (`M=5`) & `13/28` (`M=6`) floors -/

/-- Pack `W` horizontal bits `(v 0, ..., v (W-1))` into a natural number `< 2^W`. -/
def packBits (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | w + 1 => packBits v w + (if v w then 2 ^ w else 0)

private theorem packBits_lt (v : Nat → Bool) (W : Nat) : packBits v W < 2 ^ W := by
  induction W with
  | zero => simp [packBits]
  | succ W ih =>
    rw [packBits, Nat.pow_succ]
    cases v W <;> simp <;> omega

private theorem packBits_testBit (v : Nat → Bool) (W j : Nat) :
    (packBits v W).testBit j = if j < W then v j else false := by
  induction W with
  | zero => simp [packBits]
  | succ W ih =>
    rw [packBits]
    have hlt := packBits_lt v W
    cases hv : v W with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, ih]
      by_cases hjW : j = W
      · subst hjW; simp [hv]
      · by_cases hjlt : j < W
        · simp [hjlt, show j < W + 1 by omega]
        · simp [hjlt, show ¬ (j < W + 1) by omega]
    | true =>
      simp only [ite_true]
      by_cases hjW : j = W
      · subst j
        have hdiv : (packBits v W + 2 ^ W) / 2 ^ W = 1 := by
          have hpow : 0 < 2 ^ W := Nat.two_pow_pos W
          rw [Nat.add_div_right _ hpow, Nat.div_eq_of_lt hlt]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        simp [hv]
      · by_cases hjlt : j < W
        · have hmod : (packBits v W + 2 ^ W) % 2 ^ W = packBits v W := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have htb := Nat.testBit_mod_two_pow (packBits v W + 2 ^ W) W j
          simp only [hjlt, decide_true, Bool.true_and, hmod] at htb
          rw [← htb, ih]
          simp [hjlt, show j < W + 1 by omega]
        · have hbound : packBits v W + 2 ^ W < 2 ^ j := by
            have hpow : 2 ^ (W + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ] at hpow; omega
          rw [Nat.testBit_lt_two_pow hbound]
          simp [show ¬ (j < W + 1) by omega]

/-- Interior Rule 30 step on a `W`-bit row with given boundary bits `b0` (at 0) and `bL` (at `W-1`). -/
def stepInterior (W : Nat) (r0 : Nat) (b0 bL : Bool) : Nat :=
  packBits (fun j =>
    if j = 0 then b0
    else if j + 1 = W then bL
    else rule (r0.testBit (j - 1)) (r0.testBit j) (r0.testBit (j + 1))) W

/-- Encode a `2 × (W - 1)` spatial edge `(e0, e1)` into `< 2^(W + 1)`. -/
def encodeEdge (W_edge : Nat) (e0 e1 : Nat) : Nat :=
  (e0 * 4) + (e1.testBit 0).toNat + 2 * (e1.testBit (W_edge - 1)).toNat

/-- Decidable test: does the `W`-bit integer `r` contain `L` consecutive zero bits? -/
def hasZeroRunAux (r L : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, cur =>
    let cur' := if r.testBit rem then 0 else cur + 1
    (decide (L ≤ cur')) || hasZeroRunAux r L rem cur'

def hasZeroRun (W L r : Nat) : Bool := hasZeroRunAux r L W 0

private theorem hasZeroRun_false_of_noWhiteRun (v : Nat → Bool) (W L : Nat)
    (hno : ∀ i : Nat, i + L ≤ W → ∃ j < L, v (i + j) = true) :
    hasZeroRun W L (packBits v W) = false := by
  have hinv : ∀ (rem cur : Nat), rem + cur ≤ W →
      (∀ d < cur, v (rem + d) = false) →
      hasZeroRunAux (packBits v W) L rem cur = false := by
    intro rem
    induction rem with
    | zero => intro cur _ _; rfl
    | succ rem ih =>
      intro cur hle hcur
      simp only [hasZeroRunAux, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have htb : (packBits v W).testBit rem = v rem := by
        rw [packBits_testBit]; simp [show rem < W by omega]
      rw [htb]
      cases hvr : v rem with
      | true =>
        simp only [ite_true]
        constructor
        · by_cases hL0 : L = 0
          · subst hL0
            obtain ⟨j, hj, _⟩ := hno 0 (by omega)
            omega
          · omega
        · exact ih 0 (by omega) (fun _ hd => by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hcur' : ∀ d < cur + 1, v (rem + d) = false := by
          intro d hd
          cases d with
          | zero => simpa using hvr
          | succ d =>
            rw [show rem + (d + 1) = (rem + 1) + d by omega]
            exact hcur d (by omega)
        have hltL : ¬ (L ≤ cur + 1) := by
          intro hge
          obtain ⟨j, hjL, hjT⟩ := hno rem (by omega)
          have hf := hcur' j (by omega)
          rw [hjT] at hf; cases hf
        exact ⟨hltL, ih (cur + 1) (by omega) hcur'⟩
  exact hinv W 0 (by omega) (fun _ hd => by omega)

private theorem packBits_mod_lo (v : Nat → Bool) (W : Nat) :
    packBits v (W + 1) % (2 ^ W) = packBits v W := by
  rw [packBits]
  have hlt := packBits_lt v W
  cases v W with
  | false => simp [Nat.mod_eq_of_lt hlt]
  | true => simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem packBits_div2 (v : Nat → Bool) (W : Nat) :
    packBits v (W + 1) / 2 = packBits (fun j => v (j + 1)) W := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two, packBits_testBit, packBits_testBit]
  by_cases hj : j < W
  · simp [hj, show j + 1 < W + 1 by omega]
  · simp [hj, show ¬ (j + 1 < W + 1) by omega]

private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

/-- General 2D space-time telescoping potential theorem (`physical_lower_2d`):
any checked integer pair of temporal (`vt`) and spatial (`vs`) potentials on valid `2 × W`
`0^L`-free patches proves `P * (K * N) ≤ Q * pooled x p S K N + Mt * K + Ms * N` on every
stationary `K × N` rectangle whose `(W - 1)`-padded neighborhood avoids `0^L`. -/
theorem physical_lower_2d (W L P Q Mt Ms : Nat) (hW : 2 ≤ W)
    (vt vs : Array Nat)
    (hvt_bnd : ∀ r : Fin (2 ^ W), vt[r.val]! ≤ Mt)
    (hvs_bnd : ∀ e : Fin (2 ^ (W + 1)), vs[e.val]! ≤ Ms)
    (hcheck : ∀ r0 : Fin (2 ^ W), hasZeroRun W L r0.val = false →
      ∀ b0 bL : Bool,
        let r1 := stepInterior W r0.val b0 bL
        hasZeroRun W L r1 = false →
        let mask := 2 ^ (W - 1)
        let eL := encodeEdge (W - 1) (r0.val % mask) (r1 % mask)
        let eR := encodeEdge (W - 1) (r0.val / 2) (r1 / 2)
        P + vt[r0.val]! + vs[eL]! ≤ Q * (r0.val.testBit 0).toNat + vt[r1]! + vs[eR]!)
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + W - 1) N L) :
    P * (K * N) ≤ Q * pooled x p S K N + Mt * K + Ms * N := by
  let rowEnc (t : Nat) (i : Nat) : Nat :=
    packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) W
  let edgeEnc (t : Nat) (i : Nat) : Nat :=
    encodeEdge (W - 1)
      (packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1))
      (packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1))
  have hrow_lt (t i : Nat) : rowEnc t i < 2 ^ W := packBits_lt _ W
  have hedge_lt (t i : Nat) : edgeEnc t i < 2 ^ (W + 1) := by
    unfold edgeEnc encodeEdge
    have h1 := packBits_lt (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1)
    have hpow : 2 ^ (W + 1) = 2 ^ (W - 1) * 4 := by
      have hW2 : W + 1 = (W - 1) + 2 := by omega
      rw [hW2, Nat.pow_add]
    rw [hpow]
    cases (packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1)).testBit 0 <;>
    cases (packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1)).testBit (W - 1 - 1) <;>
    (simp only [Bool.toNat_true, Bool.toNat_false]; omega)
  have hrow_step (t i : Nat) :
      rowEnc (t + 1) i =
        stepInterior W (rowEnc t i)
          (evol x (S + t + 1) (p + ↑i))
          (evol x (S + t + 1) (p + ↑i + ↑(W - 1))) := by
    apply Nat.eq_of_testBit_eq
    intro j
    unfold rowEnc stepInterior
    rw [packBits_testBit, packBits_testBit]
    by_cases hj : j < W
    · simp only [hj, ite_true]
      by_cases hj0 : j = 0
      · subst hj0; simp [Nat.add_assoc]
      · simp only [hj0, ite_false]
        by_cases hjL : j + 1 = W
        · simp only [hjL, ite_true]
          have hjm : j = W - 1 := by omega
          rw [hjm, show S + (t + 1) = S + t + 1 by omega]
        · simp only [hjL, ite_false]
          rw [packBits_testBit, packBits_testBit, packBits_testBit]
          simp only [show j - 1 < W by omega, hj, show j + 1 < W by omega, ite_true]
          rw [show S + (t + 1) = (S + t) + 1 by omega, evol_succ]
          rw [show p + ↑i + ↑j - 1 = p + ↑i + ↑(j - 1) by omega,
              show p + ↑i + ↑j + 1 = p + ↑i + ↑(j + 1) by omega]
    · simp only [hj, ite_false]
  have hrow_ok (t i : Nat) (ht : t ≤ N) (hi : i < K) :
      hasZeroRun W L (rowEnc t i) = false := by
    apply hasZeroRun_false_of_noWhiteRun
    intro m hm
    obtain ⟨j, hjL, hjT⟩ := hno (S + t) (p + ↑i + ↑m) (by omega) (by omega) (by omega) (by omega)
    rw [show p + ↑i + ↑m + ↑j = p + ↑i + ↑(m + j) by omega] at hjT
    exact ⟨j, hjL, hjT⟩
  have hcell (t i : Nat) (ht : t < N) (hi : i < K) :
      P + vt[rowEnc t i]! + vs[edgeEnc t i]! ≤
        Q * (evol x (S + t) (p + ↑i)).toNat + vt[rowEnc (t + 1) i]! + vs[edgeEnc t (i + 1)]! := by
    have hch := hcheck ⟨rowEnc t i, hrow_lt t i⟩ (hrow_ok t i (by omega) hi)
      (evol x (S + t + 1) (p + ↑i)) (evol x (S + t + 1) (p + ↑i + ↑(W - 1)))
      (by rw [← hrow_step t i]; exact hrow_ok (t + 1) i (by omega) hi)
    dsimp only at hch
    rw [← hrow_step t i] at hch
    have hbit0 : (rowEnc t i).testBit 0 = evol x (S + t) (p + ↑i) := by
      unfold rowEnc; rw [packBits_testBit]; simp [show 0 < W by omega]
    have heL : encodeEdge (W - 1) (rowEnc t i % 2 ^ (W - 1)) (rowEnc (t + 1) i % 2 ^ (W - 1)) =
        edgeEnc t i := by
      unfold rowEnc edgeEnc
      have hW1 : (W - 1) + 1 = W := by omega
      have hm0 : packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) W % 2 ^ (W - 1) =
          packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1) := by
        have h := packBits_mod_lo (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1)
        rwa [hW1] at h
      have hm1 : packBits (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) W % 2 ^ (W - 1) =
          packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1) := by
        have h := packBits_mod_lo (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) (W - 1)
        rwa [hW1] at h
      rw [hm0, hm1]
    have heR : encodeEdge (W - 1) (rowEnc t i / 2) (rowEnc (t + 1) i / 2) =
        edgeEnc t (i + 1) := by
      unfold rowEnc edgeEnc
      have hW1 : (W - 1) + 1 = W := by omega
      have hd0 : packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) W / 2 =
          packBits (fun j => evol x (S + t) (p + ↑(i + 1) + ↑j)) (W - 1) := by
        have h := packBits_div2 (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1)
        rw [hW1] at h
        rw [h]; congr 1; funext j; rw [show p + ↑i + ↑(j + 1) = p + ↑(i + 1) + ↑j by omega]
      have hd1 : packBits (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) W / 2 =
          packBits (fun j => evol x (S + t + 1) (p + ↑(i + 1) + ↑j)) (W - 1) := by
        have h := packBits_div2 (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) (W - 1)
        rw [hW1] at h
        rw [h]; congr 1; funext j
        rw [show S + (t + 1) = S + t + 1 by omega, show p + ↑i + ↑(j + 1) = p + ↑(i + 1) + ↑j by omega]
      rw [hd0, hd1]
    rw [hbit0, heL, heR] at hch
    exact hch
  let rowVt (t k : Nat) : Nat := sumNat (fun i => vt[rowEnc t i]!) k
  have hrowVt_le (t k : Nat) : rowVt t k ≤ Mt * k := by
    induction k with
    | zero => simp [rowVt, sumNat]
    | succ k ih =>
      simp only [rowVt, sumNat, Nat.mul_succ] at ih ⊢
      have hvb := hvt_bnd ⟨rowEnc t k, hrow_lt t k⟩
      dsimp only at hvb
      omega
  have hrow_sum (t : Nat) (ht : t < N) :
      P * K + rowVt t K + vs[edgeEnc t 0]! ≤
        Q * score (fun j => evol x (S + t) (p + ↑j)) K + rowVt (t + 1) K + vs[edgeEnc t K]! := by
    have haux : ∀ k ≤ K,
        P * k + rowVt t k + vs[edgeEnc t 0]! ≤
          Q * score (fun j => evol x (S + t) (p + ↑j)) k + rowVt (t + 1) k + vs[edgeEnc t k]! := by
      intro k hk
      induction k with
      | zero => simp [rowVt, sumNat, score]
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hcell t k ht (by omega)
        simp only [rowVt, sumNat, score, Nat.mul_succ, Nat.mul_add] at h1 ⊢
        omega
    exact haux K (Nat.le_refl K)
  have htot : ∀ n ≤ N,
      P * (K * n) + rowVt 0 K ≤ Q * pooled x p S K n + rowVt n K + Ms * n := by
    intro n hn
    induction n with
    | zero => simp [pooled]
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hrow_sum n (by omega)
      have hvs := hvs_bnd ⟨edgeEnc n K, hedge_lt n K⟩
      dsimp only at hvs
      simp only [pooled, Nat.mul_succ, Nat.mul_add]
      omega
  have hfinal := htot N (Nat.le_refl N)
  have hvtN := hrowVt_le N K
  omega

/-! #### Sharp `12/25` certificate for `NoWhiteRun x 6` (`M = 5`, `W = 6`) -/

private def vtM5 : Array Nat := #[
   0, 30, 24, 30, 14, 30, 26, 29, 24, 30, 19, 30, 29, 29, 30, 30,
  17, 20, 30, 30, 22, 30, 30, 30, 24, 25, 25, 30, 21, 19, 19, 30,
   0, 18, 27, 30, 10, 23, 26, 30, 24, 30, 24, 30, 26, 24, 30, 30,
  12, 20, 30, 30, 21, 30, 30, 30, 26, 26, 24, 30, 30, 28, 14, 28]

private def vsM5 : Array Nat := #[
   0, 12,  0,  8, 18, 21, 25, 21, 11, 14, 14, 14, 15, 31, 15, 31,
  18, 18,  9, 23, 23, 21, 22, 21, 12, 23, 13, 23, 23, 28, 28, 28,
   5,  0,  3,  1, 29, 29, 20, 31, 13, 20, 14, 20, 25, 31, 30, 31,
   7, 11, 12, 11, 18, 31, 18, 26, 10, 16, 14, 16,  8, 26, 23, 26,
  12, 12,  0,  0, 18, 23, 18, 23, 12, 15,  3, 17, 21, 31, 19, 31,
  12, 16, 15, 16, 18, 30, 18, 26, 15, 20, 19, 19, 13, 28, 25, 28,
   0,  0, 12, 12, 29, 29, 20, 31, 13, 19, 14, 19, 25, 31, 30, 31,
   9, 12, 14, 12, 18, 30, 18, 25, 19, 25, 23, 25,  6, 21, 21, 21]

private theorem vtM5_bnd : ∀ r : Fin 64, vtM5[r.val]! ≤ 30 := by decide +kernel
private theorem vsM5_bnd : ∀ e : Fin 128, vsM5[e.val]! ≤ 31 := by decide +kernel

private theorem certM5 : ∀ r0 : Fin 64, hasZeroRun 6 6 r0.val = false →
    ∀ b0 bL : Bool,
      let r1 := stepInterior 6 r0.val b0 bL
      hasZeroRun 6 6 r1 = false →
      let eL := encodeEdge 5 (r0.val % 32) (r1 % 32)
      let eR := encodeEdge 5 (r0.val / 2) (r1 / 2)
      12 + vtM5[r0.val]! + vsM5[eL]! ≤ 25 * (r0.val.testBit 0).toNat + vtM5[r1]! + vsM5[eR]! := by
  decide +kernel

/-- Sharp `12/25` bulk floor under `NoWhiteRunOn` for `0^6` (`bulk_lower_no_six_whites_local`). -/
theorem bulk_lower_no_six_whites_local (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 5) N 6) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N :=
  physical_lower_2d 6 6 12 25 30 31 (by decide) vtM5 vsM5 vtM5_bnd vsM5_bnd certM5 x p S K N hno

/-- Sharp `12/25` bulk floor under `NoWhiteRun x 6` (`bulk_lower_no_six_whites`). -/
theorem bulk_lower_no_six_whites (x : Int → Bool) (hno : NoWhiteRun x 6) (p : Int) (S K N : Nat) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N :=
  bulk_lower_no_six_whites_local x p S K N (fun t i _ _ _ _ => hno t i)

/-! #### Attaining `12/25` orbit: the 25-site shift-10 travelling wave `wave25Row` (`1100000100101000111110110`) -/

def wave25Bits : Nat := 0b0110111110001010010000011

def wave25Row (p : Int) : Bool := wave25Bits.testBit (p % 25).toNat

private theorem wave25_step_fin : ∀ i : Fin 25,
    rule (wave25Bits.testBit ((i.val + 24) % 25))
         (wave25Bits.testBit i.val)
         (wave25Bits.testBit ((i.val + 1) % 25)) =
      wave25Bits.testBit ((i.val + 10) % 25) := by decide +kernel

private theorem wave25_one_step (p : Int) :
    rule (wave25Row (p - 1)) (wave25Row p) (wave25Row (p + 1)) = wave25Row (p + 10) := by
  unfold wave25Row
  have hr : 0 ≤ p % 25 ∧ p % 25 < 25 :=
    ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
  let m : Fin 25 := ⟨(p % 25).toNat, by omega⟩
  have hm : (p % 25).toNat = m.val := rfl
  have hm1 : ((p - 1) % 25).toNat = (m.val + 24) % 25 := by omega
  have hp1 : ((p + 1) % 25).toNat = (m.val + 1) % 25 := by omega
  have hp10 : ((p + 10) % 25).toNat = (m.val + 10) % 25 := by omega
  rw [hm1, hm, hp1, hp10]
  exact wave25_step_fin m

theorem wave25_evol (t : Nat) (p : Int) : evol wave25Row t p = wave25Row (p + 10 * t) := by
  induction t generalizing p with
  | zero => simp [evol_zero]
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1)]
    have h1 : p - 1 + 10 * ↑t = (p + 10 * ↑t) - 1 := by omega
    have h2 : p + 1 + 10 * ↑t = (p + 10 * ↑t) + 1 := by omega
    rw [h1, h2, wave25_one_step]
    congr 1; omega

theorem wave25_period_five (t : Nat) (p : Int) :
    evol wave25Row (t + 5) p = evol wave25Row t p := by
  rw [wave25_evol, wave25_evol]
  unfold wave25Row
  have hmod : (p + 10 * ↑(t + 5)) % 25 = (p + 10 * ↑t) % 25 := by omega
  rw [hmod]

private theorem wave25_no_six_fin : ∀ i : Fin 25,
    (List.range 6).any (fun j => wave25Bits.testBit ((i.val + j) % 25)) = true := by decide +kernel

theorem wave25_no_six_whites : NoWhiteRun wave25Row 6 := by
  intro t i
  have hr : 0 ≤ (i + 10 * (t : Int)) % 25 ∧ (i + 10 * (t : Int)) % 25 < 25 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  let m : Fin 25 := ⟨((i + 10 * (t : Int)) % 25).toNat, by omega⟩
  have h := List.any_eq_true.mp (wave25_no_six_fin m)
  rcases h with ⟨j, hjmem, hjT⟩
  have hjlt : j < 6 := List.mem_range.mp hjmem
  refine ⟨j, hjlt, ?_⟩
  rw [wave25_evol]
  unfold wave25Row
  have hmod : ((i + ↑j + 10 * ↑t) % 25).toNat = (m.val + j) % 25 := by
    dsimp only [m]; omega
  rw [hmod]; exact hjT

private theorem wave25_block_sum : ∀ r : Fin 25,
    score (fun j => wave25Bits.testBit ((r.val + j) % 25)) 25 = 12 := by decide +kernel

theorem wave25_attains (p : Int) (S a N : Nat) :
    pooled wave25Row p S (25 * a) N = 12 * a * N := by
  have hrow : ∀ q : Int, score (fun j => wave25Row (q + j)) (25 * a) = 12 * a := by
    intro q
    induction a generalizing q with
    | zero => rfl
    | succ a ih =>
      rw [show 25 * (a + 1) = 25 + 25 * a by omega, score_append]
      have hr : 0 ≤ q % 25 ∧ q % 25 < 25 :=
        ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
      let m : Fin 25 := ⟨(q % 25).toNat, by omega⟩
      have h25 : score (fun j => wave25Row (q + j)) 25 = 12 := by
        rw [← wave25_block_sum m]
        apply score_congr; intro j _
        unfold wave25Row; congr 1; dsimp only [m]; omega
      have htail : score (fun j => wave25Row (q + ↑(25 + j))) (25 * a) =
          score (fun j => wave25Row (q + 25 + j)) (25 * a) := by
        apply score_congr; intro j _; congr 1; omega
      rw [h25, htail, ih (q + 25)]; omega
  induction N with
  | zero => simp [pooled]
  | succ N ih =>
    simp only [pooled, ih, Nat.mul_succ]
    have hcongr : score (fun j => evol wave25Row (S + N) (p + j)) (25 * a) =
        score (fun j => wave25Row (p + 10 * ↑(S + N) + j)) (25 * a) := by
      apply score_congr; intro j _
      rw [wave25_evol]; congr 1; omega
    rw [hcongr, hrow]

/-! #### Sharp `13/28` certificate for `NoWhiteRun x 7` (`M = 6`, `W = 7`) -/

private def vtM6 : Array Nat := #[
   0, 48, 44, 48, 14, 33, 43, 46, 30, 47, 29, 48, 33, 33, 30, 36,
  30, 43, 34, 48, 48, 37, 40, 48, 39, 39, 35, 42, 45, 33, 30, 36,
  26, 34, 41, 45, 18, 30, 43, 48, 13, 30, 29, 45, 36, 36, 25, 25,
  26, 26, 31, 48, 16, 36, 35, 48, 22, 33, 33, 48, 30, 40, 34, 37,
   0, 26, 47, 44, 13, 34, 40, 43, 30, 47, 31, 48, 33, 33, 31, 35,
  30, 43, 34, 48, 48, 40, 40, 48, 39, 39, 35, 40, 42, 38, 34, 41,
  13, 29, 41, 45, 21, 42, 43, 48, 28, 45, 23, 45, 41, 41, 25, 25,
  39, 39, 31, 48, 30, 46, 35, 48, 34, 45, 27, 48, 30, 36, 34, 37]

private def vsM6 : Array Nat := #[
   0, 19,  0, 16, 30, 27, 30, 30, 13, 16, 13, 18,  9, 30,  9, 30,
  19, 25, 22, 22, 24, 28, 24, 30,  3, 22,  0, 22,  8, 25,  8, 25,
  21,  9,  9, 15, 23, 29, 27, 29, 21, 28,  7, 28, 30, 30, 17, 30,
  16, 24, 11, 24, 27, 22, 12, 28, 16, 30, 13, 30, 17, 30, 30, 30,
  13,  5,  0,  5, 24, 29, 14, 29,  3, 19,  3, 19, 26, 30, 14, 30,
   7, 15,  2, 15, 30, 25, 15, 30, 11, 25,  8, 25, 10, 23, 23, 23,
   0,  0,  0,  0, 30, 30, 25, 25,  3, 11,  3, 11, 13, 30, 13, 30,
  15, 18, 15, 17, 16, 30, 16, 28, 27, 27, 28, 30,  0, 26, 22, 30,
  13, 13,  0,  0, 30, 30, 17, 30, 13, 23,  8, 23, 23, 30,  8, 30,
  22, 25, 22, 25, 30, 24, 18, 24, 14, 22,  0, 22, 24, 26, 11, 26,
  17, 17, 17, 17, 30, 30, 25, 25, 13, 28, 10, 28, 13, 30, 13, 30,
  19, 24, 19, 24, 13, 22,  8, 20, 25, 27, 26, 30, 13, 30, 26, 30,
   0,  0, 13, 13, 24, 29, 14, 29, 15, 22, 15, 22, 26, 30, 14, 30,
  22, 30, 17, 30, 30, 19, 15, 30, 16, 30, 13, 30, 10, 23, 23, 23,
  13, 13, 13, 13, 30, 30, 25, 25, 13, 25, 13, 25, 13, 30, 13, 30,
  27, 30, 27, 29, 16, 24, 16, 22, 23, 27, 24, 30,  0, 26, 22, 30]

private theorem vtM6_bnd : ∀ r : Fin 128, vtM6[r.val]! ≤ 48 := by decide +kernel
private theorem vsM6_bnd : ∀ e : Fin 256, vsM6[e.val]! ≤ 30 := by decide +kernel

private theorem certM6 : ∀ r0 : Fin 128, hasZeroRun 7 7 r0.val = false →
    ∀ b0 bL : Bool,
      let r1 := stepInterior 7 r0.val b0 bL
      hasZeroRun 7 7 r1 = false →
      let eL := encodeEdge 6 (r0.val % 64) (r1 % 64)
      let eR := encodeEdge 6 (r0.val / 2) (r1 / 2)
      13 + vtM6[r0.val]! + vsM6[eL]! ≤ 28 * (r0.val.testBit 0).toNat + vtM6[r1]! + vsM6[eR]! := by
  decide +kernel

/-- Sharp `13/28` bulk floor under `NoWhiteRunOn` for `0^7` (`bulk_lower_no_seven_whites_local`). -/
theorem bulk_lower_no_seven_whites_local (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 6) N 7) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 48 * K + 30 * N :=
  physical_lower_2d 7 7 13 28 48 30 (by decide) vtM6 vsM6 vtM6_bnd vsM6_bnd certM6 x p S K N hno

/-- Sharp `13/28` bulk floor under `NoWhiteRun x 7` (`bulk_lower_no_seven_whites`). -/
theorem bulk_lower_no_seven_whites (x : Int → Bool) (hno : NoWhiteRun x 7) (p : Int) (S K N : Nat) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 48 * K + 30 * N :=
  bulk_lower_no_seven_whites_local x p S K N (fun t i _ _ _ _ => hno t i)

/-! #### Attaining `13/28` orbit: the `7 × 4` Rule 30 ether `ether7Row` -/

def ether7Rows : Array Nat := #[0b0000010, 0b0000111, 0b1001001, 0b1111110]

def ether7Cell (t : Nat) (p : Int) : Bool :=
  (ether7Rows[t % 4]!).testBit (p % 7).toNat

def ether7Row (p : Int) : Bool := ether7Cell 0 p

private theorem ether7_step_fin : ∀ t : Fin 4, ∀ i : Fin 7,
    rule ((ether7Rows[t.val]!).testBit ((i.val + 6) % 7))
         ((ether7Rows[t.val]!).testBit i.val)
         ((ether7Rows[t.val]!).testBit ((i.val + 1) % 7)) =
      (ether7Rows[(t.val + 1) % 4]!).testBit i.val := by decide +kernel

theorem ether7_evol (t : Nat) (p : Int) : evol ether7Row t p = ether7Cell t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1)]
    unfold ether7Cell
    have hr : 0 ≤ p % 7 ∧ p % 7 < 7 :=
      ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
    let mt : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩
    let mp : Fin 7 := ⟨(p % 7).toNat, by omega⟩
    have hm1 : ((p - 1) % 7).toNat = (mp.val + 6) % 7 := by dsimp [mp]; omega
    have hp1 : ((p + 1) % 7).toNat = (mp.val + 1) % 7 := by dsimp [mp]; omega
    have ht1 : (t + 1) % 4 = (mt.val + 1) % 4 := by dsimp [mt]; omega
    rw [hm1, hp1, ht1]
    exact ether7_step_fin mt mp

theorem ether7_period_four (t : Nat) (p : Int) :
    evol ether7Row (t + 4) p = evol ether7Row t p := by
  rw [ether7_evol, ether7_evol]
  unfold ether7Cell
  rw [show (t + 4) % 4 = t % 4 by omega]

private theorem ether7_no_seven_fin : ∀ t : Fin 4, ∀ i : Fin 7,
    (List.range 7).any (fun j => (ether7Rows[t.val]!).testBit ((i.val + j) % 7)) = true := by
  decide +kernel

theorem ether7_no_seven_whites : NoWhiteRun ether7Row 7 := by
  intro t i
  have hr : 0 ≤ i % 7 ∧ i % 7 < 7 :=
    ⟨Int.emod_nonneg i (by decide), Int.emod_lt_of_pos i (by decide)⟩
  let mt : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩
  let mp : Fin 7 := ⟨(i % 7).toNat, by omega⟩
  have h := List.any_eq_true.mp (ether7_no_seven_fin mt mp)
  rcases h with ⟨j, hjmem, hjT⟩
  refine ⟨j, List.mem_range.mp hjmem, ?_⟩
  rw [ether7_evol]
  unfold ether7Cell
  have hmod : ((i + ↑j) % 7).toNat = (mp.val + j) % 7 := by dsimp [mp]; omega
  rw [hmod]; exact hjT

private theorem ether7_four_row_sum : ∀ s : Fin 4, ∀ r : Fin 7,
    score (fun j => (ether7Rows[s.val]!).testBit ((r.val + j) % 7)) 7 +
    score (fun j => (ether7Rows[(s.val + 1) % 4]!).testBit ((r.val + j) % 7)) 7 +
    score (fun j => (ether7Rows[(s.val + 2) % 4]!).testBit ((r.val + j) % 7)) 7 +
    score (fun j => (ether7Rows[(s.val + 3) % 4]!).testBit ((r.val + j) % 7)) 7 = 13 := by
  decide +kernel

theorem ether7_attains (p : Int) (S a b : Nat) :
    pooled ether7Row p S (7 * a) (4 * b) = 13 * a * b := by
  have hrow7 (t : Nat) (q : Int) :
      score (fun j => evol ether7Row t (q + j)) (7 * a) =
        a * score (fun j => (ether7Rows[t % 4]!).testBit (((q % 7).toNat + j) % 7)) 7 := by
    induction a generalizing q with
    | zero => simp [score]
    | succ a ih =>
      rw [show 7 * (a + 1) = 7 + 7 * a by omega, score_append]
      have hr : 0 ≤ q % 7 ∧ q % 7 < 7 :=
        ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
      have h7 : score (fun j => evol ether7Row t (q + j)) 7 =
          score (fun j => (ether7Rows[t % 4]!).testBit (((q % 7).toNat + j) % 7)) 7 := by
        apply score_congr; intro j _
        rw [ether7_evol]; unfold ether7Cell
        congr 1; omega
      have htail : score (fun j => evol ether7Row t (q + ↑(7 + j))) (7 * a) =
          score (fun j => evol ether7Row t (q + 7 + j)) (7 * a) := by
        apply score_congr; intro j _; congr 1; omega
      rw [h7, htail, ih (q + 7)]
      have hq7 : ((q + 7) % 7).toNat = (q % 7).toNat := by omega
      rw [hq7, Nat.succ_mul]; omega
  induction b with
  | zero => simp [pooled]
  | succ b ih =>
    rw [show 4 * (b + 1) = 4 * b + 1 + 1 + 1 + 1 by omega]
    simp only [pooled, ih]
    rw [hrow7, hrow7, hrow7, hrow7]
    let ms : Fin 4 := ⟨(S + 4 * b) % 4, Nat.mod_lt _ (by decide)⟩
    have hr : 0 ≤ p % 7 ∧ p % 7 < 7 :=
      ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
    let mp : Fin 7 := ⟨(p % 7).toNat, by omega⟩
    have hm0 : (S + 4 * b) % 4 = ms.val := rfl
    have hm1 : (S + (4 * b + 1)) % 4 = (ms.val + 1) % 4 := by dsimp [ms]; omega
    have hm2 : (S + (4 * b + 1 + 1)) % 4 = (ms.val + 2) % 4 := by dsimp [ms]; omega
    have hm3 : (S + (4 * b + 1 + 1 + 1)) % 4 = (ms.val + 3) % 4 := by dsimp [ms]; omega
    have hsum := ether7_four_row_sum ms mp
    have hmp : (p % 7).toNat = mp.val := rfl
    rw [hm0, hm1, hm2, hm3, hmp]
    have hfac : a * score (fun j => (ether7Rows[ms.val]!).testBit ((mp.val + j) % 7)) 7 +
        a * score (fun j => (ether7Rows[(ms.val + 1) % 4]!).testBit ((mp.val + j) % 7)) 7 +
        a * score (fun j => (ether7Rows[(ms.val + 2) % 4]!).testBit ((mp.val + j) % 7)) 7 +
        a * score (fun j => (ether7Rows[(ms.val + 3) % 4]!).testBit ((mp.val + j) % 7)) 7 =
        a * 13 := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsum]
    have hmul : 13 * a * (b + 1) = 13 * a * b + a * 13 := by grind
    omega

/-! ### Section 4: Universal horizontal run ceilings and bulk floors for nonzero time-periodic evolutions -/

/-- Exact preimage dichotomy for horizontal white runs in Rule 30:
if `evol x (t + 1)` is white on `[i, i + W)`, then `evol x t` is either white on `[i - 1, i + W + 1)`
or black on `[i - 1, i + W - 1)` (length `W`). -/
theorem white_preimage_dichotomy (x : Int → Bool) (t : Nat) (i : Int) (W : Nat)
    (hw : ∀ j : Nat, j < W → evol x (t + 1) (i + j) = false) :
    (∀ j : Nat, j < W + 2 → evol x t (i - 1 + j) = false) ∨
    (∀ j : Nat, j < W → evol x t (i - 1 + j) = true) := by
  by_cases h00 : ∃ k : Nat, k < W + 1 ∧ evol x t (i - 1 + k) = false ∧ evol x t (i + k) = false
  · left
    rcases h00 with ⟨k, hk, h1, h2⟩
    have hright : ∀ d : Nat, k + d + 1 < W + 2 →
        evol x t (i - 1 + ↑(k + d)) = false ∧ evol x t (i - 1 + ↑(k + d + 1)) = false := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · rw [show i - 1 + ↑(k + 0) = i - 1 + ↑k by omega]; exact h1
        · rw [show i - 1 + ↑(k + 0 + 1) = i + ↑k by omega]; exact h2
      | succ d ih =>
        intro hd
        obtain ⟨hr0, hr1⟩ := ih (by omega)
        have hev := hw (k + d) (by omega)
        rw [evol_succ] at hev
        have hprev0 : evol x t (i + ↑(k + d) - 1) = false := by
          rw [show i + ↑(k + d) - 1 = i - 1 + ↑(k + d) by omega]; exact hr0
        have hprev1 : evol x t (i + ↑(k + d)) = false := by
          rw [show i + ↑(k + d) = i - 1 + ↑(k + d + 1) by omega]; exact hr1
        rw [hprev0, hprev1, rule_eq_xor_or] at hev
        have hr2 : evol x t (i + ↑(k + d) + 1) = false := by
          cases hc : evol x t (i + ↑(k + d) + 1) with
          | false => rfl
          | true => rw [hc] at hev; simp at hev
        refine ⟨?_, ?_⟩
        · rw [show i - 1 + ↑(k + (d + 1)) = i - 1 + ↑(k + d + 1) by omega]; exact hr1
        · rw [show i - 1 + ↑(k + (d + 1) + 1) = i + ↑(k + d) + 1 by omega]; exact hr2
    have hleft : ∀ d : Nat, d ≤ k →
        evol x t (i - 1 + ↑(k - d)) = false ∧ evol x t (i - 1 + ↑(k - d + 1)) = false := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨?_, ?_⟩
        · rw [show i - 1 + ↑(k - 0) = i - 1 + ↑k by omega]; exact h1
        · rw [show i - 1 + ↑(k - 0 + 1) = i + ↑k by omega]; exact h2
      | succ d ih =>
        intro hd
        obtain ⟨hl0, hl1⟩ := ih (by omega)
        have hev := hw (k - d - 1) (by omega)
        rw [evol_succ] at hev
        have hm0 : evol x t (i + ↑(k - d - 1)) = false := by
          rw [show i + ↑(k - d - 1) = i - 1 + ↑(k - d) by omega]; exact hl0
        have hm1 : evol x t (i + ↑(k - d - 1) + 1) = false := by
          rw [show i + ↑(k - d - 1) + 1 = i - 1 + ↑(k - d + 1) by omega]; exact hl1
        rw [hm0, hm1, rule_eq_xor_or] at hev
        have hnew : evol x t (i + ↑(k - d - 1) - 1) = false := by
          cases ha : evol x t (i + ↑(k - d - 1) - 1) with
          | false => rfl
          | true => rw [ha] at hev; simp at hev
        refine ⟨?_, ?_⟩
        · rw [show i - 1 + ↑(k - (d + 1)) = i + ↑(k - d - 1) - 1 by omega]; exact hnew
        · rw [show i - 1 + ↑(k - (d + 1) + 1) = i - 1 + ↑(k - d) by omega]; exact hl0
    intro j hj
    by_cases hjk : j ≤ k
    · have := (hleft (k - j) (by omega)).1
      simpa [show k - (k - j) = j by omega] using this
    · have := (hright (j - k - 1) (by omega)).2
      simpa [show k + (j - k - 1) + 1 = j by omega] using this
  · right
    intro j hj
    cases hjv : evol x t (i - 1 + j) with
    | true => rfl
    | false =>
      have hj1 : evol x t (i + j) = true := by
        cases h1 : evol x t (i + j) with
        | true => rfl
        | false => exact False.elim (h00 ⟨j, by omega, hjv, h1⟩)
      have hev := hw j hj
      rw [evol_succ] at hev
      rw [show i + ↑j - 1 = i - 1 + ↑j by omega, hjv, hj1, rule_eq_xor_or] at hev
      simp at hev

/-- Forward contraction of a horizontal white run of length `W`: after `s` ticks (`2s ≤ W`),
the central subinterval `[i + s, i + W - s)` remains all-white. -/
theorem white_run_shrink_iter (x : Int → Bool) (t : Nat) (i : Int) (W s : Nat)
    (hw : ∀ j : Nat, j < W → evol x t (i + j) = false) :
    ∀ j : Nat, j + 2 * s < W → evol x (t + s) (i + s + j) = false := by
  induction s generalizing t i W with
  | zero =>
    intro j hj; simpa using hw j (by omega)
  | succ s ih =>
    intro j hj
    have h1 : ∀ u : Nat, u + 2 < W → evol x (t + 1) (i + 1 + u) = false := by
      intro u hu
      rw [evol_succ]
      have ha := hw u (by omega)
      have hb := hw (u + 1) (by omega)
      have hc := hw (u + 2) (by omega)
      rw [show i + 1 + ↑u - 1 = i + ↑u by omega,
          show i + 1 + ↑u + 1 = i + ↑(u + 2) by omega,
          show i + 1 + ↑u = i + ↑(u + 1) by omega, ha, hb, hc]
      rfl
    have hrec := ih (t + 1) (i + 1) (W - 2) (fun u hu => h1 u (by omega)) j (by omega)
    simpa [show t + 1 + s = t + (s + 1) by omega, show i + 1 + ↑s + ↑j = i + ↑(s + 1) + ↑j by omega]
      using hrec

private theorem evol_periodic_mul (x : Int → Bool) (P : Nat)
    (hper : ∀ t i, evol x (t + P) i = evol x t i) (k t : Nat) (i : Int) :
    evol x (t + k * P) i = evol x t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

private theorem evol_all_false_preserved (x : Int → Bool) (t : Nat)
    (h : ∀ i, evol x t i = false) (d : Nat) (i : Int) : evol x (t + d) i = false := by
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    rw [Nat.add_succ, evol_succ, ih (i - 1), ih i, ih (i + 1)]; rfl

/-- Universal `2P - 1` white-run ceiling (`periodic_no_white_run`):
every nonzero Rule 30 evolution of temporal period `P ≥ 2` avoids `0^(2P - 1)` everywhere
(sharp at `P = 4` via `ether7Row`). -/
theorem periodic_no_white_run (x : Int → Bool) (P : Nat) (hP : 2 ≤ P)
    (hper : ∀ t i, evol x (t + P) i = evol x t i) (hnz : ∃ i, x i = true) :
    NoWhiteRun x (2 * P - 1) := by
  -- Step 1: A white run of length W ≥ 2P - 1 can never be born from 1^W!
  have hno_birth : ∀ (t : Nat) (a : Int) (W : Nat), 2 * P - 1 ≤ W →
      (∀ j < W, evol x (t + 1) (a + j) = false) →
      ¬ (∀ j < W, evol x t (a - 1 + j) = true) := by
    intro t a W hW hw hblk
    have hsh := white_run_shrink_iter x (t + 1) a W (P - 1) hw 0 (by omega)
    have hpos : evol x (t + P) (a + ↑(P - 1)) = false := by
      simpa [show t + 1 + (P - 1) = t + P by omega, Int.ofNat_zero, Int.add_zero] using hsh
    have htrue := hblk P (by omega)
    have heq : a - 1 + ↑P = a + ↑(P - 1) := by omega
    rw [heq, ← hper t (a + ↑(P - 1)), hpos] at htrue
    cases htrue
  -- Step 2: Hence every white run of length W ≥ 2P - 1 expands by 2 at every backward step!
  have hback : ∀ (t : Nat) (a : Int) (W : Nat), 2 * P - 1 ≤ W →
      (∀ j < W, evol x (t + 1) (a + j) = false) →
      (∀ j < W + 2, evol x t (a - 1 + j) = false) := by
    intro t a W hW hw
    rcases white_preimage_dichotomy x t a W hw with h0 | h1
    · exact h0
    · exact False.elim (hno_birth t a W hW hw h1)
  -- Step 3: Iterating P steps back expands [a, a + W) at tick t + P to [a - P, a + W + P) at tick t!
  have hback_iter : ∀ (s t : Nat) (a : Int) (W : Nat), 2 * P - 1 ≤ W →
      (∀ j < W, evol x (t + s) (a + j) = false) →
      (∀ j < W + 2 * s, evol x t (a - s + j) = false) := by
    intro s
    induction s with
    | zero => intro t a W _ hw j hj; simpa using hw j hj
    | succ s ih =>
      intro t a W hW hw
      have h1 := hback (t + s) a W hW (fun j hj => by rw [Nat.add_assoc]; exact hw j hj)
      have h2 := ih t (a - 1) (W + 2) (by omega) h1
      intro j hj
      rw [show a - ↑(s + 1) + ↑j = a - 1 - ↑s + ↑j by omega]
      exact h2 j (by omega)
  -- Step 4: By contradiction, any `0^(2P - 1)` at `(t, i)` expands by `P` on both sides forever!
  intro t i
  apply Classical.byContradiction
  intro hall
  have hw0 : ∀ j : Nat, j < 2 * P - 1 → evol x t (i + j) = false := by
    intro j hj
    cases hv : evol x t (i + j) with
    | false => rfl
    | true => exact False.elim (hall ⟨j, hj, hv⟩)
  have hexpand : ∀ m : Nat, ∀ j : Nat, j < (2 * P - 1) + 2 * m * P →
      evol x t (i - ↑(m * P) + j) = false := by
    intro m
    induction m with
    | zero => intro j hj; simpa using hw0 j (by omega)
    | succ m ih =>
      have hstep := hback_iter P t (i - ↑(m * P)) ((2 * P - 1) + 2 * m * P) (by omega)
        (fun j hj => by rw [hper]; exact ih j hj)
      intro j hj
      have hsub : i - ↑(m * P) - ↑P + ↑j = i - ↑((m + 1) * P) + ↑j := by
        rw [Nat.succ_mul]; omega
      have hlen : 2 * P - 1 + 2 * (m + 1) * P = 2 * P - 1 + 2 * m * P + 2 * P := by grind
      rw [← hsub]
      exact hstep j (by omega)
  have hallF : ∀ q : Int, evol x t q = false := by
    intro q
    let m : Nat := (i - q).natAbs + (q - i).natAbs + 1
    have hmP : m ≤ m * P := Nat.le_mul_of_pos_right m (by omega)
    have hmi : i - ↑(m * P) ≤ q := by
      have hm_ge : (i - q).natAbs ≤ m := by dsimp [m]; omega
      omega
    have hm2 : q < i - ↑(m * P) + ↑((2 * P - 1) + 2 * m * P) := by
      have hm_ge : (q - i).natAbs ≤ m := by dsimp [m]; omega
      have h2 : 2 * m * P = 2 * (m * P) := by grind
      omega
    let j : Nat := (q - (i - ↑(m * P))).toNat
    have hj : j < (2 * P - 1) + 2 * m * P := by dsimp [j]; omega
    have hq := hexpand m j hj
    rw [show i - ↑(m * P) + ↑j = q by dsimp [j]; omega] at hq
    exact hq
  rcases hnz with ⟨i0, hi0⟩
  have hlater := evol_all_false_preserved x t hallF ((t + 1) * P - t) i0
  have hmul : t + ((t + 1) * P - t) = 0 + (t + 1) * P := by
    have : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right (t + 1) (by omega)
    omega
  rw [hmul, evol_periodic_mul x P hper (t + 1) 0 i0, evol_zero, hi0] at hlater
  cases hlater

/-- Period-1 white-run ceiling (`periodic_no_white_run_one`):
every nonzero stationary (`P = 1`) Rule 30 evolution avoids `0^2`. -/
theorem periodic_no_white_run_one (x : Int → Bool)
    (hper : ∀ t i, evol x (t + 1) i = evol x t i) (hnz : ∃ i, x i = true) :
    NoWhiteRun x 2 := by
  have hback : ∀ (t : Nat) (a : Int) (W : Nat), 2 ≤ W →
      (∀ j < W, evol x t (a + j) = false) →
      (∀ j < W + 2, evol x t (a - 1 + j) = false) := by
    intro t a W hW hw
    have hw1 : ∀ j < W, evol x (t + 1) (a + j) = false := by
      intro j hj; rw [hper]; exact hw j hj
    rcases white_preimage_dichotomy x t a W hw1 with h0 | h1
    · exact h0
    · have ht1 := h1 1 (by omega)
      have hf0 := hw 0 (by omega)
      simp only [Int.ofNat_one, Int.ofNat_zero, Int.add_zero] at ht1 hf0
      rw [show a - 1 + 1 = a by omega, hf0] at ht1
      cases ht1
  intro t i
  apply Classical.byContradiction
  intro hall
  have hw0 : ∀ j : Nat, j < 2 → evol x t (i + j) = false := by
    intro j hj
    cases hv : evol x t (i + j) with
    | false => rfl
    | true => exact False.elim (hall ⟨j, hj, hv⟩)
  have hexpand : ∀ m : Nat, ∀ j : Nat, j < 2 + 2 * m → evol x t (i - m + j) = false := by
    intro m
    induction m with
    | zero => intro j hj; simpa using hw0 j (by omega)
    | succ m ih =>
      have hstep := hback t (i - m) (2 + 2 * m) (by omega) ih
      intro j hj
      rw [show i - ↑(m + 1) + ↑j = i - ↑m - 1 + ↑j by omega]
      exact hstep j (by omega)
  have hallF : ∀ q : Int, evol x t q = false := by
    intro q
    let m : Nat := (i - q).natAbs + (q - i).natAbs + 1
    let j : Nat := (q - (i - ↑m)).toNat
    have hq := hexpand m j (by dsimp [j, m]; omega)
    rw [show i - ↑m + ↑j = q by dsimp [j, m]; omega] at hq
    exact hq
  rcases hnz with ⟨i0, hi0⟩
  have h1 := hallF i0
  have h0 : evol x t i0 = x i0 := by
    have := evol_periodic_mul x 1 hper t 0 i0
    simpa [evol_zero] using this
  rw [h0, hi0] at h1; cases h1

/-- Universal `2P + 1` black-run ceiling (`periodic_no_black_run`):
no row of any time-periodic Rule 30 evolution of period `P ≥ 1` contains `1^(2P + 1)`. -/
theorem periodic_no_black_run (x : Int → Bool) (P : Nat) (hP : 1 ≤ P)
    (hper : ∀ t i, evol x (t + P) i = evol x t i) (t : Nat) (i : Int) :
    ∃ j < 2 * P + 1, evol x t (i + j) = false := by
  apply Classical.byContradiction
  intro hall
  have h1 : ∀ j < 2 * P + 1, evol x t (i + j) = true := by
    intro j hj
    cases hv : evol x t (i + j) with
    | true => rfl
    | false => exact False.elim (hall ⟨j, hj, hv⟩)
  have hw1 : ∀ j < 2 * P - 1, evol x (t + 1) (i + 1 + j) = false := by
    intro j hj
    rw [evol_succ]
    have ha := h1 j (by omega)
    have hb := h1 (j + 1) (by omega)
    have hc := h1 (j + 2) (by omega)
    rw [show i + 1 + ↑j - 1 = i + ↑j by omega,
        show i + 1 + ↑j + 1 = i + ↑(j + 2) by omega,
        show i + 1 + ↑j = i + ↑(j + 1) by omega, ha, hb, hc]
    rfl
  have hsh := white_run_shrink_iter x (t + 1) (i + 1) (2 * P - 1) (P - 1) hw1 0 (by omega)
  have hf : evol x (t + P) (i + ↑P) = false := by
    rw [show t + 1 + (P - 1) = t + P by omega,
        show i + 1 + ↑(P - 1) + ↑(0 : Nat) = i + ↑P by omega] at hsh
    exact hsh
  have ht := h1 P (by omega)
  rw [hper] at hf
  rw [hf] at ht; cases ht

/-! #### Exact 1024-case westward exclusion of `0^6` for temporal period `P = 5` -/

private def westStep5 (c0 c1 : Nat) : Nat :=
  let rot := (c0 / 2) + (c0 % 2) * 16
  rot ^^^ (c0 ||| c1)

private def checkWest5 (c0 c1 : Nat) : Bool :=
  let a1 := westStep5 c0 c1
  let a2 := westStep5 a1 c0
  let a3 := westStep5 a2 a1
  let a4 := westStep5 a3 a2
  let a5 := westStep5 a4 a3
  let a6 := westStep5 a5 a4
  let a7 := westStep5 a6 a5
  let a8 := westStep5 a7 a6
  a8.testBit 0 && !a7.testBit 0 && !a6.testBit 0 && !a5.testBit 0 &&
  !a4.testBit 0 && !a3.testBit 0 && !a2.testBit 0

private theorem west5_no_1_000000 : ∀ c0 c1 : Fin 32, checkWest5 c0.val c1.val = false := by
  decide +kernel

private def col5 (x : Int → Bool) (t : Nat) (i : Int) : Nat :=
  packBits (fun r => evol x (t + r) i) 5

private theorem col5_west_step (x : Int → Bool)
    (hper : ∀ s q, evol x (s + 5) q = evol x s q) (t : Nat) (i : Int) :
    col5 x t (i - 1) = westStep5 (col5 x t i) (col5 x t (i + 1)) := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold col5 westStep5
  have hlt0 : packBits (fun u => evol x (t + u) i) 5 < 32 := packBits_lt _ 5
  have hlt1 : packBits (fun u => evol x (t + u) (i + 1)) 5 < 32 := packBits_lt _ 5
  have hrot_lt : (packBits (fun u => evol x (t + u) i) 5 / 2) +
      (packBits (fun u => evol x (t + u) i) 5 % 2) * 16 < 32 := by omega
  by_cases hr : r < 5
  · dsimp only
    rw [packBits_testBit, Nat.testBit_xor, Nat.testBit_or, packBits_testBit, packBits_testBit]
    simp only [hr, ite_true]
    have hrot_bit : ((packBits (fun u => evol x (t + u) i) 5 / 2) +
        (packBits (fun u => evol x (t + u) i) 5 % 2) * 16).testBit r =
        evol x (t + r + 1) i := by
      have hdiv : ∀ k < 4, ((packBits (fun u => evol x (t + u) i) 5 / 2) +
          (packBits (fun u => evol x (t + u) i) 5 % 2) * 16).testBit k =
          (packBits (fun u => evol x (t + u) i) 5).testBit (k + 1) := by
        intro k hk
        have hlt16 : packBits (fun u => evol x (t + u) i) 5 / 2 < 16 := by omega
        have hmod := Nat.testBit_mod_two_pow
          ((packBits (fun u => evol x (t + u) i) 5 / 2) +
           (packBits (fun u => evol x (t + u) i) 5 % 2) * 16) 4 k
        simp only [hk, decide_true, Bool.true_and] at hmod
        have hm16 : ((packBits (fun u => evol x (t + u) i) 5 / 2) +
            (packBits (fun u => evol x (t + u) i) 5 % 2) * 16) % 16 =
            packBits (fun u => evol x (t + u) i) 5 / 2 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt16]
        rw [show (2 ^ 4 : Nat) = 16 by decide, hm16] at hmod
        rw [← hmod, Nat.testBit_div_two]
      by_cases hr4 : r < 4
      · rw [hdiv r hr4, packBits_testBit]; simp [show r + 1 < 5 by omega, Nat.add_assoc]
      · have hreq : r = 4 := by omega
        subst hreq
        have hlt16 : packBits (fun u => evol x (t + u) i) 5 / 2 < 16 := by omega
        have hbit4 : ∀ a b : Nat, a < 16 → b < 2 → (a + b * 16).testBit 4 = (b == 1) := by
          intro a b ha hb
          have hdiv16 : (a + b * 16) / 16 = b := by omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 by decide, hdiv16]
          have h01 : b = 0 ∨ b = 1 := by omega
          rcases h01 with rfl | rfl <;> decide
        rw [hbit4 _ _ hlt16 (Nat.mod_lt _ (by decide))]
        have hmod2 : (packBits (fun u => evol x (t + u) i) 5 % 2 == 1) =
            (packBits (fun u => evol x (t + u) i) 5).testBit 0 := by
          rw [Nat.testBit_zero]; rfl
        rw [hmod2, packBits_testBit]; simp only [show (0 : Nat) < 5 by decide, ite_true, Nat.add_zero]
        have h5 : evol x (t + 4 + 1) i = evol x t i := by
          rw [show t + 4 + 1 = t + 5 by omega, hper]
        exact h5.symm
    rw [hrot_bit, evol_succ, rule_eq_xor_or]
    cases evol x (t + r) (i - 1) <;> cases evol x (t + r) i <;> cases evol x (t + r) (i + 1) <;> rfl
  · dsimp only
    rw [packBits_testBit, Nat.testBit_xor, Nat.testBit_or]
    simp only [hr, ite_false]
    have hpow : 32 ≤ 2 ^ r := by
      change 2 ^ 5 ≤ 2 ^ r
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt_rot : (packBits (fun u => evol x (t + u) i) 5 / 2) +
        (packBits (fun u => evol x (t + u) i) 5 % 2) * 16 < 2 ^ r := Nat.lt_of_lt_of_le hrot_lt hpow
    have hlt_0 : packBits (fun u => evol x (t + u) i) 5 < 2 ^ r := Nat.lt_of_lt_of_le hlt0 hpow
    have hlt_1 : packBits (fun u => evol x (t + u) (i + 1)) 5 < 2 ^ r := Nat.lt_of_lt_of_le hlt1 hpow
    rw [Nat.testBit_lt_two_pow hlt_rot, Nat.testBit_lt_two_pow hlt_0,
        Nat.testBit_lt_two_pow hlt_1]
    rfl

/-- Period-5 exact white-run ceiling (`periodic_five_no_six_whites`):
every nonzero Rule 30 evolution of temporal period `5` avoids `0^6` everywhere (sharp via `wave25Row`). -/
theorem periodic_five_no_six_whites (x : Int → Bool)
    (hper : ∀ t i, evol x (t + 5) i = evol x t i) (hnz : ∃ i, x i = true) :
    NoWhiteRun x 6 := by
  have hno9 := periodic_no_white_run x 5 (by decide) hper hnz
  intro t i
  apply Classical.byContradiction
  intro hall
  have hw6 : ∀ j : Nat, j < 6 → evol x t (i + j) = false := by
    intro j hj
    cases hv : evol x t (i + j) with
    | false => rfl
    | true => exact False.elim (hall ⟨j, hj, hv⟩)
  -- Find a black cell within 9 sites to the left of i + 1, so we get `1 0^6` starting at some i0 ≤ i!
  have hfind : ∃ i0 : Int, evol x t (i0 - 1) = true ∧ ∀ j : Nat, j < 6 → evol x t (i0 + j) = false := by
    obtain ⟨j0, hj0, hT⟩ := hno9 t (i - 9)
    -- Strong induction / search for rightmost true in [i - 9, i - 1]!
    have hrm : ∀ d : Nat, d ≤ 9 → (∃ u : Nat, u < d ∧ evol x t (i - 1 - u) = true) →
        ∃ u : Nat, u < d ∧ evol x t (i - 1 - u) = true ∧ ∀ v : Nat, v < u → evol x t (i - 1 - v) = false := by
      intro d
      induction d with
      | zero => rintro _ ⟨u, hu, _⟩; omega
      | succ d ih =>
        intro hd hex
        by_cases hprev : ∃ u : Nat, u < d ∧ evol x t (i - 1 - u) = true
        · obtain ⟨u, hu, hT', hF'⟩ := ih (by omega) hprev
          exact ⟨u, by omega, hT', hF'⟩
        · refine ⟨d, Nat.lt_succ_self d, ?_, ?_⟩
          · obtain ⟨u, hu, huT⟩ := hex
            have : u = d := by
              by_cases hlt : u < d
              · exact False.elim (hprev ⟨u, hlt, huT⟩)
              · omega
            subst this; exact huT
          · intro v hv
            cases hvv : evol x t (i - 1 - v) with
            | false => rfl
            | true => exact False.elim (hprev ⟨v, hv, hvv⟩)
    have hex9 : ∃ u : Nat, u < 9 ∧ evol x t (i - 1 - u) = true :=
      ⟨8 - j0, by omega, by rw [show i - 1 - ↑(8 - j0) = i - 9 + ↑j0 by omega]; exact hT⟩
    obtain ⟨u, hu9, huT, huF⟩ := hrm 9 (Nat.le_refl 9) hex9
    refine ⟨i - u, by rw [show i - ↑u - 1 = i - 1 - ↑u by omega]; exact huT, ?_⟩
    intro j hj
    by_cases hju : j < u
    · have hf := huF (u - 1 - j) (by omega)
      rw [show i - ↑u + ↑j = i - 1 - ↑(u - 1 - j) by omega]
      exact hf
    · have hf := hw6 (j - u) (by omega)
      rw [show i - ↑u + ↑j = i + ↑(j - u) by omega]
      exact hf
  rcases hfind with ⟨i0, hT, hZ⟩
  let c0 : Fin 32 := ⟨col5 x t (i0 + 7), packBits_lt _ 5⟩
  let c1 : Fin 32 := ⟨col5 x t (i0 + 8), packBits_lt _ 5⟩
  have hbad := west5_no_1_000000 c0 c1
  have hs1 : westStep5 c0.val c1.val = col5 x t (i0 + 6) := by
    simpa [c0, c1, show i0 + 7 - 1 = i0 + 6 by omega, show i0 + 7 + 1 = i0 + 8 by omega]
      using (col5_west_step x hper t (i0 + 7)).symm
  have hs2 : westStep5 (col5 x t (i0 + 6)) c0.val = col5 x t (i0 + 5) := by
    simpa [c0, show i0 + 6 - 1 = i0 + 5 by omega, show i0 + 6 + 1 = i0 + 7 by omega]
      using (col5_west_step x hper t (i0 + 6)).symm
  have hs3 : westStep5 (col5 x t (i0 + 5)) (col5 x t (i0 + 6)) = col5 x t (i0 + 4) := by
    simpa [show i0 + 5 - 1 = i0 + 4 by omega, show i0 + 5 + 1 = i0 + 6 by omega]
      using (col5_west_step x hper t (i0 + 5)).symm
  have hs4 : westStep5 (col5 x t (i0 + 4)) (col5 x t (i0 + 5)) = col5 x t (i0 + 3) := by
    simpa [show i0 + 4 - 1 = i0 + 3 by omega, show i0 + 4 + 1 = i0 + 5 by omega]
      using (col5_west_step x hper t (i0 + 4)).symm
  have hs5 : westStep5 (col5 x t (i0 + 3)) (col5 x t (i0 + 4)) = col5 x t (i0 + 2) := by
    simpa [show i0 + 3 - 1 = i0 + 2 by omega, show i0 + 3 + 1 = i0 + 4 by omega]
      using (col5_west_step x hper t (i0 + 3)).symm
  have hs6 : westStep5 (col5 x t (i0 + 2)) (col5 x t (i0 + 3)) = col5 x t (i0 + 1) := by
    simpa [show i0 + 2 - 1 = i0 + 1 by omega, show i0 + 2 + 1 = i0 + 3 by omega]
      using (col5_west_step x hper t (i0 + 2)).symm
  have hs7 : westStep5 (col5 x t (i0 + 1)) (col5 x t (i0 + 2)) = col5 x t i0 := by
    simpa [show i0 + 1 - 1 = i0 by omega, show i0 + 1 + 1 = i0 + 2 by omega]
      using (col5_west_step x hper t (i0 + 1)).symm
  have hs8 : westStep5 (col5 x t i0) (col5 x t (i0 + 1)) = col5 x t (i0 - 1) :=
    (col5_west_step x hper t i0).symm
  unfold checkWest5 at hbad
  dsimp only at hbad
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8] at hbad
  have hbit : ∀ q : Int, (col5 x t q).testBit 0 = evol x t q := by
    intro q; unfold col5; rw [packBits_testBit]; simp
  rw [hbit, hbit, hbit, hbit, hbit, hbit, hbit, hT,
      show evol x t i0 = false from by simpa using hZ 0 (by omega),
      show evol x t (i0 + 1) = false from by simpa using hZ 1 (by omega),
      show evol x t (i0 + 2) = false from by simpa using hZ 2 (by omega),
      show evol x t (i0 + 3) = false from by simpa using hZ 3 (by omega),
      show evol x t (i0 + 4) = false from by simpa using hZ 4 (by omega),
      show evol x t (i0 + 5) = false from by simpa using hZ 5 (by omega)] at hbad
  simp at hbad

/-! #### Sharp periodic bulk density floor corollaries (`P = 1..5` and all `P ≥ 3`) -/

/-- Sharp `1/2` bulk floor for every nonzero period `1`, `2`, or `3` Rule 30 evolution. -/
theorem periodic_one_two_three_bulk_lower (x : Int → Bool) (P : Nat)
    (hP : P = 1 ∨ P = 2 ∨ P = 3)
    (hper : ∀ t i, evol x (t + P) i = evol x t i) (hnz : ∃ i, x i = true)
    (p : Int) (S K N : Nat) :
    ((K * N : Nat) : Int) ≤ 2 * (pooled x p S K N : Int) + 5 * (K : Int) + 55 * (N : Int) := by
  have hno5 : NoWhiteRun x 5 := by
    rcases hP with rfl | rfl | rfl
    · intro t i
      obtain ⟨j, hj, hT⟩ := periodic_no_white_run_one x hper hnz t i
      exact ⟨j, by omega, hT⟩
    · intro t i
      obtain ⟨j, hj, hT⟩ := periodic_no_white_run x 2 (by decide) hper hnz t i
      exact ⟨j, by omega, hT⟩
    · exact periodic_no_white_run x 3 (by decide) hper hnz
  exact bulk_lower_no_five_whites x hno5 p S K N

/-- Sharp `13/28` bulk floor for every nonzero period-4 Rule 30 evolution (attained by `ether7Row`). -/
theorem periodic_four_bulk_lower (x : Int → Bool)
    (hper : ∀ t i, evol x (t + 4) i = evol x t i) (hnz : ∃ i, x i = true)
    (p : Int) (S K N : Nat) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 48 * K + 30 * N :=
  bulk_lower_no_seven_whites x (periodic_no_white_run x 4 (by decide) hper hnz) p S K N

/-- Sharp `12/25` bulk floor for every nonzero period-5 Rule 30 evolution (attained by `wave25Row`). -/
theorem periodic_five_bulk_lower (x : Int → Bool)
    (hper : ∀ t i, evol x (t + 5) i = evol x t i) (hnz : ∃ i, x i = true)
    (p : Int) (S K N : Nat) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N :=
  bulk_lower_no_six_whites x (periodic_five_no_six_whites x hper hnz) p S K N

/-- Universal all-`P` bulk floor for every nonzero time-periodic Rule 30 evolution (`P ≥ 3`):
limiting bulk black density floor `3 / (P + 3)` for every `P ≥ 3` (pure algebra, zero tables). -/
theorem periodic_all_bulk_lower (x : Int → Bool) (P : Nat) (hP : 3 ≤ P)
    (hper : ∀ t i, evol x (t + P) i = evol x t i) (hnz : ∃ i, x i = true)
    (p : Int) (S K N : Nat) :
    3 * ((K * N : Nat) : Int) ≤
      ((P : Int) + 3) * (pooled x p S K N : Int) +
      (3 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (K : Int) +
      (6 * ((P : Int) - 1) * ((P : Int) - 1) * ((P : Int) - 1) +
       28 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (N : Int) := by
  have hno := periodic_no_white_run x P (by omega) hper hnz
  have h := bulk_lower_no_white_run_all x (P - 1) (by omega)
    (by simpa [show 2 * (P - 1) + 1 = 2 * P - 1 by omega] using hno) p S K N
  have hPcast : ((P - 1 : Nat) : Int) = (P : Int) - 1 := by omega
  rw [hPcast] at h
  grind

/-! ### Section 5: Settled western strips of left-bounded configurations -/

/-- Moving-edge `2P + 1` white-run ceiling on every settled western strip (`western_strip_no_white_run`):
if `c` has a black moving left edge from `S` (`∀ t ≥ S, evol c t (-t) = true`) and moving-edge
period `P ≥ 1` on diagonals `0 ≤ j < K` from `S`, then no horizontal run of `2P + 1` white cells
occurs anywhere inside the settled strip for `t ≥ S + P`. -/
theorem western_strip_no_white_run (c : Int → Bool) (S P K : Nat) (hP : 1 ≤ P)
    (hedge : ∀ t, S ≤ t → evol c t (-(t : Int)) = true)
    (hper : ∀ t, S ≤ t → ∀ j : Nat, j < K →
      evol c (t + P) ((j : Int) - ((t + P : Nat) : Int)) = evol c t ((j : Int) - (t : Int)))
    (t : Nat) (ht : S + P ≤ t) (a : Int)
    (haL : -(t : Int) ≤ a) (haR : a + (2 * P : Int) + (t : Int) < (K : Int)) :
    ∃ j < 2 * P + 1, evol c t (a + j) = true := by
  -- Helper: periodicity in lab coordinates for any cell whose moving diagonal j = q + s is in [0, K).
  have hper_lab : ∀ (s : Nat) (q : Int), S ≤ s → -(s : Int) ≤ q → q + (s : Int) < (K : Int) →
      evol c (s + P) (q - (P : Int)) = evol c s q := by
    intro s q hs hqL hqR
    let j : Nat := (q + (s : Int)).toNat
    have hjK : j < K := by dsimp [j]; omega
    have hj := hper s hs j hjK
    rw [show (j : Int) - ((s + P : Nat) : Int) = q - (P : Int) by dsimp [j]; omega,
        show (j : Int) - (s : Int) = q by dsimp [j]; omega] at hj
    exact hj
  -- Step 1: No white run of length W ≥ 2P + 1 inside the settled strip can be born from 1^W!
  have hno_birth : ∀ (s : Nat) (b : Int) (W : Nat), S ≤ s → 2 * P + 1 ≤ W →
      -((s + 1 : Nat) : Int) ≤ b → b + (W : Int) - 1 + (s : Int) < (K : Int) →
      (∀ j < W, evol c (s + 1) (b + j) = false) →
      ¬ (∀ j < W, evol c s (b - 1 + j) = true) := by
    intro s b W hs hW hbL hbR hw hblk
    have hsh := white_run_shrink_iter c (s + 1) b W (P - 1) hw 0 (by omega)
    have hpos : evol c (s + P) (b + ↑(P - 1)) = false := by
      simpa [show s + 1 + (P - 1) = s + P by omega, Int.ofNat_zero, Int.add_zero] using hsh
    -- Look at q = b - 1 + 2P at tick s: q - P = b + P - 1!
    have hq_per := hper_lab s (b - 1 + 2 * (P : Int)) hs (by omega) (by omega)
    have hq_eq : b - 1 + 2 * (P : Int) - (P : Int) = b + ↑(P - 1) := by omega
    rw [hq_eq, hpos] at hq_per
    have htrue := hblk (2 * P) (by omega)
    rw [show b - 1 + ↑(2 * P) = b - 1 + 2 * (P : Int) by omega] at htrue
    rw [htrue] at hq_per; cases hq_per
  -- Step 2: Hence any white run of length W ≥ 2P + 1 inside [S + 1, ∞) expands by 2 one tick back!
  have hback : ∀ (s : Nat) (b : Int) (W : Nat), S ≤ s → 2 * P + 1 ≤ W →
      -((s + 1 : Nat) : Int) ≤ b → b + (W : Int) - 1 + (s : Int) < (K : Int) →
      (∀ j < W, evol c (s + 1) (b + j) = false) →
      (∀ j < W + 2, evol c s (b - 1 + j) = false) := by
    intro s b W hs hW hbL hbR hw
    rcases white_preimage_dichotomy c s b W hw with h0 | h1
    · exact h0
    · exact False.elim (hno_birth s b W hs hW hbL hbR hw h1)
  -- Step 3: Iterating u steps back from s + u to s while keeping right edge inside K!
  have hback_iter : ∀ (u s : Nat) (b : Int) (W : Nat), S ≤ s → 2 * P + 1 ≤ W →
      -((s + u : Nat) : Int) ≤ b → b + (W : Int) - 1 + ((s + u : Nat) : Int) < (K : Int) →
      (∀ j < W, evol c (s + u) (b + j) = false) →
      (∀ j < W + 2 * u, evol c s (b - u + j) = false) := by
    intro u
    induction u with
    | zero => intro s b W _ _ _ _ hw j hj; simpa using hw j hj
    | succ u ih =>
      intro s b W hs hW hbL hbR hw
      have h1 := hback (s + u) b W (by omega) hW (by omega) (by omega)
        (fun j hj => by rw [Nat.add_assoc]; exact hw j hj)
      have hb1L : -((s + u : Nat) : Int) ≤ b - 1 := by
        apply Classical.byContradiction
        intro hlt
        let idx : Nat := (-((s + u : Nat) : Int) - (b - 1)).toNat
        have hidx : idx < W + 2 := by dsimp [idx]; omega
        have hf := h1 idx hidx
        rw [show b - 1 + ↑idx = -((s + u : Nat) : Int) by dsimp [idx]; omega,
            hedge (s + u) (by omega)] at hf
        cases hf
      have h2 := ih s (b - 1) (W + 2) hs (by omega) hb1L (by omega) h1
      intro j hj
      rw [show b - ↑(u + 1) + ↑j = b - 1 - ↑u + ↑j by omega]
      exact h2 j (by omega)
  -- Step 4: By contradiction, any `0^(2P + 1)` at (t, a) shifts WEST by 2P at tick t while keeping
  -- the same right endpoint `a + 2P + 1`, eventually crossing `-(t : Int)`!
  apply Classical.byContradiction
  intro hall
  have hw0 : ∀ j < 2 * P + 1, evol c t (a + j) = false := by
    intro j hj
    cases hv : evol c t (a + j) with
    | false => rfl
    | true => exact False.elim (hall ⟨j, hj, hv⟩)
  -- Strong induction on the moving-edge distance `d = (a + t).toNat`:
  have hdesc : ∀ (d : Nat) (b : Int) (W : Nat), 2 * P + 1 ≤ W →
      -(t : Int) ≤ b → (b + (t : Int)).toNat = d →
      b + (W : Int) - 1 + (t : Int) < (K : Int) →
      (∀ j < W, evol c t (b + j) = false) → False := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b W hW hbL hbd hbR hwb
      by_cases hd0 : d = 0
      · have hbeq : b = -(t : Int) := by omega
        have hf := hwb 0 (by omega)
        simp only [Int.ofNat_zero, Int.add_zero] at hf
        rw [hbeq, hedge t (by omega)] at hf; cases hf
      · -- Step P ticks back to `t - P`, getting `0^(W + 2P)` on `[b - P, b + W + P)`!
        have hstep := hback_iter P (t - P) b W (by omega) hW (by omega) (by omega)
          (by simpa [show t - P + P = t by omega] using hwb)
        -- If `b - P` already crosses `-(t - P)`, `hedge (t - P)` fails immediately!
        by_cases hcross : b - (P : Int) ≤ -((t - P : Nat) : Int)
        · have hidx : (-((t - P : Nat) : Int) - (b - (P : Int))).toNat < W + 2 * P := by omega
          have hf := hstep (-((t - P : Nat) : Int) - (b - (P : Int))).toNat hidx
          have hpos : b - ↑P + ↑(-((t - P : Nat) : Int) - (b - ↑P)).toNat = -((t - P : Nat) : Int) := by
            omega
          rw [hpos, hedge (t - P) (by omega)] at hf; cases hf
        · -- Otherwise `-(t - P) < b - P`, so moving-edge periodicity shifts `[b - P, b + W + P)` at `t - P`
          -- to `[b - 2P, b + W)` at tick `t` — strictly reducing `d` by `2P` (or hitting `-t`)!
          have hwb' : ∀ j < W + 2 * P, evol c t (b - 2 * (P : Int) + j) = false := by
            intro j hj
            have hp := hper_lab (t - P) (b - (P : Int) + j) (by omega) (by omega) (by omega)
            rw [show t - P + P = t by omega,
                show b - (P : Int) + ↑j - (P : Int) = b - 2 * (P : Int) + ↑j by omega] at hp
            rw [hp]
            exact hstep j hj
          by_cases hhit : b - 2 * (P : Int) ≤ -(t : Int)
          · have hidx : (-(t : Int) - (b - 2 * (P : Int))).toNat < W + 2 * P := by omega
            have hf := hwb' (-(t : Int) - (b - 2 * (P : Int))).toNat hidx
            have hpos : b - 2 * ↑P + ↑(-(t : Int) - (b - 2 * ↑P)).toNat = -(t : Int) := by omega
            rw [hpos, hedge t (by omega)] at hf; cases hf
          · exact ih ((b - 2 * (P : Int) + (t : Int)).toNat) (by omega)
              (b - 2 * (P : Int)) (W + 2 * P) (by omega) (by omega) rfl (by omega) hwb'
  exact hdesc (a + (t : Int)).toNat a (2 * P + 1) (Nat.le_refl _) haL rfl (by omega) hw0

/-- Unconditional bulk density floor inside every settled western strip (`western_strip_rect_bulk_lower`):
every stationary `K' × N'` rectangle whose padded neighborhood lies inside a settled moving-edge
period-`P` western strip (`P ≥ 2`, `d_0 ≡ true`) has limiting bulk black density at least `3 / (P + 4)`. -/
theorem western_strip_rect_bulk_lower (c : Int → Bool) (S P K : Nat) (hP : 2 ≤ P)
    (hedge : ∀ t, S ≤ t → evol c t (-(t : Int)) = true)
    (hper : ∀ t, S ≤ t → ∀ j : Nat, j < K →
      evol c (t + P) ((j : Int) - ((t + P : Nat) : Int)) = evol c t ((j : Int) - (t : Int)))
    (p : Int) (S' K' N' : Nat)
    (hS' : S + P ≤ S')
    (hL : -(S' : Int) ≤ p - (2 * P : Int) - 1)
    (hR : p + (K' : Int) + (2 * P : Int) + ((S' + N' : Nat) : Int) < (K : Int)) :
    3 * ((K' * N' : Nat) : Int) ≤
      ((P : Int) + 4) * (pooled c p S' K' N' : Int) +
      (3 * (P : Int) * (P : Int) + (P : Int) + 1) * (K' : Int) +
      (6 * (P : Int) * (P : Int) * (P : Int) + 28 * (P : Int) * (P : Int) + (P : Int) + 1) * (N' : Int) := by
  apply bulk_lower_no_white_run_local c P hP p S' K' N'
  intro t i ht1 ht2 hi1 hi2
  exact western_strip_no_white_run c S P K (by omega) hedge hper t (by omega) i (by omega) (by omega)

/-- Exact unweighted balance of every doubling quartet (`doubling_quartet_exact_balance`):
at any period doubling with half-period `p ≥ 1`, where wheel `J` is white, wheel `J + 1` is
`p`-antiperiodic, wheel `J + 2` is black, and wheel `J + 3` is `p`-antiperiodic, the four wheels
together hold exactly `4 * p` black cells out of `8 * p` cells over every `2 * p`-tick window. -/
theorem doubling_quartet_exact_balance (d0 d1 d2 d3 : Nat → Bool) (S p : Nat)
    (h0 : ∀ t, S ≤ t → d0 t = false)
    (h1 : ∀ t, S ≤ t → d1 (t + p) = !d1 t)
    (h2 : ∀ t, S ≤ t → d2 t = true)
    (h3 : ∀ t, S ≤ t → d3 (t + p) = !d3 t) :
    score (fun t => d0 (S + t)) (2 * p) +
    score (fun t => d1 (S + t)) (2 * p) +
    score (fun t => d2 (S + t)) (2 * p) +
    score (fun t => d3 (S + t)) (2 * p) = 4 * p := by
  have hanti : ∀ f : Nat → Bool, (∀ t, S ≤ t → f (t + p) = !f t) →
      score (fun t => f (S + t)) (2 * p) = p := by
    intro f hf
    rw [show 2 * p = p + p by omega, score_append]
    have haux : ∀ m ≤ p,
        score (fun t => f (S + t)) m + score (fun t => f (S + (p + t))) m = m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [score]
        have hfl := hf (S + m) (by omega)
        rw [show S + m + p = S + (p + m) by omega] at hfl
        rw [hfl]
        have := ih (by omega)
        cases f (S + m) <;> simp <;> omega
    exact haux p (Nat.le_refl p)
  have hzero : ∀ m, score (fun t => d0 (S + t)) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [score, ih, h0 (S + m) (by omega)]; rfl
  have hone : ∀ m, score (fun t => d2 (S + t)) m = m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [score, ih, h2 (S + m) (by omega)]; rfl
  rw [hzero (2 * p), hanti d1 h1, hone (2 * p), hanti d3 h3]
  omega

/-- Moving-edge period-`P` wheel transition relation: `c(t + 1) = rule (a t) (b t) (c t)`. -/
def WheelStep (P : Nat) (hP : 0 < P) (a b c : Fin P → Bool) : Prop :=
  ∀ t : Fin P, c ⟨(t.val + 1) % P, Nat.mod_lt _ hP⟩ = rule (a t) (b t) (c t)

/-- Unique westward predecessor (`wheel_west_unique`):
on the period-`P` wheel graph, every vertex `(b, c)` has at most one predecessor `(a, b)`. -/
theorem wheel_west_unique (P : Nat) (hP : 0 < P) (a1 a2 b c : Fin P → Bool)
    (h1 : WheelStep P hP a1 b c) (h2 : WheelStep P hP a2 b c) : a1 = a2 := by
  funext t
  have e1 := h1 t
  have e2 := h2 t
  rw [e1, rule_eq_xor_or, rule_eq_xor_or] at e2
  cases ha1 : a1 t <;> cases ha2 : a2 t <;> cases hb : b t <;> cases hc : c t <;>
    simp_all

/-- No fixed-period locking from a black left edge (`no_period_lock_from_left_edge`):
no moving-edge period-`P` wheel sequence starting from `(1^P, 1^P)` can ever repeat a pair
`(w j, w (j + 1))`. Consequently, no settled western strip of any left-bounded configuration can
lock into a repeating spatial cycle of fixed period `P`. -/
theorem no_period_lock_from_left_edge (P : Nat) (hP : 0 < P)
    (w : Nat → (Fin P → Bool))
    (hw0 : w 0 = fun _ => true) (hw1 : w 1 = fun _ => true)
    (hstep : ∀ j, WheelStep P hP (w j) (w (j + 1)) (w (j + 2))) :
    ∀ j k : Nat, j < k → ¬ (w j = w k ∧ w (j + 1) = w (k + 1)) := by
  let zeroW : Fin P → Bool := fun _ => false
  let oneW : Fin P → Bool := fun _ => true
  have h011 : WheelStep P hP zeroW oneW oneW := by
    intro t; simp [zeroW, oneW, rule_eq_xor_or]
  have h001 : WheelStep P hP zeroW zeroW oneW := by
    intro t; simp [zeroW, oneW, rule_eq_xor_or]
  have h000 : WheelStep P hP zeroW zeroW zeroW := by
    intro t; simp [zeroW, rule_eq_xor_or]
  -- Helper: if `w m = zeroW` and `w (m + 1) = zeroW`, then `w 0 = zeroW`!
  have hback_zero : ∀ m : Nat, w m = zeroW → w (m + 1) = zeroW → w 0 = zeroW := by
    intro m
    induction m with
    | zero => intro h0 _; exact h0
    | succ m ih =>
      intro h1 h2
      have hm := wheel_west_unique P hP (w m) zeroW (w (m + 1)) (w (m + 2))
        (hstep m) (by rw [h1, h2]; exact h000)
      exact ih hm h1
  intro j
  induction j with
  | zero =>
    intro k hk hpair
    rcases hpair with ⟨hk0, hk1⟩
    rw [hw0] at hk0; rw [hw1] at hk1
    cases k with
    | zero => omega
    | succ k1 =>
      -- `w (k1 + 1) = oneW` and `w (k1 + 2) = oneW` forces `w k1 = zeroW`!
      have hwk1 : w k1 = zeroW :=
        wheel_west_unique P hP (w k1) zeroW (w (k1 + 1)) (w (k1 + 2))
          (hstep k1) (by rw [← hk0, ← hk1]; exact h011)
      cases k1 with
      | zero =>
        rw [hw0] at hwk1
        have := congrFun hwk1 ⟨0, hP⟩
        simp [zeroW] at this
      | succ k2 =>
        -- `w (k2 + 1) = zeroW` and `w (k2 + 2) = oneW` forces `w k2 = zeroW`!
        have hwk2 : w k2 = zeroW :=
          wheel_west_unique P hP (w k2) zeroW (w (k2 + 1)) (w (k2 + 2))
            (hstep k2) (by rw [hwk1, ← hk0]; exact h001)
        have hw0_zero := hback_zero k2 hwk2 hwk1
        rw [hw0] at hw0_zero
        have := congrFun hw0_zero ⟨0, hP⟩
        simp [zeroW] at this
  | succ j ih =>
    intro k hk hpair
    cases k with
    | zero => omega
    | succ k' =>
      have heq := wheel_west_unique P hP (w j) (w k') (w (j + 1)) (w (j + 2))
        (hstep j) (by rw [hpair.1, hpair.2]; exact hstep k')
      exact ih k' (by omega) ⟨heq, hpair.1⟩

end Ruliology.CellularAutomata.Rule30BulkLowerDensity
