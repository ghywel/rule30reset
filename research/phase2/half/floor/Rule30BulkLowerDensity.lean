module

public import Ruliology.CellularAutomata.Rule30BulkStationaryDensity
public import Ruliology.CellularAutomata.Rule30PairedColumnRuns
public import Ruliology.CellularAutomata.Rule30SettledRepeats
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30LocalBlackMass
public import Ruliology.CellularAutomata.Rule30Ether

/-!
# Sharp bulk lower density bounds for Rule 30 under excluded white runs

This module establishes lower-bound companions to `Rule30BulkStationaryDensity`
(`5 B ≤ 3 K N + 8 N + 2 K`, sharp ceiling `3/5`):

1. Exact 2D bulk imbalance identity (`bulk_imbalance_bounds`):
   on every stationary `K × N` Rule 30 rectangle (`pooled x p S K N`), the signed black-minus-white
   margin `2 B - K N` equals `#(100) - #(000)` up to boundary terms of magnitude at most `K + N`.
2. Universal all-`r` algebraic lower density family (`bulk_lower_no_white_run_local`,
   `bulk_lower_no_white_run_all`): avoiding `0^(2r+1)` (`r ≥ 2`) gives limiting bulk black density
   at least `3 / (r + 4)` via an explicit closed-form quadratic white-run potential, sharp at
   `r = 2` (`1/2`, `bulk_lower_no_five_whites`, attained by `altZ`).
3. Universal sub-polynomial asymptotic floor (`bulk_lower_asymptotic_local`): tiling
   `Rule30LocalBlackMass.black_mass` gives limiting bulk black density at least
   `3^(Nat.log2 L) / (3^9 * L * (2 * L + 1)) = Ω(L^(log_2 3 - 2))` for every `L ≥ 1`.
4. General bitwise 2D space-time potential engine (`physical_lower_2d`) and two sharp checked
   certificates with attaining orbits:
   - Avoiding `0^6`: `12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N`, sharp `12/25`
     attained by the 25-site shift-10 period-5 travelling wave `wave25Row`.
   - Avoiding `0^8`: `13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N`, sharp `13/28`
     (covering white runs up to length `7`), attained by the `7 × 4` ether `ether7Row` built on
     `Rule30Ether.ether`.
   - The 23-site 6-tick shift-2 wave `ring23Row` avoids `0^11` and has exact density `21/46 < 13/28`,
     showing `13/28` is not a universal floor for periodic evolutions.
5. Kit-powered corollaries:
   - West of any two `P`-periodic columns (`Rule30PairedColumnRuns.zero_run_le`): sharp `1/2`
     (`P ∈ {1, 2, 3}`), sharp `13/28` (`P = 4`), `3 / (P + 3)` (`P ≥ 3`), and
     `Ω(P^(log_2 3 - 2))` (`P ≥ 2`).
   - Inside settled moving-edge period-`P` western strips of left-bounded configurations
     (`Rule30SettledRepeats.lemma_B3_sharp`, two-tick agreement): sharp `1/2` (`P ∈ {1, 2}`),
     sharp `12/25` (`P = 3`), sharp `13/28` (`P = 4`), `3 / (P + 4)` (`P ≥ 2`), and
     `Ω(P^(log_2 3 - 2))` (`P ≥ 1`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BulkLowerDensity

set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30BulkStationaryDensity (score pooled)

/-- No horizontal run of `L` consecutive white cells occurs at any tick on the full line. -/
def NoWhiteRun (x : Int → Bool) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), ∃ j : Nat, j < L ∧ evol x t (i + j) = true

/-- Local white-run exclusion on `[S, S + N] × [p, p + K)`. -/
def NoWhiteRunOn (x : Int → Bool) (p : Int) (S K N : Nat) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), S ≤ t → t ≤ S + N → p ≤ i → i + (L : Int) ≤ p + (K : Int) →
    ∃ j : Nat, j < L ∧ evol x t (i + j) = true

private theorem rule_eq_xor_or (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero (x : Int → Bool) (i : Int) : evol x 0 i = x i := rfl

private theorem evol_succ (x : Int → Bool) (t : Nat) (i : Int) :
    evol x (t + 1) i = rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) := rfl

private theorem evol_add (x : Int → Bool) (s t : Nat) (i : Int) :
    evol (evol x s) t i = evol x (s + t) i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [evol_succ, Nat.add_succ, evol_succ, ih (i - 1), ih i, ih (i + 1)]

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

private theorem pooled_append_col (x : Int → Bool) (p : Int) (S A B N : Nat) :
    pooled x p S (A + B) N = pooled x p S A N + pooled x (p + A) S B N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [pooled, ih, score_append]
    have hc : score (fun j => evol x (S + N) (p + ↑(A + j))) B =
        score (fun j => evol x (S + N) (p + ↑A + ↑j)) B := by
      apply score_congr; intro j _; rw [show p + ↑(A + j) = p + ↑A + ↑j by omega]
    rw [hc]; omega

private theorem pooled_append_time (x : Int → Bool) (p : Int) (S K A B : Nat) :
    pooled x p S K (A + B) = pooled x p S K A + pooled x p (S + A) K B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Nat.add_succ, pooled, pooled, ih, Nat.add_assoc]
    rw [show S + (A + B) = S + A + B by omega]

private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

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
        2 * ((rule (evol x t (p + K - 1)) (evol x t (p + K))
          (evol x t (p + K + 1))).toNat : Int) - 1 := by
      cases rule (evol x t (p + K - 1)) (evol x t (p + K)) (evol x t (p + K + 1)) <;> decide
    have hspin0 : spin (evol x t (p + K)) = 2 * ((evol x t (p + K)).toNat : Int) - 1 := by
      cases evol x t (p + K) <;> decide
    omega

/-- Exact 2D telescoping imbalance bounds on every stationary `K × N` rectangle:
`|(2 B - K N) - (C100 - C000)| ≤ K + N`. -/
theorem bulk_imbalance_bounds (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) -
      (K : Int) - (N : Int) ≤ 2 * (pooled x p S K N : Int) ∧
    2 * (pooled x p S K N : Int) ≤
      (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) +
      (K : Int) + (N : Int) := by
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
    let stepHalf : Int :=
      (spin (evol x (S + N) (p - 1)) - spin (evol x (S + N) (p + K - 1))) / 2
    have hhalf_mul : 2 * stepHalf =
        spin (evol x (S + N) (p - 1)) - spin (evol x (S + N) (p + K - 1)) := by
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

/-! ### Section 2: Universal all-`r` lower density bound via quadratic white-run potential -/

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

private theorem weightedRuns_mul (c : Int) (f : Nat → Int) (row : Int → Bool)
    (p : Int) (K M : Nat) :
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

private theorem run_decomp_exact (row : Int → Bool) (M : Nat) (L : Nat) (a : Int)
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
          have hex : ∃ j < min (M + 1) (L' + 2), row (a + j) = true := by
            by_cases hle : M + 1 ≤ L' + 2
            · obtain ⟨j0, hj0, hjT⟩ := hno a (Int.le_refl a) (by omega)
              exact ⟨j0, by omega, hjT⟩
            · exact ⟨L' + 1, by omega, hR⟩
          obtain ⟨k, hkB, hfz, hkt⟩ := hleast (min (M + 1) (L' + 2)) hex
          have hk1 : 1 ≤ k := by
            by_cases hk0 : k = 0
            · subst hk0
              simp only [Int.ofNat_zero, Int.add_zero] at hkt
              rw [haF] at hkt; cases hkt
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
        have h100_000_k :
            (rowCount000 row a k : Int) - (rowCount100 row a k : Int) = imbalanceWeight k := by
          cases k with
          | zero => omega
          | succ k1 =>
            cases k1 with
            | zero =>
              have h1t : row (a + 1) = true := by simpa using hkt
              simp [rowCount000, rowCount100, score, is000, is100, hL, haF, h1t, imbalanceWeight]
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
              rowCount100 row a k + rowCount100 row (a + ↑k) 1 +
              rowCount100 row (a + ↑k + 1) rem' := by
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
              rowCount000 row a k + rowCount000 row (a + ↑k) 1 +
              rowCount000 row (a + ↑k + 1) rem' := by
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
      have hmul : 0 ≤ 3 * (((k - 1) / 2 : Nat) : Int) *
          ((r : Int) - 1 - (((k - 1) / 2 : Nat) : Int)) :=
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
      (evol x t) p K (2 * r) ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) -
      weightedRuns (quadPot r) (evol x t) p K (2 * r) +
      6 * (r : Int) * (r : Int) * (r : Int) := by
  rw [weightedRuns_congr _ (fun k => quadPot r (k - 2) - quadPot r k) _ _ _ _
    (fun k hk1 _ => (quadPot_diff r k hk1).symm)]
  rw [weightedRuns_sub]
  suffices h : weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (2 * r) ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) +
      6 * (r : Int) * (r : Int) * (r : Int) by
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
          have hshrink : runCount (evol x t) p K (B2 + 3) ≤
              runCount (evol x (t + 1)) p K (B2 + 1) + 1 :=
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
  have h6 : (2 * (r : Int)) * (3 * (r : Int) * (r : Int)) =
      6 * (r : Int) * (r : Int) * (r : Int) := by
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

private theorem quadPot_row_bounds (row : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (K : Nat) :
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

private theorem row_weighted_approx_local (row : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (K : Nat)
    (hno : ∀ i : Int, p - (2 * r : Int) - 1 ≤ i →
      i + (2 * r + 1 : Int) ≤ p + (K : Int) + (2 * r + 1 : Int) →
      ∃ j < 2 * r + 1, row (i + j) = true) :
    ((r : Int) + 1) * ((rowCount000 row p K : Int) - (rowCount100 row p K : Int)) -
    ((r : Int) - 2) * ((K : Int) - (score (fun j => row (p + j)) K : Int)) ≤
      weightedRuns (fun k => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int))
        row p K (2 * r) + 28 * (r : Int) * (r : Int) := by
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
        score (fun j => row (a + j)) (dL + K) +
        score (fun j => row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => row (a + j)) (dL + K) =
        score (fun j => row (a + j)) dL + score (fun j => row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h100L : rowCount100 row a L =
      rowCount100 row a dL + rowCount100 row p K + rowCount100 row (p + ↑K) dR := by
    unfold rowCount100
    have h1 : score (fun j => is100 row (a + j)) (dL + K + dR) =
        score (fun j => is100 row (a + j)) (dL + K) +
        score (fun j => is100 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is100 row (a + j)) (dL + K) =
        score (fun j => is100 row (a + j)) dL + score (fun j => is100 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h000L : rowCount000 row a L =
      rowCount000 row a dL + rowCount000 row p K + rowCount000 row (p + ↑K) dR := by
    unfold rowCount000
    have h1 : score (fun j => is000 row (a + j)) (dL + K + dR) =
        score (fun j => is000 row (a + j)) (dL + K) +
        score (fun j => is000 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is000 row (a + j)) (dL + K) =
        score (fun j => is000 row (a + j)) dL + score (fun j => is000 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  let g := fun k : Nat => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int)
  have hg_comb :
      ((r : Int) + 1) * ((rowCount000 row a L : Int) - (rowCount100 row a L : Int)) -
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
  have hdiff1 :
      ((r : Int) + 1) * ((rowCount100 row a dL : Int) - (rowCount000 row a dL : Int)) ≤
      ((r : Int) + 1) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff2 :
      ((r : Int) + 1) * ((rowCount100 row (p + ↑K) dR : Int) -
        (rowCount000 row (p + ↑K) dR : Int)) ≤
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

/-- Local all-`r` bulk black density lower bound (`r ≥ 2`): avoiding `0^(2r + 1)` on the
padded rectangle `[S, S + N] × [p - 2r - 1, p + K + 2r + 1)` forces limiting bulk density
at least `3 / (r + 4)`. -/
theorem bulk_lower_no_white_run_local (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x (p - (2 * r : Int) - 1) S (K + 4 * r + 2) N (2 * r + 1)) :
    3 * ((K * N : Nat) : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      (3 * (r : Int) * (r : Int) + (r : Int) + 1) * (K : Int) +
      (6 * (r : Int) * (r : Int) * (r : Int) +
        28 * (r : Int) * (r : Int) + (r : Int) + 1) * (N : Int) := by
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
  have hmul_imb :
      ((r : Int) + 1) * (((K * N : Nat) : Int) - 2 * (pooled x p S K N : Int) -
        (K : Int) - (N : Int)) ≤
      ((r : Int) + 1) * ((count000 x p S K N : Int) - (count100 x p S K N : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  grind

/-- Global all-`r` bulk black density lower bound (`r ≥ 2`, limiting floor `3 / (r + 4)`). -/
theorem bulk_lower_no_white_run_all (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (hno : NoWhiteRun x (2 * r + 1)) (p : Int) (S K N : Nat) :
    3 * ((K * N : Nat) : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      (3 * (r : Int) * (r : Int) + (r : Int) + 1) * (K : Int) +
      (6 * (r : Int) * (r : Int) * (r : Int) +
        28 * (r : Int) * (r : Int) + (r : Int) + 1) * (N : Int) :=
  bulk_lower_no_white_run_local x r hr p S K N (fun t i _ _ _ _ => hno t i)

/-- Sharp `1/2` bulk floor under `NoWhiteRun x 5` (attained by `altZ`). -/
theorem bulk_lower_no_five_whites (x : Int → Bool) (hno : NoWhiteRun x 5)
    (p : Int) (S K N : Nat) :
    ((K * N : Nat) : Int) ≤ 2 * (pooled x p S K N : Int) + 5 * (K : Int) + 55 * (N : Int) := by
  have h := bulk_lower_no_white_run_all x 2 (by decide) hno p S K N
  omega

/-- Stationary checkerboard attaining the sharp `1/2` bulk floor. -/
def altZ (p : Int) : Bool := p % 2 == 1

private theorem altZ_evol (t : Nat) (p : Int) : evol altZ t p = altZ p := by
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

/-- `altZ` avoids `0^2` everywhere. -/
theorem altZ_no_two_whites : NoWhiteRun altZ 2 := by
  intro t i
  by_cases h : i % 2 = 1
  · exact ⟨0, by omega, by rw [altZ_evol]; simp [altZ, h]⟩
  · refine ⟨1, by omega, ?_⟩
    rw [altZ_evol]
    simp [altZ, show (i + 1) % 2 = 1 by omega]

/-- `altZ` attains exact bulk density `1/2` on every `2a × N` rectangle. -/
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
        apply score_congr; intro j _; rw [show q + ↑(2 + j) = q + 2 + ↑j by omega]
      rw [h2, htail, ih (q + 2)]; omega
  induction N with
  | zero => simp [pooled]
  | succ N ih =>
    simp only [pooled, ih, Nat.mul_succ]
    have hcongr : score (fun j => evol altZ (S + N) (p + j)) (2 * a) =
        score (fun j => altZ (p + j)) (2 * a) := by
      apply score_congr; intro j _; exact altZ_evol (S + N) (p + j)
    rw [hcongr, hrow p]

/-! ### Section 3: Universal sub-polynomial asymptotic floor from `Rule30LocalBlackMass` -/

private theorem filter_range_length_eq_score (f : Nat → Bool) (n : Nat) :
    ((List.range n).filter f).length = score f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, score]
    cases h : f n <;> simp [h]

private theorem map_range_sum_eq_sumNat (g : Nat → Nat) (n : Nat) :
    ((List.range n).map g).sum = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sumNat]
    simp

private theorem pooled_eq_sumNat (x : Int → Bool) (p : Int) (S K N : Nat) :
    pooled x p S K N = sumNat (fun u => score (fun v => evol x (S + u) (p + v)) K) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pooled, sumNat, ih]

private theorem blackbox_eq_pooled (x : Int → Bool) (t r : Nat) (q : Int) (ht : r ≤ t) :
    Rule30LocalBlackMass.blackbox (evol x) t q r =
      pooled x (q - r) (t - r) (2 * r + 1) (2 * r + 1) := by
  unfold Rule30LocalBlackMass.blackbox
  rw [show t + r - (t - r) + 1 = 2 * r + 1 by omega, map_range_sum_eq_sumNat, pooled_eq_sumNat]
  have hcongr : ∀ n : Nat,
      sumNat (fun u => ((List.range (2 * r + 1)).filter
        (fun v : Nat => evol x (t - r + u) (q - r + ↑v))).length) n =
      sumNat (fun u => score (fun v => evol x (t - r + u) (q - r + ↑v)) (2 * r + 1)) n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [sumNat, sumNat, ih, filter_range_length_eq_score]
  exact hcongr (2 * r + 1)

private theorem pooled_mono_subrect (x : Int → Bool) (p q : Int) (S S' K K' N N' : Nat)
    (hS1 : S ≤ S') (hS2 : S' + N' ≤ S + N) (hp1 : p ≤ q) (hp2 : q + K' ≤ p + K) :
    pooled x q S' K' N' ≤ pooled x p S K N := by
  let dt := S' - S
  let remT := S + N - (S' + N')
  have hN : N = dt + N' + remT := by dsimp [dt, remT]; omega
  rw [hN, pooled_append_time, pooled_append_time]
  have hS' : S + dt = S' := by dsimp [dt]; omega
  rw [hS']
  let dx := (q - p).toNat
  let remX := (p + K - (q + K')).toNat
  have hK : K = dx + K' + remX := by dsimp [dx, remX]; omega
  have hcol : pooled x q S' K' N' ≤ pooled x p S' K N' := by
    rw [hK, pooled_append_col, pooled_append_col]
    have hq : p + ↑dx = q := by dsimp [dx]; omega
    rw [hq]; omega
  omega

/-- Universal asymptotic bulk lower density floor (`L ≥ 1`, zero padding, zero age assumption):
tiling `Rule30LocalBlackMass.black_mass` into disjoint `(2L + 1) × 3L` blocks gives limiting bulk
black density at least `3^(Nat.log2 L) / (3^9 * L * (2 * L + 1)) = Ω(L^(log_2 3 - 2))`. -/
theorem bulk_lower_asymptotic_local (x : Int → Bool) (p : Int) (S K N L : Nat) (hL : 1 ≤ L)
    (hno : NoWhiteRunOn x p S K N L) :
    3 ^ (Nat.log2 L) * (K * N) ≤
      3 ^ 8 * (3 * L * (2 * L + 1)) * pooled x p S K N +
      3 ^ (Nat.log2 L) * ((2 * L + 1) * K + 3 * L * N) := by
  have htile : ∀ (S0 : Nat) (q0 : Int), S ≤ S0 → S0 + (2 * L + 1) ≤ S + N →
      p ≤ q0 → q0 + (3 * L : Int) ≤ p + (K : Int) →
      3 ^ (Nat.log2 L) ≤ 3 ^ 8 * pooled x q0 S0 (3 * L) (2 * L + 1) := by
    intro S0 q0 hS1 hS2 hq1 hq2
    obtain ⟨j, hjL, hjT⟩ :=
      hno (S0 + L) (q0 + L) (by omega) (by omega) (by omega) (by omega)
    let x0 : Int := q0 + L + j
    have hbm := Rule30LocalBlackMass.black_mass (a := evol x) (f := rule)
      (fun _ _ => rfl) rfl rfl rfl L (S0 + L) x0 (by omega) (by omega) hjT
    rw [blackbox_eq_pooled x (S0 + L) L x0 (by omega),
        show S0 + L - L = S0 by omega] at hbm
    have hsub : pooled x (x0 - L) S0 (2 * L + 1) (2 * L + 1) ≤
        pooled x q0 S0 (3 * L) (2 * L + 1) :=
      pooled_mono_subrect x q0 (x0 - L) S0 S0 (3 * L) (2 * L + 1) (2 * L + 1) (2 * L + 1)
        (Nat.le_refl _) (Nat.le_refl _) (by dsimp [x0]; omega) (by dsimp [x0]; omega)
    have hmul := Nat.mul_le_mul_left (3 ^ 8) hsub
    exact Nat.le_trans hbm hmul
  let a := K / (3 * L)
  let b := N / (2 * L + 1)
  have hrow_band : ∀ (S0 : Nat) (m : Nat), S ≤ S0 → S0 + (2 * L + 1) ≤ S + N → m ≤ a →
      m * 3 ^ (Nat.log2 L) ≤ 3 ^ 8 * pooled x p S0 (3 * L * m) (2 * L + 1) := by
    intro S0 m hS1 hS2 hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h3m : 3 * L * (m + 1) = 3 * L * m + 3 * L := by rw [Nat.mul_succ]
      have hbound : 3 * L * (m + 1) ≤ K := by
        have ha : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L)
        have hle : 3 * L * (m + 1) ≤ 3 * L * a := Nat.mul_le_mul_left (3 * L) hm
        omega
      have h2 := htile S0 (p + ↑(3 * L * m)) hS1 hS2 (by omega) (by omega)
      rw [h3m, pooled_append_col, Nat.mul_add, Nat.succ_mul]
      omega
  have hgrid : ∀ n ≤ b,
      n * (a * 3 ^ (Nat.log2 L)) ≤
        3 ^ 8 * pooled x p S (3 * L * a) ((2 * L + 1) * n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have htn : (2 * L + 1) * (n + 1) = (2 * L + 1) * n + (2 * L + 1) := by rw [Nat.mul_succ]
      have hbound : (2 * L + 1) * (n + 1) ≤ N := by
        have hb : (2 * L + 1) * b ≤ N := Nat.mul_div_le N (2 * L + 1)
        have hle : (2 * L + 1) * (n + 1) ≤ (2 * L + 1) * b := Nat.mul_le_mul_left _ hn
        omega
      have h2 := hrow_band (S + (2 * L + 1) * n) a (by omega) (by omega) (Nat.le_refl a)
      rw [htn, pooled_append_time, Nat.mul_add, Nat.succ_mul]
      omega
  have htot := hgrid b (Nat.le_refl b)
  have hsub : pooled x p S (3 * L * a) ((2 * L + 1) * b) ≤ pooled x p S K N :=
    pooled_mono_subrect x p p S S K (3 * L * a) N ((2 * L + 1) * b)
      (Nat.le_refl S) (by have hb : (2 * L + 1) * b ≤ N := Nat.mul_div_le N (2 * L + 1); omega)
      (Int.le_refl p) (by have ha : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L); omega)
  have hba : b * (a * 3 ^ (Nat.log2 L)) ≤ 3 ^ 8 * pooled x p S K N :=
    Nat.le_trans htot (Nat.mul_le_mul_left (3 ^ 8) hsub)
  have hmul_ba := Nat.mul_le_mul_left (3 * L * (2 * L + 1)) hba
  have hK_eq : K = 3 * L * a + K % (3 * L) := (Nat.div_add_mod K (3 * L)).symm
  have hN_eq : N = (2 * L + 1) * b + N % (2 * L + 1) := (Nat.div_add_mod N (2 * L + 1)).symm
  have hrK : K % (3 * L) ≤ 3 * L := Nat.le_of_lt (Nat.mod_lt K (by omega))
  have hrN : N % (2 * L + 1) ≤ 2 * L + 1 := Nat.le_of_lt (Nat.mod_lt N (by omega))
  have hKN : K * N ≤ 3 * L * (2 * L + 1) * (b * a) + ((2 * L + 1) * K + 3 * L * N) := by
    have h1 : K * N = (3 * L * a) * ((2 * L + 1) * b) +
        (3 * L * a) * (N % (2 * L + 1)) + (K % (3 * L)) * N := by
      calc K * N
        _ = (3 * L * a + K % (3 * L)) * N := by rw [← hK_eq]
        _ = (3 * L * a) * N + (K % (3 * L)) * N := Nat.add_mul ..
        _ = (3 * L * a) * ((2 * L + 1) * b + N % (2 * L + 1)) + (K % (3 * L)) * N := by
              rw [← hN_eq]
        _ = (3 * L * a) * ((2 * L + 1) * b) +
              (3 * L * a) * (N % (2 * L + 1)) + (K % (3 * L)) * N := by rw [Nat.mul_add]
    have h2 : (3 * L * a) * (N % (2 * L + 1)) ≤ (2 * L + 1) * K := by
      have haK : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L)
      have := Nat.mul_le_mul haK hrN
      rw [Nat.mul_comm K (2 * L + 1)] at this
      exact this
    have h3 : (K % (3 * L)) * N ≤ 3 * L * N := Nat.mul_le_mul_right N hrK
    have h4 : (3 * L * a) * ((2 * L + 1) * b) = 3 * L * (2 * L + 1) * (b * a) := by
      rw [Nat.mul_comm b a]
      grind
    omega
  have hKN3 := Nat.mul_le_mul_left (3 ^ (Nat.log2 L)) hKN
  have hrearr1 : 3 ^ (Nat.log2 L) * (3 * L * (2 * L + 1) * (b * a)) =
      3 * L * (2 * L + 1) * (b * (a * 3 ^ (Nat.log2 L))) := by grind
  have hrearr2 : 3 * L * (2 * L + 1) * (3 ^ 8 * pooled x p S K N) =
      3 ^ 8 * (3 * L * (2 * L + 1)) * pooled x p S K N := by grind
  rw [Nat.mul_add, hrearr1] at hKN3
  rw [hrearr2] at hmul_ba
  omega

/-! ### Section 4: Fast bitwise 2D telescoping potential engine and sharp `12/25`, `13/28` floors -/

private def packBits (v : Nat → Bool) : Nat → Nat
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

private def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, n + 1 => f lo && checkRange f (lo + 1) n

private theorem checkRange_true (f : Nat → Bool) (lo n : Nat)
    (h : checkRange f lo n = true) : ∀ k, lo ≤ k → k < lo + n → f k = true := by
  induction n generalizing lo with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k hk1 hk2
    by_cases hkeq : k = lo
    · subst hkeq; exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

/-- Bitwise interior Rule 30 step on a `W`-bit row with boundary bits `b0` and `bL`. -/
def stepBit (W r0 : Nat) (b0 bL : Bool) : Nat :=
  let mid := (r0 ^^^ ((r0 >>> 1) ||| (r0 >>> 2))) &&& (2 ^ (W - 2) - 1)
  b0.toNat ||| (mid <<< 1) ||| (bL.toNat <<< (W - 1))

/-- Bitwise encoding of a `2 × W_edge` spatial edge `(e0, e1)` into `< 2^(W_edge + 2)`. -/
def encodeEdgeBit (W_edge e0 e1 : Nat) : Nat :=
  (e0 <<< 2) ||| (e1 &&& 1) ||| (((e1 >>> (W_edge - 1)) &&& 1) <<< 1)

/-- Bitwise check that a `W`-bit word `r` has no window of `L` consecutive zero bits. -/
def noZeroRunBit (W L r : Nat) : Bool :=
  (List.range (W + 1 - L)).all (fun i => ((r >>> i) &&& (2 ^ L - 1)) != 0)

private theorem testBit_two_pow_sub_one (n j : Nat) :
    (2 ^ n - 1).testBit j = decide (j < n) := by
  rw [Nat.testBit_two_pow_sub_one]

private theorem noZeroRunBit_of_noWhiteRun (v : Nat → Bool) (W L : Nat) (hLW : L ≤ W)
    (hno : ∀ i : Nat, i + L ≤ W → ∃ j < L, v (i + j) = true) :
    noZeroRunBit W L (packBits v W) = true := by
  unfold noZeroRunBit
  rw [List.all_eq_true]
  intro lo hmem
  have hlo : lo < W + 1 - L := List.mem_range.mp hmem
  obtain ⟨j, hjL, hjT⟩ := hno lo (by omega)
  have hbit : (((packBits v W >>> lo) &&& (2 ^ L - 1))).testBit j = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, packBits_testBit, testBit_two_pow_sub_one]
    simp [show lo + j < W by omega, hjL, hjT]
  have hne : ((packBits v W >>> lo) &&& (2 ^ L - 1)) ≠ 0 := by
    intro hz; rw [hz, Nat.zero_testBit] at hbit; cases hbit
  exact bne_iff_ne.mpr hne

private theorem stepBit_testBit (W r0 : Nat) (hW : 2 ≤ W) (b0 bL : Bool) (j : Nat) :
    (stepBit W r0 b0 bL).testBit j =
      if j < W then
        if j = 0 then b0
        else if j + 1 = W then bL
        else rule (r0.testBit (j - 1)) (r0.testBit j) (r0.testBit (j + 1))
      else false := by
  unfold stepBit
  dsimp only
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hmid_lt : ((r0 ^^^ ((r0 >>> 1) ||| (r0 >>> 2))) &&& (2 ^ (W - 2) - 1)) < 2 ^ (W - 2) := by
    have hle := Nat.and_le_right (n := r0 ^^^ ((r0 >>> 1) ||| (r0 >>> 2))) (m := 2 ^ (W - 2) - 1)
    have hpos : 0 < 2 ^ (W - 2) := Nat.two_pow_pos (W - 2)
    omega
  have hb_tb : ∀ (b : Bool) (k : Nat), b.toNat.testBit k = (decide (k = 0) && b) := by
    intro b k; cases b <;> cases k with
    | zero => simp [Nat.testBit_zero]
    | succ n =>
      have h1 : 1 < 2 ^ (n + 1) := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      simp [Nat.testBit_lt_two_pow h1]
  by_cases hj : j < W
  · simp only [hj, ite_true]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, hb_tb, decide_true, Bool.true_and, show ¬ (1 ≤ 0) by omega,
        show ¬ (W - 1 ≤ 0) by omega, decide_false, Bool.false_and, Bool.or_false]
    · simp only [hj0, ite_false]
      by_cases hjL : j + 1 = W
      · simp only [hjL, ite_true, hb_tb, show j ≠ 0 by omega, decide_false, Bool.false_and,
          Bool.false_or, show W - 1 ≤ j by omega, show j - (W - 1) = 0 by omega,
          decide_true, Bool.true_and]
        rw [Nat.testBit_and, testBit_two_pow_sub_one]
        simp [show ¬ (j - 1 < W - 2) by omega]
      · simp only [hjL, ite_false, hb_tb, show j ≠ 0 by omega, show ¬ (W - 1 ≤ j) by omega,
          show 1 ≤ j by omega, decide_false, decide_true, Bool.false_and, Bool.true_and,
          Bool.false_or, Bool.or_false]
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
            Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_two_pow_sub_one]
        simp only [show j - 1 < W - 2 by omega, decide_true, Bool.and_true,
          show 1 + (j - 1) = j by omega, show 2 + (j - 1) = j + 1 by omega]
        rw [rule_eq_xor_or]
  · simp only [hj, ite_false, hb_tb, show j ≠ 0 by omega, decide_false, Bool.false_and,
      Bool.false_or, show j - (W - 1) ≠ 0 by omega, Bool.and_false, Bool.or_false]
    rw [Nat.testBit_and, testBit_two_pow_sub_one]
    simp [show ¬ (j - 1 < W - 2) by omega]

private theorem encodeEdgeBit_lt (W_edge e0 e1 : Nat) (h0 : e0 < 2 ^ W_edge) :
    encodeEdgeBit W_edge e0 e1 < 2 ^ (W_edge + 2) := by
  unfold encodeEdgeBit
  have hsh : e0 <<< 2 = e0 * 4 := by rw [Nat.shiftLeft_eq]
  have hpow : 2 ^ (W_edge + 2) = 2 ^ W_edge * 4 := by rw [Nat.pow_add]
  have he0_lt : e0 <<< 2 < 2 ^ (W_edge + 2) := by rw [hsh, hpow]; omega
  have hb0 : e1 &&& 1 < 2 := Nat.lt_of_le_of_lt (Nat.and_le_right (n := e1) (m := 1)) (by decide)
  have hb1 : (e1 >>> (W_edge - 1)) &&& 1 < 2 :=
    Nat.lt_of_le_of_lt (Nat.and_le_right (n := e1 >>> (W_edge - 1)) (m := 1)) (by decide)
  have h12 : (e1 &&& 1) ||| (((e1 >>> (W_edge - 1)) &&& 1) <<< 1) < 4 := by
    have h01 : e1 &&& 1 = 0 ∨ e1 &&& 1 = 1 := by omega
    have h11 : (e1 >>> (W_edge - 1)) &&& 1 = 0 ∨ (e1 >>> (W_edge - 1)) &&& 1 = 1 := by omega
    rcases h01 with hA | hA <;> rcases h11 with hB | hB <;> rw [hA, hB] <;> decide
  have h4le : 4 ≤ 2 ^ (W_edge + 2) := by
    have hpos : 0 < 2 ^ W_edge := Nat.two_pow_pos W_edge
    rw [hpow]; omega
  rw [Nat.or_assoc]
  exact Nat.or_lt_two_pow he0_lt (Nat.lt_of_lt_of_le h12 h4le)

/-- General bitwise 2D space-time telescoping potential theorem:
any checked integer potentials `vt, vs : Nat → Nat` on valid `2 × W` `0^L`-free patches prove
`P * (K * N) ≤ Q * pooled x p S K N + Mt * K + Ms * N` whenever the `(W - 1)`-padded neighborhood
avoids `0^L`. -/
theorem physical_lower_2d (W L P Q Mt Ms : Nat) (hW : 2 ≤ W) (hLW : L ≤ W)
    (vt vs : Nat → Nat)
    (hvt_bnd : ∀ r : Nat, r < 2 ^ W → vt r ≤ Mt)
    (hvs_bnd : ∀ e : Nat, e < 2 ^ (W + 1) → vs e ≤ Ms)
    (hcheck : ∀ r0 : Nat, r0 < 2 ^ W → noZeroRunBit W L r0 = true →
      ∀ b0 bL : Bool,
        let r1 := stepBit W r0 b0 bL
        noZeroRunBit W L r1 = true →
        let mask := 2 ^ (W - 1) - 1
        let eL := encodeEdgeBit (W - 1) (r0 &&& mask) (r1 &&& mask)
        let eR := encodeEdgeBit (W - 1) (r0 >>> 1) (r1 >>> 1)
        P + vt r0 + vs eL ≤ Q * (r0 &&& 1) + vt r1 + vs eR)
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + W - 1) N L) :
    P * (K * N) ≤ Q * pooled x p S K N + Mt * K + Ms * N := by
  let rowEnc (t : Nat) (i : Nat) : Nat :=
    packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) W
  let edgeEnc (t : Nat) (i : Nat) : Nat :=
    encodeEdgeBit (W - 1)
      (packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1))
      (packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1))
  have hrow_lt (t i : Nat) : rowEnc t i < 2 ^ W := packBits_lt _ W
  have hedge_lt (t i : Nat) : edgeEnc t i < 2 ^ (W + 1) := by
    have h := encodeEdgeBit_lt (W - 1)
      (packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1))
      (packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1))
      (packBits_lt _ (W - 1))
    rwa [show W - 1 + 2 = W + 1 by omega] at h
  have hrow_step (t i : Nat) :
      rowEnc (t + 1) i =
        stepBit W (rowEnc t i)
          (evol x (S + t + 1) (p + ↑i))
          (evol x (S + t + 1) (p + ↑i + ↑(W - 1))) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [stepBit_testBit W (rowEnc t i) hW]
    unfold rowEnc
    rw [packBits_testBit]
    by_cases hj : j < W
    · simp only [hj, ite_true]
      by_cases hj0 : j = 0
      · subst hj0; simp [Nat.add_assoc]
      · simp only [hj0, ite_false]
        by_cases hjL : j + 1 = W
        · simp only [hjL, ite_true]
          rw [show j = W - 1 by omega, show S + (t + 1) = S + t + 1 by omega]
        · simp only [hjL, ite_false]
          rw [packBits_testBit, packBits_testBit, packBits_testBit]
          simp only [show j - 1 < W by omega, hj, show j + 1 < W by omega, ite_true]
          rw [show S + (t + 1) = (S + t) + 1 by omega, evol_succ]
          rw [show p + ↑i + ↑j - 1 = p + ↑i + ↑(j - 1) by omega,
              show p + ↑i + ↑j + 1 = p + ↑i + ↑(j + 1) by omega]
    · simp only [hj, ite_false]
  have hrow_ok (t i : Nat) (ht : t ≤ N) (hi : i < K) :
      noZeroRunBit W L (rowEnc t i) = true := by
    apply noZeroRunBit_of_noWhiteRun _ W L hLW
    intro m hm
    obtain ⟨j, hjL, hjT⟩ := hno (S + t) (p + ↑i + ↑m) (by omega) (by omega) (by omega) (by omega)
    rw [show p + ↑i + ↑m + ↑j = p + ↑i + ↑(m + j) by omega] at hjT
    exact ⟨j, hjL, hjT⟩
  have hand_mod : ∀ a m : Nat, a &&& (2 ^ m - 1) = a % 2 ^ m := by
    intro a m; exact Nat.and_two_pow_sub_one_eq_mod a m
  have hcell (t i : Nat) (ht : t < N) (hi : i < K) :
      P + vt (rowEnc t i) + vs (edgeEnc t i) ≤
        Q * (evol x (S + t) (p + ↑i)).toNat + vt (rowEnc (t + 1) i) + vs (edgeEnc t (i + 1)) := by
    have hch := hcheck (rowEnc t i) (hrow_lt t i) (hrow_ok t i (by omega) hi)
      (evol x (S + t + 1) (p + ↑i)) (evol x (S + t + 1) (p + ↑i + ↑(W - 1)))
      (by rw [← hrow_step t i]; exact hrow_ok (t + 1) i (by omega) hi)
    dsimp only at hch
    rw [← hrow_step t i] at hch
    have hbit0 : (rowEnc t i &&& 1) = (evol x (S + t) (p + ↑i)).toNat := by
      have h1 : rowEnc t i &&& 1 = rowEnc t i % 2 := by
        have := hand_mod (rowEnc t i) 1; simp [this]
      rw [h1]
      have htb : (rowEnc t i).testBit 0 = evol x (S + t) (p + ↑i) := by
        unfold rowEnc; rw [packBits_testBit]; simp [show 0 < W by omega]
      rw [Nat.testBit_zero] at htb
      cases hv : evol x (S + t) (p + ↑i) <;> rw [hv] at htb
      · simp at htb; simp [Bool.toNat_false]; omega
      · simp at htb; simp [Bool.toNat_true]; omega
    have hW1 : (W - 1) + 1 = W := by omega
    have heL : encodeEdgeBit (W - 1) (rowEnc t i &&& (2 ^ (W - 1) - 1))
        (rowEnc (t + 1) i &&& (2 ^ (W - 1) - 1)) = edgeEnc t i := by
      rw [hand_mod, hand_mod]
      unfold rowEnc edgeEnc
      have hm0 : packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) W % 2 ^ (W - 1) =
          packBits (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1) := by
        have h := packBits_mod_lo (fun j => evol x (S + t) (p + ↑i + ↑j)) (W - 1)
        rwa [hW1] at h
      have hm1 : packBits (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) W % 2 ^ (W - 1) =
          packBits (fun j => evol x (S + t + 1) (p + ↑i + ↑j)) (W - 1) := by
        have h := packBits_mod_lo (fun j => evol x (S + (t + 1)) (p + ↑i + ↑j)) (W - 1)
        rwa [hW1] at h
      rw [hm0, hm1]
    have heR : encodeEdgeBit (W - 1) (rowEnc t i >>> 1) (rowEnc (t + 1) i >>> 1) =
        edgeEnc t (i + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      unfold rowEnc edgeEnc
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
        rw [show S + (t + 1) = S + t + 1 by omega,
            show p + ↑i + ↑(j + 1) = p + ↑(i + 1) + ↑j by omega]
      rw [hd0, hd1]
    rw [hbit0, heL, heR] at hch
    exact hch
  let rowVt (t k : Nat) : Nat := sumNat (fun i => vt (rowEnc t i)) k
  have hrowVt_le (t k : Nat) : rowVt t k ≤ Mt * k := by
    induction k with
    | zero => simp [rowVt, sumNat]
    | succ k ih =>
      simp only [rowVt, sumNat, Nat.mul_succ] at ih ⊢
      have hvb := hvt_bnd (rowEnc t k) (hrow_lt t k)
      omega
  have hrow_sum (t : Nat) (ht : t < N) :
      P * K + rowVt t K + vs (edgeEnc t 0) ≤
        Q * score (fun j => evol x (S + t) (p + ↑j)) K + rowVt (t + 1) K + vs (edgeEnc t K) := by
    have haux : ∀ k ≤ K,
        P * k + rowVt t k + vs (edgeEnc t 0) ≤
          Q * score (fun j => evol x (S + t) (p + ↑j)) k + rowVt (t + 1) k + vs (edgeEnc t k) := by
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
      have hvs := hvs_bnd (edgeEnc n K) (hedge_lt n K)
      simp only [pooled, Nat.mul_succ, Nat.mul_add]
      omega
  have hfinal := htot N (Nat.le_refl N)
  have hvtN := hrowVt_le N K
  omega

/-! #### Sharp `12/25` certificate for `NoWhiteRun x 6` (`W = 6`, `L = 6`) -/

private def vtM5Chunk : Nat → Nat
  | 0 => 0x7934d579965879e79679e51179e75d79379875a78e798780
  | 1 => 0x70e71e79869a79e79579e50c79e61a79879879a5ca79b480
  | _ => 0

private def vtM5 (i : Nat) : Nat :=
  (vtM5Chunk (i / 32) >>> (6 * (i % 32))) &&& 63

private def vsM5Chunk : Nat → Nat
  | 0 => 0x71c7175cd5cc5565575c94927cf7cf38e38b559552200300
  | 1 => 0x69768840e40a6927d22cc2c77de7d950e50d7d475d043005
  | 2 => 0x71970d4d350f69279240f40c7d37d54433cc5d25d200030c
  | 3 => 0x55554665765365279230e3097de7d94ce4cd7d475d30c000
  | _ => 0

private def vsM5 (i : Nat) : Nat :=
  (vsM5Chunk (i / 32) >>> (6 * (i % 32))) &&& 63

private def checkPatch6 (r0 : Nat) (b0 bL : Bool) : Bool :=
  let r1 := stepBit 6 r0 b0 bL
  if !noZeroRunBit 6 6 r1 then true else
  let eL := encodeEdgeBit 5 (r0 &&& 31) (r1 &&& 31)
  let eR := encodeEdgeBit 5 (r0 >>> 1) (r1 >>> 1)
  decide (12 + vtM5 r0 + vsM5 eL ≤ 25 * (r0 &&& 1) + vtM5 r1 + vsM5 eR)

private def checkRow6 (r0 : Nat) : Bool :=
  if !noZeroRunBit 6 6 r0 then true else
  checkPatch6 r0 false false && checkPatch6 r0 false true &&
  checkPatch6 r0 true false && checkPatch6 r0 true true

private theorem vtM5_bnd_chk : checkRange (fun r => decide (vtM5 r ≤ 30)) 0 64 = true := by
  decide +kernel

private theorem vsM5_bnd_chk : checkRange (fun e => decide (vsM5 e ≤ 31)) 0 128 = true := by
  decide +kernel

private theorem certM5_chk : checkRange checkRow6 0 64 = true := by
  decide +kernel

/-- Sharp `12/25` bulk floor under local `0^6` exclusion (`NoWhiteRunOn` on `[p, p + K + 5)`). -/
theorem bulk_lower_no_six_whites_local (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 5) N 6) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N := by
  refine physical_lower_2d 6 6 12 25 30 31 (by decide) (by decide) vtM5 vsM5 ?_ ?_ ?_ x p S K N hno
  · intro r hr
    exact of_decide_eq_true (checkRange_true _ 0 64 vtM5_bnd_chk r (Nat.zero_le r) hr)
  · intro e he
    exact of_decide_eq_true (checkRange_true _ 0 128 vsM5_bnd_chk e (Nat.zero_le e) he)
  · intro r0 hr0 hok0 b0 bL
    dsimp only
    intro hok1
    have h := checkRange_true checkRow6 0 64 certM5_chk r0 (Nat.zero_le r0) hr0
    unfold checkRow6 at h
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    have hp : checkPatch6 r0 b0 bL = true := by
      cases b0 <;> cases bL
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    unfold checkPatch6 at hp
    dsimp only at hp
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ite_false] at hp
    exact of_decide_eq_true hp

/-- Sharp `12/25` bulk floor under `NoWhiteRun x 6` (attained by `wave25Row`). -/
theorem bulk_lower_no_six_whites (x : Int → Bool) (hno : NoWhiteRun x 6) (p : Int) (S K N : Nat) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N :=
  bulk_lower_no_six_whites_local x p S K N (fun t i _ _ _ _ => hno t i)

/-! #### Attaining `12/25` orbit: the 25-site shift-10 travelling wave `wave25Row` -/

/-- 25-site shift-10 travelling wave (`1100000100101000111110110`), attaining `12/25`. -/
def wave25Row (p : Int) : Bool := (0b0110111110001010010000011 : Nat).testBit (p % 25).toNat

private def wave25Bits : Nat := 0b0110111110001010010000011

private theorem wave25Row_eq (p : Int) : wave25Row p = wave25Bits.testBit (p % 25).toNat := rfl

private theorem wave25_step_fin : ∀ i : Fin 25,
    rule (wave25Bits.testBit ((i.val + 24) % 25))
         (wave25Bits.testBit i.val)
         (wave25Bits.testBit ((i.val + 1) % 25)) =
      wave25Bits.testBit ((i.val + 10) % 25) := by decide +kernel

private theorem wave25_one_step (p : Int) :
    rule (wave25Row (p - 1)) (wave25Row p) (wave25Row (p + 1)) = wave25Row (p + 10) := by
  simp only [wave25Row_eq]
  have hr : 0 ≤ p % 25 ∧ p % 25 < 25 :=
    ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
  let m : Fin 25 := ⟨(p % 25).toNat, by omega⟩
  have hm : (p % 25).toNat = m.val := rfl
  have hm1 : ((p - 1) % 25).toNat = (m.val + 24) % 25 := by omega
  have hp1 : ((p + 1) % 25).toNat = (m.val + 1) % 25 := by omega
  have hp10 : ((p + 10) % 25).toNat = (m.val + 10) % 25 := by omega
  rw [hm1, hm, hp1, hp10]
  exact wave25_step_fin m

private theorem wave25_evol (t : Nat) (p : Int) :
    evol wave25Row t p = wave25Row (p + 10 * t) := by
  induction t generalizing p with
  | zero => simp [evol_zero]
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1)]
    have h1 : p - 1 + 10 * ↑t = (p + 10 * ↑t) - 1 := by omega
    have h2 : p + 1 + 10 * ↑t = (p + 10 * ↑t) + 1 := by omega
    rw [h1, h2, wave25_one_step]
    congr 1; omega

/-- `wave25Row` has temporal period `5`. -/
theorem wave25_period_five (t : Nat) (p : Int) :
    evol wave25Row (t + 5) p = evol wave25Row t p := by
  rw [wave25_evol, wave25_evol]
  simp only [wave25Row_eq]
  have hmod : (p + 10 * ↑(t + 5)) % 25 = (p + 10 * ↑t) % 25 := by omega
  rw [hmod]

private theorem wave25_no_six_fin : ∀ i : Fin 25,
    (List.range 6).any (fun j => wave25Bits.testBit ((i.val + j) % 25)) = true := by
  decide +kernel

/-- `wave25Row` avoids `0^6` everywhere. -/
theorem wave25_no_six_whites : NoWhiteRun wave25Row 6 := by
  intro t i
  have hr : 0 ≤ (i + 10 * (t : Int)) % 25 ∧ (i + 10 * (t : Int)) % 25 < 25 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  let m : Fin 25 := ⟨((i + 10 * (t : Int)) % 25).toNat, by omega⟩
  have h := List.any_eq_true.mp (wave25_no_six_fin m)
  rcases h with ⟨j, hjmem, hjT⟩
  refine ⟨j, List.mem_range.mp hjmem, ?_⟩
  rw [wave25_evol, wave25Row_eq]
  have hmod : ((i + ↑j + 10 * ↑t) % 25).toNat = (m.val + j) % 25 := by
    dsimp only [m]; omega
  rw [hmod]; exact hjT

private theorem wave25_block_sum : ∀ r : Fin 25,
    score (fun j => wave25Bits.testBit ((r.val + j) % 25)) 25 = 12 := by decide +kernel

/-- `wave25Row` attains exact bulk density `12/25` on every `25a × N` rectangle. -/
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
        rw [wave25Row_eq]
        rw [show ((q + ↑j) % 25).toNat = (m.val + j) % 25 by dsimp [m]; omega]
      have htail : score (fun j => wave25Row (q + ↑(25 + j))) (25 * a) =
          score (fun j => wave25Row (q + 25 + j)) (25 * a) := by
        apply score_congr; intro j _; rw [show q + ↑(25 + j) = q + 25 + ↑j by omega]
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

/-! #### Sharp `13/28` certificate for `NoWhiteRun x 8` (`W = 10`, `L = 8`, runs up to `7`) -/

private def vtM7Chunk : Nat → Nat
  | 0 => 0x9a58a4c72927cf2b22cf294ccaebb2cb2ca3cf37e1000000
  | 1 => 0xc32cf3ce9ce8a33793cb2ae4beeb66ae7cb2caf7c9ce4ca2
  | 2 => 0xc30915bf3cf2ca562dcda702c20cf3cf3ce59acca4cf2cd8
  | 3 => 0x873bddcf2921cb2cdfc9dcdecf2963c9fc9ec73754aae7da
  | 4 => 0xa5bcdfcb39e7aa8766cdccdaca7b21a5acedb2d7e7cdebc6
  | 5 => 0x5a670eca4cf1cef963aa8be6b6ecf3cf374ac2cca9c32ae1
  | 6 => 0x91dab0c70b65b2fa32cb1b73cf3cf3cf2bf2cf39219268cd
  | 7 => 0x7b2a2a8e1cddcad754cd8a1b9f3b2bcb3cb2c64cb2cb2c25
  | 8 => 0x9a4be2caccadcf3bb3c9e98bc289aecf394baaccebcb2c80
  | 9 => 0xbed92eca4cf0a1fa22c959e7a25cdfcab8e2cebca6ca9ce1
  | 10 => 0x931994cb2cefc2a756ca1c97b5ece7cf0ca2ca9965ceccde
  | 11 => 0x8ac969cb2cebbf2ce3cea994b2d925ca29cecee8a3cad89a
  | 12 => 0x9f181c965ae4cf29a1ce0909a6daaace18d7ca9ce2ca5880
  | 13 => 0x933cf2bb07a09e1852cabcadb60b29ce2960bb35d2ca9410
  | 14 => 0xc3391a79a965aae6d5cf38879e79eac56897adca60b32ad3
  | 15 => 0xcafa1dcb28d9baea17b2eca38a0c73cedce2ab2c689e98de
  | 16 => 0x9a7967c728e3b6c915cf2c97ceabb2ceccefa6d65acf3000
  | 17 => 0xc32a69ce999b9f2919cb2ceca6999fcb2965cf0cddc65ca2
  | 18 => 0xcf3bdb8a5cf2c215ebcda746c60cf3cf3cdfb33c9fcb1cd9
  | 19 => 0x72cbddcf2921b33c1cbda991c32cf3b9b8ceaecceaaae81a
  | 20 => 0xa9ccdfcb3cf3cf1a72c19c99a5ece8adc95ecb2af3cdea40
  | 21 => 0x8b370eca4cb0cae922963c27cf3c71b2ccdfcb0b23c33ba3
  | 22 => 0x95ea72cf1ba3c33a73cafbf3beebefced8239e799e8a478d
  | 23 => 0xcb3c73cb2958b2e755c59ade9b2cf3af2cb2ce6a68cf3c25
  | 24 => 0x9b3933caba61cb2972cdfc98ca8cf2cf1cdaae4ca4cb2ac0
  | 25 => 0xbed924ca5cf2caacedc959e7a25cdecaecb1cefbe2c29ce1
  | 26 => 0x9f3ce2aefbe8aa3ae5ca1887c21c24cf0ca1ce9cf3ceba13
  | 27 => 0x8ac9aacb291ec32a18caaa55cb3cb3ca2cdabb08a3cad89a
  | 28 => 0x9f17dbcb2cf3cb2cedc1db52a6dcf3ce18d4ca9bdeca5840
  | 29 => 0x933a68cf0c72ca6ca4cabc27ca8cf0ce1cf0cb2613ca6b2c
  | 30 => 0xc33ca8920a69aaea22cf3cd8caf7ddce5ce9c62ca9b73ad3
  | 31 => 0xbb3ca7cb1ce5a2e914baebe09a4c73ca7ce3c728d3cafc26
  | _ => 0

private def vtM7 (i : Nat) : Nat :=
  (vtM7Chunk (i / 32) >>> (6 * (i % 32))) &&& 63

private def vsM7Chunk : Nat → Nat
  | 0 => 0xa58a658606d4a68a6754b5cea1aa6648b4cd000000000000
  | 1 => 0x98c9cc7cc8205a38565553cea20a287156db5a359900f002
  | 2 => 0xa68a688856db7216115d151fa28a283891c98d67537de711
  | 3 => 0xa579d77de959a5ca5671e75e9a59a630b24999fa685401c0
  | 4 => 0xa22a6579e7de664a1645b4a4a4e88e7d779e99fa56500540
  | 5 => 0xa279a27df4dc7e069175f65ba539d34805808e4923105143
  | 6 => 0xa4da4f5c66406124675cf6cda58a5739a69a6df69e1c0081
  | 7 => 0xa54a4e58d6d99679d95062cda1895775a9a6a17a5761061c
  | 8 => 0xa58a696cf6dc85a9de51252089292348d68075a8e32802c0
  | 9 => 0x59785f7697d474d5ce18c28c8ce94b44c2c94563206d069c
  | 10 => 0x8077639e59a67da7a90041cb916a6986485a797a6869f699
  | 11 => 0x90f90e348344a68a689179208da82338034ca23a220803cf
  | 12 => 0xa65a266d86cda29a1a3de3dfa1aa2630048e85a71a240240
  | 13 => 0x5d758c68e69c4d34d359565285e84e78a61889996671b554
  | 14 => 0x9ce9ce5456427d97e88238229d09d0a24a1a6d89a3618618
  | 15 => 0xa49a4288e70768f61e71a75e9d5a2148b442a28a1d28c280
  | 16 => 0xa1d9666c06cd5da92234d34ca1fa1c8d48dd5dd5d9600600
  | 17 => 0x64d5a94684296946625db722a64a5e7978e9823819280292
  | 18 => 0x893a1b7157005124d218628691992955065aa288a460e60b
  | 19 => 0xa23a6381499d658a2976395674d75e28429151252024b3cf
  | 20 => 0x9a29a379b790a29a1a39e39fa19a254455d3a69929758758
  | 21 => 0x55554a44b4996146135195d6a65a554402cb9199a675d596
  | 22 => 0x8c88485c45c071772640f40e9da9da69668c51479f000000
  | 23 => 0xa47a408cb6c68597e785b85fa16a628197d0a69a5e28c240
  | 24 => 0xa50a5268a78b75e7df4114538e88997175d39e26df200180
  | 25 => 0xa16a566d274870c6cc28d255a619e46d459545b924149584
  | 26 => 0x80884a5c66407145692423c0a56a552d45d4a67a261c3084
  | 27 => 0xa55a4f7d89649a4a153c618d8cd80c206452a19a593c73d3
  | 28 => 0x85d790a15a524e54e56144d48a27933862d69cc862346346
  | 29 => 0xa57a1851068b5c75c13cc3cca27a2844a348962a28582242
  | 30 => 0x90988980c8608a7a5a8e379ca1ba0ea60a568d889e14514d
  | 31 => 0x9400007194927d965a3cf2cfa55a6055d3d0a60a636a269e
  | 32 => 0x91896589084f8e38da5188e9a58a2728034d9daa19000000
  | 33 => 0xa4ea4d8d09cd7167e5492492a60a602495147a87a8510552
  | 34 => 0xa27a276d47547dc7e81c4352a68a5b65e65f86389861a61d
  | 35 => 0x8a28975ce61c81b81a3d449191f90f4c2351999a6751144d
  | 36 => 0xa19a5679d79a7d47e41d535fa53a536937937e29943c068d
  | 37 => 0x82086075f8e83447166a295a8908a138038d61662420938d
  | 38 => 0x9cc9e8924a254cd4dd14734d8549a78a589b55182300034d
  | 39 => 0xa56a566d16cda68a68507510a1996268d69aa28a27003352
  | 40 => 0x9508d0914a1585789844c48d9e89d979168da666e83c734d
  | 41 => 0x7197597a581b7cf78f49c464a619e4757618357860559994
  | 42 => 0x98b9ce912a0d6134695d174fa57a56729a69965924961822
  | 43 => 0xa13a0d28140d9679d98d569c8927d130955581185134134d
  | 44 => 0xa669987907cd76776765751791e80f3033537825d800034d
  | 45 => 0x78c74d6508107517516106109a59a97d875781d8e8992652
  | 46 => 0xa0d98d70875c69f8528a275ba5ca4f61660d91e8e444c454
  | 47 => 0x7c00008a271c8d97603d1351a4fa5a4d334da65a68355351
  | 48 => 0xa1f9687cd7da55a8a26dc6db82081d71371c5dd5d9440440
  | 49 => 0xa0d96989d85e65462238f4d6a23a1d74e8a086485a58d59f
  | 50 => 0x893a1b6d56c05d25d2555655a19a2944d557a668a260e60b
  | 51 => 0xa23a6359471d698a69765958a17a2854f55c51252034d3cf
  | 52 => 0xa65a666d86cda29a1a39d39ea1aa267d3961a2992948d48d
  | 53 => 0x5d85cd7d882654d54c4124cf89f88f80d6599199a634d186
  | 54 => 0xa4e9ce95294e71772671b71aa55a5569668c51479f34d000
  | 55 => 0xa4da4090d7078597e748e492a17a6354e505a68a5d34d301
  | 56 => 0xa50a528d39d475e7df40e4508e88996134cf9e26df34d140
  | 57 => 0xa16a56691707a59a1949c464a609e49e18a23988613927cd
  | 58 => 0xa0da4f78d8076d45295d2750a1aa193556159a79668df7a0
  | 59 => 0xa55a4f54e6da9a9a1a89865fa189576978e3a19a5934d34d
  | 60 => 0xa6899b6cd70a8a78a7a66926a289195cf51fa4d8a334d346
  | 61 => 0xa57a1889ea1974d7474d04d0a27a28797696962a289d3693
  | 62 => 0xa0d98d80d8607268d98e479da22a15512508a63a2948d495
  | 63 => 0xa400009a371c79961a7db6dba4fa5a49930ca62a655df5db
  | _ => 0

private def vsM7 (i : Nat) : Nat :=
  (vsM7Chunk (i / 32) >>> (6 * (i % 32))) &&& 63

private def checkPatch10 (r0 : Nat) (b0 bL : Bool) : Bool :=
  let r1 := stepBit 10 r0 b0 bL
  if !noZeroRunBit 10 8 r1 then true else
  let eL := encodeEdgeBit 9 (r0 &&& 511) (r1 &&& 511)
  let eR := encodeEdgeBit 9 (r0 >>> 1) (r1 >>> 1)
  decide (13 + vtM7 r0 + vsM7 eL ≤ 28 * (r0 &&& 1) + vtM7 r1 + vsM7 eR)

private def checkRow10 (r0 : Nat) : Bool :=
  if !noZeroRunBit 10 8 r0 then true else
  checkPatch10 r0 false false && checkPatch10 r0 false true &&
  checkPatch10 r0 true false && checkPatch10 r0 true true

private theorem vtM7_bnd_chk : checkRange (fun r => decide (vtM7 r ≤ 51)) 0 1024 = true := by
  decide +kernel

private theorem vsM7_bnd_chk : checkRange (fun e => decide (vsM7 e ≤ 41)) 0 2048 = true := by
  decide +kernel

private theorem certM7_chk : checkRange checkRow10 0 1024 = true := by
  decide +kernel

/-- Sharp `13/28` bulk floor under local `0^8` exclusion (`NoWhiteRunOn` on `[p, p + K + 9)`).
Covers white runs up to length `7` and is attained by `ether7Row`. -/
theorem bulk_lower_no_eight_whites_local (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 9) N 8) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N := by
  refine physical_lower_2d 10 8 13 28 51 41 (by decide) (by decide) vtM7 vsM7
    ?_ ?_ ?_ x p S K N hno
  · intro r hr
    exact of_decide_eq_true (checkRange_true _ 0 1024 vtM7_bnd_chk r (Nat.zero_le r) hr)
  · intro e he
    exact of_decide_eq_true (checkRange_true _ 0 2048 vsM7_bnd_chk e (Nat.zero_le e) he)
  · intro r0 hr0 hok0 b0 bL
    dsimp only
    intro hok1
    have h := checkRange_true checkRow10 0 1024 certM7_chk r0 (Nat.zero_le r0) hr0
    unfold checkRow10 at h
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    have hp : checkPatch10 r0 b0 bL = true := by
      cases b0 <;> cases bL
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    unfold checkPatch10 at hp
    dsimp only at hp
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ite_false] at hp
    exact of_decide_eq_true hp

/-- Sharp `13/28` bulk floor under `NoWhiteRun x 8` (attained by `ether7Row`). -/
theorem bulk_lower_no_eight_whites (x : Int → Bool) (hno : NoWhiteRun x 8)
    (p : Int) (S K N : Nat) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N :=
  bulk_lower_no_eight_whites_local x p S K N (fun t i _ _ _ _ => hno t i)

/-! #### Attaining `13/28` orbit: `ether7Row` built on `Rule30Ether.ether` -/

/-- Full-line `7 × 4` Rule 30 ether initial row from `Rule30Ether.ether`. -/
def ether7Row (p : Int) : Bool := Rule30Ether.ether (p % 7).toNat 0

private theorem ether7_evol (t : Nat) (p : Int) :
    evol ether7Row t p = Rule30Ether.ether (p % 7).toNat t := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1)]
    have hr : 0 ≤ p % 7 ∧ p % 7 < 7 :=
      ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
    have hm1 : ((p - 1) % 7).toNat = ((p % 7).toNat + 6) % 7 := by omega
    have hp1 : ((p + 1) % 7).toNat = ((p % 7).toNat + 1) % 7 := by omega
    rw [Rule30Ether.ether_rule (p % 7).toNat t]
    rw [Rule30Ether.ether_congr (j := ((p - 1) % 7).toNat) (j' := (p % 7).toNat + 6)
          (by rw [hm1, Nat.mod_mod]) rfl,
        Rule30Ether.ether_congr (j := ((p + 1) % 7).toNat) (j' := (p % 7).toNat + 1)
          (by rw [hp1, Nat.mod_mod]) rfl]

/-- `ether7Row` has temporal period `4`. -/
theorem ether7_period_four (t : Nat) (p : Int) :
    evol ether7Row (t + 4) p = evol ether7Row t p := by
  rw [ether7_evol, ether7_evol]
  exact Rule30Ether.ether_congr rfl (by omega)

private theorem ether7_no_seven_fin : ∀ t : Fin 4, ∀ i : Fin 7,
    (List.range 7).any (fun j => Rule30Ether.ether (i.val + j) t.val) = true := by
  decide +kernel

/-- `ether7Row` avoids `0^7` (and hence `0^8`) everywhere. -/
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
  rw [Rule30Ether.ether_congr (j := ((i + ↑j) % 7).toNat) (j' := mp.val + j)
        (φ := t) (φ' := mt.val) (by dsimp [mp]; omega) (by dsimp [mt]; omega)]
  exact hjT

private theorem ether7_four_row_sum : ∀ s : Fin 4, ∀ r : Fin 7,
    score (fun j => Rule30Ether.ether (r.val + j) s.val) 7 +
    score (fun j => Rule30Ether.ether (r.val + j) (s.val + 1)) 7 +
    score (fun j => Rule30Ether.ether (r.val + j) (s.val + 2)) 7 +
    score (fun j => Rule30Ether.ether (r.val + j) (s.val + 3)) 7 = 13 := by
  decide +kernel

/-- `ether7Row` attains exact bulk density `13/28` on every `7a × 4b` rectangle. -/
theorem ether7_attains (p : Int) (S a b : Nat) :
    pooled ether7Row p S (7 * a) (4 * b) = 13 * a * b := by
  have hrow7 (t : Nat) (q : Int) :
      score (fun j => evol ether7Row t (q + j)) (7 * a) =
        a * score (fun j => Rule30Ether.ether ((q % 7).toNat + j) (t % 4)) 7 := by
    induction a generalizing q with
    | zero => simp [score]
    | succ a ih =>
      rw [show 7 * (a + 1) = 7 + 7 * a by omega, score_append]
      have hr : 0 ≤ q % 7 ∧ q % 7 < 7 :=
        ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
      have h7 : score (fun j => evol ether7Row t (q + j)) 7 =
          score (fun j => Rule30Ether.ether ((q % 7).toNat + j) (t % 4)) 7 := by
        apply score_congr; intro j _
        rw [ether7_evol]
        exact Rule30Ether.ether_congr (by omega) (by omega)
      have htail : score (fun j => evol ether7Row t (q + ↑(7 + j))) (7 * a) =
          score (fun j => evol ether7Row t (q + 7 + j)) (7 * a) := by
        apply score_congr; intro j _; rw [show q + ↑(7 + j) = q + 7 + ↑j by omega]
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
    have hc : ∀ k : Nat,
        score (fun j => Rule30Ether.ether ((p % 7).toNat + j) ((S + (4 * b + k)) % 4)) 7 =
        score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + k)) 7 := by
      intro k; apply score_congr; intro j _
      exact Rule30Ether.ether_congr rfl (by dsimp [ms]; omega)
    have hc0 : score (fun j => Rule30Ether.ether ((p % 7).toNat + j) ((S + 4 * b) % 4)) 7 =
        score (fun j => Rule30Ether.ether (mp.val + j) ms.val) 7 := rfl
    have hc1 := hc 1
    have hc2 : score (fun j => Rule30Ether.ether ((p % 7).toNat + j)
        ((S + (4 * b + 1 + 1)) % 4)) 7 =
        score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + 2)) 7 := by
      simpa [Nat.add_assoc] using hc 2
    have hc3 : score (fun j => Rule30Ether.ether ((p % 7).toNat + j)
        ((S + (4 * b + 1 + 1 + 1)) % 4)) 7 =
        score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + 3)) 7 := by
      simpa [Nat.add_assoc] using hc 3
    rw [hc0, hc1, hc2, hc3]
    have hsum := ether7_four_row_sum ms mp
    have hfac : a * score (fun j => Rule30Ether.ether (mp.val + j) ms.val) 7 +
        a * score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + 1)) 7 +
        a * score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + 2)) 7 +
        a * score (fun j => Rule30Ether.ether (mp.val + j) (ms.val + 3)) 7 = a * 13 := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsum]
    have hmul : 13 * a * (b + 1) = 13 * a * b + a * 13 := by grind
    omega

/-! #### Strict drop below `13/28`: the 23-site 6-tick shift-2 wave `ring23Row` (`21/46`) -/

private def ring23Rows : Array Nat := #[
  0x001351, 0x403d5b, 0x604548, 0x30ed7d, 0x192505, 0x6ffd8d]

private def ring23Cell (t : Nat) (p : Int) : Bool :=
  (ring23Rows[t % 6]!).testBit ((p + 2 * ↑(t / 6)) % 23).toNat

/-- 23-site periodic orbit (`10001010110010000000000`, period `138`), avoiding `0^11`
with exact bulk density `21/46 < 13/28`. -/
def ring23Row (p : Int) : Bool := (0x001351 : Nat).testBit (p % 23).toNat

private theorem ring23_step_fin : ∀ r : Fin 6, ∀ i : Fin 23,
    rule ((ring23Rows[r.val]!).testBit ((i.val + 22) % 23))
         ((ring23Rows[r.val]!).testBit i.val)
         ((ring23Rows[r.val]!).testBit ((i.val + 1) % 23)) =
      if r.val < 5 then (ring23Rows[r.val + 1]!).testBit i.val
      else (ring23Rows[0]!).testBit ((i.val + 2) % 23) := by decide +kernel

private theorem ring23_evol (t : Nat) (p : Int) :
    evol ring23Row t p = ring23Cell t p := by
  induction t generalizing p with
  | zero => simp [evol_zero, ring23Row, ring23Cell, ring23Rows]
  | succ t ih =>
    rw [evol_succ, ih (p - 1), ih p, ih (p + 1)]
    unfold ring23Cell
    let q : Int := p + 2 * ↑(t / 6)
    have hr : 0 ≤ q % 23 ∧ q % 23 < 23 :=
      ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
    let mr : Fin 6 := ⟨t % 6, Nat.mod_lt t (by decide)⟩
    let mp : Fin 23 := ⟨(q % 23).toNat, by omega⟩
    have hm1 : ((p - 1 + 2 * ↑(t / 6)) % 23).toNat = (mp.val + 22) % 23 := by
      dsimp [mp, q]; omega
    have hm0 : ((p + 2 * ↑(t / 6)) % 23).toNat = mp.val := rfl
    have hp1 : ((p + 1 + 2 * ↑(t / 6)) % 23).toNat = (mp.val + 1) % 23 := by
      dsimp [mp, q]; omega
    have hstep := ring23_step_fin mr mp
    dsimp only [mr] at hstep
    rw [hm1, hm0, hp1, hstep]
    by_cases h5 : t % 6 < 5
    · simp only [h5, ite_true]
      have hmod : (t + 1) % 6 = t % 6 + 1 := by omega
      have hdiv : (t + 1) / 6 = t / 6 := by omega
      rw [hmod, hdiv]
    · simp only [h5, ite_false]
      have hmod : (t + 1) % 6 = 0 := by omega
      have hdiv : (t + 1) / 6 = t / 6 + 1 := by omega
      rw [hmod, hdiv]
      congr 1; dsimp [mp, q]; omega

/-- `ring23Row` has temporal period `138`. -/
theorem ring23_period (t : Nat) (p : Int) :
    evol ring23Row (t + 138) p = evol ring23Row t p := by
  rw [ring23_evol, ring23_evol]
  unfold ring23Cell
  have hm : (t + 138) % 6 = t % 6 := by omega
  have hd : (t + 138) / 6 = t / 6 + 23 := by omega
  rw [hm, hd]
  congr 1; omega

private theorem ring23_no_eleven_fin : ∀ r : Fin 6, ∀ i : Fin 23,
    (List.range 11).any (fun j => (ring23Rows[r.val]!).testBit ((i.val + j) % 23)) = true := by
  decide +kernel

/-- `ring23Row` avoids `0^11` everywhere (its longest white run has length `10`). -/
theorem ring23_no_eleven_whites : NoWhiteRun ring23Row 11 := by
  intro t i
  let q : Int := i + 2 * ↑(t / 6)
  have hr : 0 ≤ q % 23 ∧ q % 23 < 23 :=
    ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
  let mr : Fin 6 := ⟨t % 6, Nat.mod_lt t (by decide)⟩
  let mp : Fin 23 := ⟨(q % 23).toNat, by omega⟩
  have h := List.any_eq_true.mp (ring23_no_eleven_fin mr mp)
  rcases h with ⟨j, hjmem, hjT⟩
  refine ⟨j, List.mem_range.mp hjmem, ?_⟩
  rw [ring23_evol]
  unfold ring23Cell
  have hmod : ((i + ↑j + 2 * ↑(t / 6)) % 23).toNat = (mp.val + j) % 23 := by
    dsimp [mp, q]; omega
  rw [hmod]; exact hjT

private theorem ring23_row_sums :
    score (fun j => (ring23Rows[0]!).testBit (j % 23)) 23 = 6 ∧
    score (fun j => (ring23Rows[1]!).testBit (j % 23)) 23 = 11 ∧
    score (fun j => (ring23Rows[2]!).testBit (j % 23)) 23 = 7 ∧
    score (fun j => (ring23Rows[3]!).testBit (j % 23)) 23 = 14 ∧
    score (fun j => (ring23Rows[4]!).testBit (j % 23)) 23 = 8 ∧
    score (fun j => (ring23Rows[5]!).testBit (j % 23)) 23 = 17 := by decide +kernel

private theorem ring23_six_row_sum : ∀ s : Fin 6, ∀ r : Fin 23,
    score (fun j => (ring23Rows[s.val]!).testBit ((r.val + j) % 23)) 23 +
    score (fun j => (ring23Rows[(s.val + 1) % 6]!).testBit ((r.val + j) % 23)) 23 +
    score (fun j => (ring23Rows[(s.val + 2) % 6]!).testBit ((r.val + j) % 23)) 23 +
    score (fun j => (ring23Rows[(s.val + 3) % 6]!).testBit ((r.val + j) % 23)) 23 +
    score (fun j => (ring23Rows[(s.val + 4) % 6]!).testBit ((r.val + j) % 23)) 23 +
    score (fun j => (ring23Rows[(s.val + 5) % 6]!).testBit ((r.val + j) % 23)) 23 = 63 := by
  decide +kernel

private theorem ring23_shift_invar : ∀ k : Fin 6, ∀ r : Fin 23,
    score (fun j => (ring23Rows[k.val]!).testBit ((r.val + j) % 23)) 23 =
    score (fun j => (ring23Rows[k.val]!).testBit (j % 23)) 23 := by decide +kernel

/-- `ring23Row` has exact bulk density `63 / 138 = 21 / 46 < 13 / 28` on every `23a × 6b`
rectangle, showing that `13/28` is not a universal floor for periodic Rule 30 evolutions. -/
theorem ring23_attains (p : Int) (S a b : Nat) :
    pooled ring23Row p S (23 * a) (6 * b) = 63 * a * b := by
  have hrow23 (t : Nat) (q : Int) :
      score (fun j => evol ring23Row t (q + j)) (23 * a) =
        a * score (fun j => (ring23Rows[t % 6]!).testBit (j % 23)) 23 := by
    induction a generalizing q with
    | zero => simp [score]
    | succ a ih =>
      rw [show 23 * (a + 1) = 23 + 23 * a by omega, score_append]
      let u : Int := q + 2 * ↑(t / 6)
      have hr : 0 ≤ u % 23 ∧ u % 23 < 23 :=
        ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
      let mk : Fin 6 := ⟨t % 6, Nat.mod_lt t (by decide)⟩
      let mr : Fin 23 := ⟨(u % 23).toNat, by omega⟩
      have h23 : score (fun j => evol ring23Row t (q + j)) 23 =
          score (fun j => (ring23Rows[t % 6]!).testBit (j % 23)) 23 := by
        rw [← ring23_shift_invar mk mr]
        apply score_congr; intro j _
        rw [ring23_evol]; unfold ring23Cell
        congr 1; dsimp [mr, u]; omega
      have htail : score (fun j => evol ring23Row t (q + ↑(23 + j))) (23 * a) =
          score (fun j => evol ring23Row t (q + 23 + j)) (23 * a) := by
        apply score_congr; intro j _; rw [show q + ↑(23 + j) = q + 23 + ↑j by omega]
      rw [h23, htail, ih (q + 23), Nat.succ_mul]; omega
  induction b with
  | zero => simp [pooled]
  | succ b ih =>
    rw [show 6 * (b + 1) = 6 * b + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [pooled, ih]
    rw [hrow23, hrow23, hrow23, hrow23, hrow23, hrow23]
    let ms : Fin 6 := ⟨(S + 6 * b) % 6, Nat.mod_lt _ (by decide)⟩
    have hm0 : (S + 6 * b) % 6 = ms.val := rfl
    have hm1 : (S + (6 * b + 1)) % 6 = (ms.val + 1) % 6 := by dsimp [ms]; omega
    have hm2 : (S + (6 * b + 1 + 1)) % 6 = (ms.val + 2) % 6 := by dsimp [ms]; omega
    have hm3 : (S + (6 * b + 1 + 1 + 1)) % 6 = (ms.val + 3) % 6 := by dsimp [ms]; omega
    have hm4 : (S + (6 * b + 1 + 1 + 1 + 1)) % 6 = (ms.val + 4) % 6 := by dsimp [ms]; omega
    have hm5 : (S + (6 * b + 1 + 1 + 1 + 1 + 1)) % 6 = (ms.val + 5) % 6 := by dsimp [ms]; omega
    rw [hm0, hm1, hm2, hm3, hm4, hm5]
    have hsum := ring23_six_row_sum ms ⟨0, by decide⟩
    simp only [Nat.zero_add] at hsum
    have hfac :
        a * score (fun j => (ring23Rows[ms.val]!).testBit (j % 23)) 23 +
        a * score (fun j => (ring23Rows[(ms.val + 1) % 6]!).testBit (j % 23)) 23 +
        a * score (fun j => (ring23Rows[(ms.val + 2) % 6]!).testBit (j % 23)) 23 +
        a * score (fun j => (ring23Rows[(ms.val + 3) % 6]!).testBit (j % 23)) 23 +
        a * score (fun j => (ring23Rows[(ms.val + 4) % 6]!).testBit (j % 23)) 23 +
        a * score (fun j => (ring23Rows[(ms.val + 5) % 6]!).testBit (j % 23)) 23 =
        a * 63 := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsum]
    have hmul : 63 * a * (b + 1) = 63 * a * b + a * 63 := by grind
    omega

/-! ### Section 5: Bulk floors west of any two `P`-periodic columns (`Rule30PairedColumnRuns`) -/

private theorem paired_columns_no_white_run (x : Int → Bool) (P : Nat) (hP : 2 ≤ P) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t + P) c)
    (h1 : ∀ t, evol x t (c + 1) = evol x (t + P) (c + 1))
    (hnz : ∃ t, evol x t c = true) (t : Nat) (i : Int) (hi : i + (2 * P - 1 : Int) ≤ c) :
    ∃ j : Nat, j < 2 * P - 1 ∧ evol x t (i + j) = true := by
  refine Classical.byContradiction fun no => ?_
  let y : Int → Bool := fun q => evol x t (q + c)
  have htr : ∀ s q, evol y s q = evol x (t + s) (q + c) := by
    intro s
    induction s with
    | zero => intro q; rfl
    | succ s ih =>
      intro q
      rw [evol_succ, Nat.add_succ, evol_succ, ih (q - 1), ih q, ih (q + 1)]
      rw [show q - 1 + c = q + c - 1 by omega, show q + 1 + c = q + c + 1 by omega]
  have hy0 : Rule30PairedColumnRuns.PerAll y 0 P := by
    intro s; rw [htr, htr, Int.zero_add, ← Nat.add_assoc]; exact h0 (t + s)
  have hy1 : Rule30PairedColumnRuns.PerAll y 1 P := by
    intro s; rw [htr, htr, Int.add_comm 1 c, ← Nat.add_assoc]; exact h1 (t + s)
  have hynz : ∃ s, evol y s 0 = true := by
    obtain ⟨t0, ht0⟩ := hnz
    have hper_mul : ∀ m : Nat, evol x (t0 + m * P) c = evol x t0 c := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, ← h0, ih]
    let m : Nat := t + 1
    have hge : t ≤ t0 + m * P := by
      have : m ≤ m * P := Nat.le_mul_of_pos_right m (by omega)
      dsimp [m] at this ⊢; omega
    refine ⟨t0 + m * P - t, ?_⟩
    rw [htr, Int.zero_add, show t + (t0 + m * P - t) = t0 + m * P by omega, hper_mul, ht0]
  have hle := Rule30PairedColumnRuns.zero_run_le y P hP hy0 hy1 hynz
    (c - i - (2 * P - 2 : Nat)).toNat (2 * P - 1) (by omega) (fun k k1 k2 => by
      cases h : evol x t (-(k : Int) + c) with
      | false => exact h
      | true =>
        exact absurd ⟨(-(k : Int) + c - i).toNat, by omega, by
          rw [show i + ↑((-(k : Int) + c - i).toNat) = -(k : Int) + c by omega]; exact h⟩ no)
  omega

/-- Universal bulk black density floor `3 / (P + 3)` on every stationary rectangle west of
any two `P`-periodic columns (`P ≥ 3`). -/
theorem paired_columns_bulk_lower_all (x : Int → Bool) (P : Nat) (hP : 3 ≤ P) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t + P) c)
    (h1 : ∀ t, evol x t (c + 1) = evol x (t + P) (c + 1))
    (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + (2 * P : Int) - 1 ≤ c) :
    3 * ((K * N : Nat) : Int) ≤
      ((P : Int) + 3) * (pooled x p S K N : Int) +
      (3 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (K : Int) +
      (6 * ((P : Int) - 1) * ((P : Int) - 1) * ((P : Int) - 1) +
        28 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (N : Int) := by
  have h := bulk_lower_no_white_run_local x (P - 1) (by omega) p S K N (fun t i _ _ _ hi2 => by
    have hres := paired_columns_no_white_run x P (by omega) c h0 h1 hnz t i (by omega)
    simpa [show 2 * (P - 1) + 1 = 2 * P - 1 by omega] using hres)
  have hPcast : ((P - 1 : Nat) : Int) = (P : Int) - 1 := by omega
  rw [hPcast] at h
  grind

/-- Asymptotic bulk floor `Ω(P^(log_2 3 - 2))` west of any two `P`-periodic columns (`P ≥ 2`). -/
theorem paired_columns_bulk_lower_asymptotic (x : Int → Bool) (P : Nat) (hP : 2 ≤ P) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t + P) c)
    (h1 : ∀ t, evol x t (c + 1) = evol x (t + P) (c + 1))
    (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) ≤ c) :
    3 ^ (Nat.log2 (2 * P - 1)) * (K * N) ≤
      3 ^ 8 * (3 * (2 * P - 1) * (4 * P - 1)) * pooled x p S K N +
      3 ^ (Nat.log2 (2 * P - 1)) * ((4 * P - 1) * K + 3 * (2 * P - 1) * N) := by
  have h := bulk_lower_asymptotic_local x p S K N (2 * P - 1) (by omega) (fun t i _ _ _ hi2 =>
    paired_columns_no_white_run x P hP c h0 h1 hnz t i (by omega))
  simpa [show 2 * (2 * P - 1) + 1 = 4 * P - 1 by omega] using h

/-- Sharp `1/2` bulk floor west of any two `P`-periodic columns for `P ∈ {1, 2, 3}`. -/
theorem paired_columns_period_le_three_bulk_lower (x : Int → Bool) (P : Nat)
    (hP1 : 1 ≤ P) (hP3 : P ≤ 3) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t + P) c)
    (h1 : ∀ t, evol x t (c + 1) = evol x (t + P) (c + 1))
    (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 5 ≤ c) :
    ((K * N : Nat) : Int) ≤ 2 * (pooled x p S K N : Int) + 5 * (K : Int) + 55 * (N : Int) := by
  have h := bulk_lower_no_white_run_local x 2 (by decide) p S K N (fun t i _ _ _ hi2 => by
    by_cases hP2 : 2 ≤ P
    · obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x P hP2 c h0 h1 hnz t i (by omega)
      exact ⟨j, by omega, hT⟩
    · have hPeq : P = 1 := by omega
      subst hPeq
      have h0' : ∀ s, evol x s c = evol x (s + 2) c := fun s => by
        rw [h0 s, h0 (s + 1)]
      have h1' : ∀ s, evol x s (c + 1) = evol x (s + 2) (c + 1) := fun s => by
        rw [h1 s, h1 (s + 1)]
      obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x 2 (by decide) c h0' h1' hnz t i (by omega)
      exact ⟨j, by omega, hT⟩)
  omega

/-- Sharp `13/28` bulk floor west of any two period-4 columns. -/
theorem paired_columns_period_four_bulk_lower (x : Int → Bool) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t + 4) c)
    (h1 : ∀ t, evol x t (c + 1) = evol x (t + 4) (c + 1))
    (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 9 ≤ c) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N := by
  apply bulk_lower_no_eight_whites_local x p S K N
  intro t i _ _ _ hi2
  obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x 4 (by decide) c h0 h1 hnz t i (by omega)
  exact ⟨j, by omega, hT⟩

/-! ### Section 6: Settled western-strip bulk floors (`Rule30SettledRepeats.lemma_B3_sharp`) -/

private theorem last_black (f : Int → Bool) (a : Int) (d : Nat)
    (h : f (a - d) = true) (ha : f a = false) :
    ∃ g : Int, a - d ≤ g ∧ g < a ∧ f g = true ∧ ∀ k, g < k → k ≤ a → f k = false := by
  induction d with
  | zero => simp_all
  | succ d ih =>
    by_cases z : ∃ e : Nat, e ≤ d ∧ f (a - e) = true
    · clear ih
      obtain ⟨e, he, hf⟩ := z
      induction e using Nat.strongRecOn with
      | ind e ih =>
        by_cases y : ∃ e' < e, f (a - e') = true
        · obtain ⟨e', l, hf'⟩ := y; exact ih e' l (by omega) hf'
        · refine ⟨a - e, by omega, ?_, hf, fun k h1 h2 => ?_⟩
          · by_cases e0 : e = 0
            · subst e0; simp_all
            · omega
          · by_cases q : f k = true
            · exact absurd ⟨(a - k).toNat, by omega, by
                rw [show a - ((a - k).toNat : Int) = k by omega]; exact q⟩ y
            · simpa using q
    · refine ⟨a - (d + 1 : Nat), by omega, by omega, h, fun k h1 h2 => ?_⟩
      by_cases q : f k = true
      · exact absurd ⟨(a - k).toNat, by omega, by
          rw [show a - ((a - k).toNat : Int) = k by omega]; exact q⟩ z
      · simpa using q

private theorem settled_strip_no_white_run (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K t : Nat) (hP : 1 ≤ P) (htP : P ≤ t)
    (hper : ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (a : Int) (haL : -(t : Int) ≤ a) (haR : a + (2 * P : Int) + t ≤ K) :
    ∃ j : Nat, j < 2 * P ∧ evol c t (a + j) = true := by
  refine Classical.byContradiction fun no => ?_
  have white : ∀ j : Nat, j < 2 * P → evol c t (a + j) = false := fun j hj => by
    cases h : evol c t (a + j) with
    | false => rfl
    | true => exact absurd ⟨j, hj, h⟩ no
  have left (s : Nat) : evol c s (-(s : Int)) = true := by
    simpa using Rule30FiniteConfigs.evol_left_edge (lo := 0) edge west s
  have out (s : Nat) (q : Int) (h : q < -(s : Int)) : evol c s q = false :=
    Rule30FiniteConfigs.evol_eq_false_of_lt (lo := 0) west s q (by omega)
  obtain ⟨g, g1, g2, g3, g4⟩ := last_black (evol c t) a (a + t).toNat
    (by rw [show a - ((a + t).toNat : Int) = -t by omega]; exact left t)
    (by simpa using white 0 (by omega))
  have := Rule30SettledRepeats.lemma_B3_sharp c 0 t P (g + t) (a + 2 * P - 1 + t)
    (a + 2 * P - 1 + t) hP htP (by omega) (Int.le_refl _) (fun k hk => by
      unfold Rule30ClockNearSquares.D
      by_cases kn : k < 0
      · rw [out _ _ (by omega), out _ _ (by omega)]
      · have := hper k.toNat (by omega)
        rw [show (k.toNat : Int) = k by omega] at this
        rw [show (0 : Int) - (t : Int) + k = k - t by omega, this]
        congr 1; omega)
    (by unfold Rule30ClockNearSquares.D; rw [show (0 : Int) - t + (g + t) = g by omega]; exact g3)
    (fun k h1 h2 => by
      unfold Rule30ClockNearSquares.D
      by_cases q : (0 : Int) - t + k ≤ a
      · exact g4 _ (by omega) q
      · have := white (0 - t + k - a).toNat (by omega)
        rwa [show a + ((0 - (t : Int) + k - a).toNat : Int) = 0 - t + k by omega] at this)
  omega

/-- Bulk black density floor `3 / (P + 4)` inside a settled moving-edge period-`P` western
strip (`P ≥ 2`) of any left-bounded row, requiring only two-tick agreement at each row. -/
theorem settled_strip_bulk_lower_all (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K : Nat) (hP : 2 ≤ P) (p : Int) (S K' N' : Nat) (hSP : P ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (hL : -(S : Int) ≤ p - (2 * P : Int) - 1)
    (hR : p + (K' : Int) + (2 * P : Int) + 1 + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    3 * ((K' * N' : Nat) : Int) ≤
      ((P : Int) + 4) * (pooled c p S K' N' : Int) +
      (3 * (P : Int) * (P : Int) + (P : Int) + 1) * (K' : Int) +
      (6 * (P : Int) * (P : Int) * (P : Int) +
        28 * (P : Int) * (P : Int) + (P : Int) + 1) * (N' : Int) := by
  apply bulk_lower_no_white_run_local c P hP p S K' N'
  intro t i ht1 ht2 hi1 hi2
  obtain ⟨j, hj, hT⟩ := settled_strip_no_white_run c edge west P K t (by omega) (by omega)
    (hper t ht1 ht2) i (by omega) (by omega)
  exact ⟨j, by omega, hT⟩

/-- Asymptotic bulk floor `Ω(P^(log_2 3 - 2))` inside a settled moving-edge period-`P` western
strip (`P ≥ 1`) of any left-bounded row, requiring only two-tick agreement at each row. -/
theorem settled_strip_bulk_lower_asymptotic (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K : Nat) (hP : 1 ≤ P) (p : Int) (S K' N' : Nat) (hSP : P ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (hL : -(S : Int) ≤ p)
    (hR : p + (K' : Int) + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    3 ^ (Nat.log2 (2 * P)) * (K' * N') ≤
      3 ^ 8 * (6 * P * (4 * P + 1)) * pooled c p S K' N' +
      3 ^ (Nat.log2 (2 * P)) * ((4 * P + 1) * K' + 6 * P * N') := by
  have h := bulk_lower_asymptotic_local c p S K' N' (2 * P) (by omega)
    (fun t i ht1 ht2 hi1 hi2 =>
      settled_strip_no_white_run c edge west P K t hP (by omega)
        (hper t ht1 ht2) i (by omega) (by omega))
  simpa [show 3 * (2 * P) = 6 * P by omega, show 2 * (2 * P) + 1 = 4 * P + 1 by omega] using h

/-- Sharp `1/2` bulk floor inside any settled period-`P` western strip (`P ∈ {1, 2}`,
two-tick agreement). -/
theorem settled_strip_period_le_two_bulk_lower (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K : Nat) (hP1 : 1 ≤ P) (hP2 : P ≤ 2) (p : Int) (S K' N' : Nat) (hSP : P ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (hL : -(S : Int) ≤ p - 5)
    (hR : p + (K' : Int) + 5 + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    ((K' * N' : Nat) : Int) ≤ 2 * (pooled c p S K' N' : Int) + 5 * (K' : Int) + 55 * (N' : Int) := by
  have h := bulk_lower_no_white_run_local c 2 (by decide) p S K' N' (fun t i ht1 ht2 hi1 hi2 => by
    obtain ⟨j, hj, hT⟩ := settled_strip_no_white_run c edge west P K t hP1 (by omega)
      (hper t ht1 ht2) i (by omega) (by omega)
    exact ⟨j, by omega, hT⟩)
  omega

/-- Sharp `12/25` bulk floor inside any settled period-3 western strip (two-tick agreement). -/
theorem settled_strip_period_three_bulk_lower (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (K : Nat) (p : Int) (S K' N' : Nat) (hS3 : 3 ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - 3) ((j : Int) - (t - 3 : Nat)))
    (hL : -(S : Int) ≤ p)
    (hR : p + (K' : Int) + 5 + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    12 * (K' * N') ≤ 25 * pooled c p S K' N' + 30 * K' + 31 * N' := by
  apply bulk_lower_no_six_whites_local c p S K' N'
  intro t i ht1 ht2 hi1 hi2
  exact settled_strip_no_white_run c edge west 3 K t (by decide) (by omega)
    (hper t ht1 ht2) i (by omega) (by omega)

/-- Sharp `13/28` bulk floor inside any settled period-4 western strip (two-tick agreement). -/
theorem settled_strip_period_four_bulk_lower (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (K : Nat) (p : Int) (S K' N' : Nat) (hS4 : 4 ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - 4) ((j : Int) - (t - 4 : Nat)))
    (hL : -(S : Int) ≤ p)
    (hR : p + (K' : Int) + 9 + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    13 * (K' * N') ≤ 28 * pooled c p S K' N' + 51 * K' + 41 * N' := by
  apply bulk_lower_no_eight_whites_local c p S K' N'
  intro t i ht1 ht2 hi1 hi2
  exact settled_strip_no_white_run c edge west 4 K t (by decide) (by omega)
    (hper t ht1 ht2) i (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30BulkLowerDensity
