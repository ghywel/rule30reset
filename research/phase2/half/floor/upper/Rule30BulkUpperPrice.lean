module

public import Ruliology.CellularAutomata.Rule30BulkStationaryDensity

/-!
# Sharp upper-bound price laws, Molina 3/5 stability, and biased diagonal-periodic strips

Dual companion to the lower-bound price and stability theorems in `Rule30BulkLowerDensity`
(`R458–R459`) and Molina's `3/5` ceiling (`Rule30BulkStationaryDensity`).

Main theorems (all pure core Lean 4.35, zero `sorry` / `native_decide` / `bv_decide`):

1. **General upper- and lower-bound patch telescoping** (`upper_patch_bound`, `lower_patch_bound`).
2. **Zero-table algebraic upper prices & exact 2D bulk conservation law** (widths 3 and 4):
   * `bulk_upper_three_blacks_price`: `2 B ≤ K N + Z_111 + K + N` (sharp at `altZ`, `ring17`, `11100`).
   * `bulk_upper_no_three_blacks`: excluding `111` gives sharp bulk ceiling `1/2`.
   * `bulk_upper_1001_price`: `2 B ≤ K N + Z_1001 + K + N` (sharp at `altZ`, `diag3`, `ring17`, `11100`).
   * `bulk_upper_no_1001`: excluding `1001` gives sharp bulk ceiling `1/2`.
   * `bulk_imbalance_exact_1001_0000`: two-sided bulk conservation law
     `2 B + Z_0000 ≤ K N + Z_1001 + K + 2 N` and `K N + Z_1001 ≤ 2 B + Z_0000 + K + 2 N`.
3. **Molina `3/5` quantitative stability and dyadic-period ceiling drop** (width 5, 128 patches):
   * `molina_stability`: `15 B + D_molina5 ≤ 9 K N + 9 K + 11 N`.
   * `molina_strict_of_not_dvd_five` / `molina_strict_of_pow_two`: any vertically `P`-periodic strip
     with `5 ∤ P` (in particular every dyadic period `P = 2^e`) satisfies
     `15 P B ≤ (9 P - 1) K N + 9 P K + 11 P N`, strictly below `3/5 - 1/(15 P)`.
4. **Unconditional `Z_11100` sharp upper price, `ring17` (`9/17`), and two-wave stability**
   (widths 5 and 7, 128 and 512 patches):
   * `bulk_upper_11100_price`: `17 B ≤ 9 K N + 6 Z_11100 + 11 K + 10 N`.
   * `bulk_upper_no_11100`, `ring17_period`, `ring17_no_11100`, `ring17_attains`: excluding `11100`
     drops the sharp bulk ceiling from `3/5` to `9/17`, attained by `ring17Row`.
   * `bulk_upper_11100_stability`: `578 B + 7 D_(molina5 ∪ ring17) ≤ 306 K N + 204 Z_11100 + 395 K + 395 N`.
5. **Permanently biased diagonal-periodic western strip witnesses**:
   * `diag3_diag_period`, `diag3_has_white_diag`, `diag3_attains`: diagonal period `P = 3`,
     spatial period `L = 36`, contains permanently white moving diagonals, exact density `19/36 > 1/2`.
   * `diag8White_diag_period`, `diag8White_has_white_diag`, `diag8White_attains`: dyadic diagonal
     period `P = 8`, spatial period `L = 128`, contains permanently white moving diagonals,
     exact density `123/256 < 1/2` (permanent `-5/256` white excess).
   * `diag8Black_diag_period`, `diag8Black_attains`: dyadic diagonal period `P = 8`,
     spatial period `L = 98`, exact density `197/392 > 1/2` (permanent `+1/392` black excess).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BulkUpperPrice

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30StripCertificates (stripStep)
open Ruliology.CellularAutomata.Rule30ParametricStripCertificates
  (EncAt encAt_step encAt_encRowAt encRowAt)
open Ruliology.CellularAutomata.Rule30BulkStationaryDensity (score pooled)

/-! ### Common helpers: sums, words, patch costs, and telescoping -/

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + f k

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

private theorem allBelow_sound {f : Nat → Bool} {n : Nat} (h : allBelow f n = true)
    (k : Nat) (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold allBelow at h
    cases hf : f m
    · simp [hf] at h
    · simp [hf] at h
      by_cases hkm : k = m
      · subst hkm; exact hf
      · exact ih h (by omega)

def edgeIdx (W r s : Nat) : Nat :=
  4 * r + 2 * (s >>> (W - 1)) + s % 2

def patchCost (W : Nat) (cost : Nat → Nat → Nat) (x : Int → Bool) (p : Int)
    (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => patchCost W cost x p S K n + sumBelow (fun i =>
      cost (encRowAt x (S + n) (p + i - 1) (W + 1))
        (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) K

/-- Count of occurrences of the `W`-cell pattern `pat` (`pat < 2^W`) starting inside the
`K × N` rectangle `[p, p + K) × [S, S + N)`. -/
def countWord (W pat : Nat) (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countWord W pat x p S K n + sumBelow (fun i =>
      if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) K

/-- Predicate asserting that no `W`-cell window starting in `[p, p + K) × [S, S + N)` equals `pat`. -/
def NoWordOn (W pat : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Prop :=
  ∀ n < N, ∀ i < K, encRowAt x (S + n) (p + i - 1) W ≠ pat

private theorem encAt_unique {x : Int → Bool} {t : Nat} {j : Int} {K r s : Nat}
    (a : EncAt x K t j r) (b : EncAt x K t j s) : r = s := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [a.2 k hk, b.2 k hk]
  · have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show K ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.1 hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.1 hpow)]

private theorem encRowAt_mod_eq (x : Int → Bool) (t : Nat) (j : Int) (W V : Nat) (hVW : V ≤ W) :
    encRowAt x t j W % 2 ^ V = encRowAt x t j V := by
  refine encAt_unique (x := x) (t := t) (j := j) (K := V)
    ⟨Nat.mod_lt _ (Nat.two_pow_pos V), fun k hk => ?_⟩ (encAt_encRowAt ..)
  rw [Nat.testBit_mod_two_pow, (encAt_encRowAt x W t j).2 k (by omega)]
  simp [hk]

private theorem patchCost_zero (W : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchCost W (fun _ _ => 0) x p S K N = 0 := by
  have hz (k : Nat) : sumBelow (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [sumBelow, ih]
  induction N with
  | zero => rfl
  | succ n ih => simp [patchCost, ih, hz]

private theorem patchCost_word (W V pat mul : Nat) (hVW : V ≤ W + 1)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchCost W (fun r _ => if r % 2 ^ V = pat then mul else 0) x p S K N =
      mul * countWord V pat x p S K N := by
  induction N with
  | zero => simp [patchCost, countWord]
  | succ n ih =>
    rw [patchCost, countWord, ih, Nat.mul_add]
    congr 1
    clear ih
    induction K with
    | zero => simp [sumBelow]
    | succ k ihk =>
      rw [sumBelow, sumBelow, ihk, Nat.mul_add, encRowAt_mod_eq x (S + n) (p + k - 1) (W + 1) V hVW]
      split <;> simp

private theorem countWord_eq_zero_of_noWordOn {W pat : Nat} {x : Int → Bool} {p : Int}
    {S K N : Nat} (h : NoWordOn W pat x p S K N) : countWord W pat x p S K N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have h1 : countWord W pat x p S K n = 0 := ih (fun m hm => h m (by omega))
    have h2 : ∀ k ≤ K, sumBelow (fun i => if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [sumBelow, ihk (by omega)]
        have hne := h n (by omega) k (by omega)
        simp [hne]
    simp [countWord, h1, h2 K (Nat.le_refl _)]

/-- General upper-bound patch telescoping with cost and credit terms. -/
theorem upper_patch_bound (W P Q T U : Nat) (cost credit : Nat → Nat → Nat)
    (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), ∀ a z : Bool,
      h (stripStep (W + 1) a z r.val) ≤ T ∧
      g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
      Q * (r.val % 2) + cost r.val (stripStep (W + 1) a z r.val) +
        h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
      P + credit r.val (stripStep (W + 1) a z r.val) +
        h (stripStep (W + 1) a z r.val) + g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    Q * pooled x p S K N + patchCost W cost x p S K N ≤
      P * (K * N) + patchCost W credit x p S K N + T * K + U * N := by
  let row (n i : Nat) := encRowAt x (S + n) (p + i - 1) (W + 1)
  let edge (n i : Nat) := encRowAt x (S + n) (p + i - 1) W
  have enc (n i : Nat) : EncAt x (W + 1) (S + n) (p + i - 1) (row n i) := encAt_encRowAt ..
  have low (n i : Nat) : row n i % 2 ^ W = edge n i :=
    encRowAt_mod_eq x (S + n) (p + i - 1) (W + 1) W (by omega)
  have high (n i : Nat) : row n i / 2 = edge n (i + 1) := by
    refine encAt_unique (x := x) (t := S + n) (j := p + (i + 1 : Nat) - 1) (K := W)
      ⟨by have := (enc n i).1; rw [Nat.pow_succ] at this; omega, fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_div_two, (enc n i).2 (k + 1) (by omega)]; congr 1; omega
  have bit (n i : Nat) : row n i % 2 = (evol x (S + n) (p + i)).toNat := by
    have := (enc n i).2 0 (by omega)
    rw [Nat.testBit_zero, show p + (i : Int) - 1 + 1 + (0 : Nat) = p + i by omega] at this
    rw [← this]; rcases Nat.mod_two_eq_zero_or_one (row n i) with e | e <;> simp [e]
  have cell (n i : Nat) :
      h (row (n + 1) i) ≤ T ∧ g (edge n (i + 1)) (edge (n + 1) (i + 1)) ≤ U ∧
      Q * (evol x (S + n) (p + i)).toNat + cost (row n i) (row (n + 1) i) +
        h (row n i) + g (edge n i) (edge (n + 1) i) ≤
      P + credit (row n i) (row (n + 1) i) +
        h (row (n + 1) i) + g (edge n (i + 1)) (edge (n + 1) (i + 1)) := by
    have next := encAt_unique (encAt_step (enc n i)) (enc (n + 1) i)
    have hchk := checked ⟨row n i, (enc n i).1⟩
      (evol x (S + n) (p + i - 1)) (evol x (S + n) (p + i - 1 + 1 + ((W + 1 : Nat) : Int)))
    simp only [next] at hchk
    rwa [low, low, high, high, bit] at hchk
  have line (n k : Nat) :
      Q * score (fun j => evol x (S + n) (p + j)) k +
        sumBelow (fun i => cost (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row n i)) k + g (edge n 0) (edge (n + 1) 0) ≤
      P * k + sumBelow (fun i => credit (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row (n + 1) i)) k + g (edge n k) (edge (n + 1) k) := by
    induction k with
    | zero => simp [sumBelow, score]
    | succ k ih =>
      have hc := (cell n k).2.2
      simp only [sumBelow, score, Nat.mul_succ, Nat.mul_add]; omega
  rcases K with _ | K
  · have hz (f : Nat → Nat → Nat) (n : Nat) : patchCost W f x p S 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [patchCost, sumBelow, ih]
    have hp (n : Nat) : pooled x p S 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [pooled, score, ih]
    simp [hz, hp]
  have total (n : Nat) :
      Q * pooled x p S (K + 1) n + patchCost W cost x p S (K + 1) n +
        sumBelow (fun i => h (row 0 i)) (K + 1) ≤
      P * ((K + 1) * n) + patchCost W credit x p S (K + 1) n +
        sumBelow (fun i => h (row n i)) (K + 1) + U * n := by
    induction n with
    | zero => simp [pooled, patchCost]
    | succ n ih =>
      have hl := line n (K + 1)
      have hu := (cell n K).2.1
      simp only [pooled, patchCost, row, Nat.mul_succ, Nat.mul_add] at *; omega
  rcases N with _ | N
  · simp [pooled, patchCost]
  have last (k : Nat) : sumBelow (fun i => h (row (N + 1) i)) k ≤ T * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have ht := (cell N k).1
      simp only [sumBelow, Nat.mul_succ]; omega
  have ht := total (N + 1); have hl := last (K + 1); omega

/-- General lower-bound patch telescoping with cost and credit terms. -/
theorem lower_patch_bound (W P Q T U : Nat) (cost credit : Nat → Nat → Nat)
    (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), ∀ a z : Bool,
      h (stripStep (W + 1) a z r.val) ≤ T ∧
      g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
      P + cost r.val (stripStep (W + 1) a z r.val) +
        h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
      Q * (r.val % 2) + credit r.val (stripStep (W + 1) a z r.val) +
        h (stripStep (W + 1) a z r.val) + g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    P * (K * N) + patchCost W cost x p S K N ≤
      Q * pooled x p S K N + patchCost W credit x p S K N + T * K + U * N := by
  let row (n i : Nat) := encRowAt x (S + n) (p + i - 1) (W + 1)
  let edge (n i : Nat) := encRowAt x (S + n) (p + i - 1) W
  have enc (n i : Nat) : EncAt x (W + 1) (S + n) (p + i - 1) (row n i) := encAt_encRowAt ..
  have low (n i : Nat) : row n i % 2 ^ W = edge n i :=
    encRowAt_mod_eq x (S + n) (p + i - 1) (W + 1) W (by omega)
  have high (n i : Nat) : row n i / 2 = edge n (i + 1) := by
    refine encAt_unique (x := x) (t := S + n) (j := p + (i + 1 : Nat) - 1) (K := W)
      ⟨by have := (enc n i).1; rw [Nat.pow_succ] at this; omega, fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_div_two, (enc n i).2 (k + 1) (by omega)]; congr 1; omega
  have bit (n i : Nat) : row n i % 2 = (evol x (S + n) (p + i)).toNat := by
    have := (enc n i).2 0 (by omega)
    rw [Nat.testBit_zero, show p + (i : Int) - 1 + 1 + (0 : Nat) = p + i by omega] at this
    rw [← this]; rcases Nat.mod_two_eq_zero_or_one (row n i) with e | e <;> simp [e]
  have cell (n i : Nat) :
      h (row (n + 1) i) ≤ T ∧ g (edge n (i + 1)) (edge (n + 1) (i + 1)) ≤ U ∧
      P + cost (row n i) (row (n + 1) i) + h (row n i) + g (edge n i) (edge (n + 1) i) ≤
      Q * (evol x (S + n) (p + i)).toNat + credit (row n i) (row (n + 1) i) +
        h (row (n + 1) i) + g (edge n (i + 1)) (edge (n + 1) (i + 1)) := by
    have next := encAt_unique (encAt_step (enc n i)) (enc (n + 1) i)
    have hchk := checked ⟨row n i, (enc n i).1⟩
      (evol x (S + n) (p + i - 1)) (evol x (S + n) (p + i - 1 + 1 + ((W + 1 : Nat) : Int)))
    simp only [next] at hchk
    rwa [low, low, high, high, bit] at hchk
  have line (n k : Nat) :
      P * k + sumBelow (fun i => cost (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row n i)) k + g (edge n 0) (edge (n + 1) 0) ≤
      Q * score (fun j => evol x (S + n) (p + j)) k +
        sumBelow (fun i => credit (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row (n + 1) i)) k + g (edge n k) (edge (n + 1) k) := by
    induction k with
    | zero => simp [sumBelow, score]
    | succ k ih =>
      have hc := (cell n k).2.2
      simp only [sumBelow, score, Nat.mul_succ, Nat.mul_add]; omega
  rcases K with _ | K
  · have hz (f : Nat → Nat → Nat) (n : Nat) : patchCost W f x p S 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [patchCost, sumBelow, ih]
    simp [hz]
  have total (n : Nat) :
      P * ((K + 1) * n) + patchCost W cost x p S (K + 1) n +
        sumBelow (fun i => h (row 0 i)) (K + 1) ≤
      Q * pooled x p S (K + 1) n + patchCost W credit x p S (K + 1) n +
        sumBelow (fun i => h (row n i)) (K + 1) + U * n := by
    induction n with
    | zero => simp [pooled, patchCost]
    | succ n ih =>
      have hl := line n (K + 1)
      have hu := (cell n K).2.1
      simp only [pooled, patchCost, row, Nat.mul_succ, Nat.mul_add] at *; omega
  rcases N with _ | N
  · simp [patchCost]
  have last (k : Nat) : sumBelow (fun i => h (row (N + 1) i)) k ≤ T * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have ht := (cell N k).1
      simp only [sumBelow, Nat.mul_succ]; omega
  have ht := total (N + 1); have hl := last (K + 1); omega

/-! ### 1. Exact 2D bulk conservation law and sharp `1/2` algebraic upper prices -/

private def hThree : Array Nat := #[
  1, 0, 1, 0, 1, 0, 1, 1]
private def gThree : Array Nat := #[
  1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]

private theorem three_blacks_cert :
    ∀ r : Fin 8, ∀ a z : Bool,
      hThree[stripStep 3 a z r.val]! ≤ 1 ∧
      gThree[edgeIdx 2 (r.val / 2) (stripStep 3 a z r.val / 2)]! ≤ 1 ∧
      2 * (r.val % 2) + 0 + hThree[r.val]! +
        gThree[edgeIdx 2 (r.val % 4) (stripStep 3 a z r.val % 4)]! ≤
      1 + (if r.val % 8 = 7 then 1 else 0) + hThree[stripStep 3 a z r.val]! +
        gThree[edgeIdx 2 (r.val / 2) (stripStep 3 a z r.val / 2)]! := by
  decide +kernel

/-- Unconditional upper price for three consecutive blacks (`111`): `2 B ≤ K N + Z_111 + K + N`. -/
theorem bulk_upper_three_blacks_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N ≤ K * N + countWord 3 7 x p S K N + K + N := by
  have hb := upper_patch_bound 2 1 2 1 1 (fun _ _ => 0)
    (fun r _ => if r % 8 = 7 then 1 else 0)
    (fun r => hThree[r]!) (fun r s => gThree[edgeIdx 2 r s]!)
    three_blacks_cert x p S K N
  rw [patchCost_zero, patchCost_word 2 3 7 1 (by decide), Nat.add_zero, Nat.one_mul,
      Nat.one_mul, Nat.one_mul, Nat.one_mul] at hb
  exact hb

/-- Excluding three consecutive blacks (`111`) forces limiting bulk density at most `1/2`. -/
theorem bulk_upper_no_three_blacks (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWordOn 3 7 x p S K N) :
    2 * pooled x p S K N ≤ K * N + K + N := by
  have hb := bulk_upper_three_blacks_price x p S K N
  rw [countWord_eq_zero_of_noWordOn hno, Nat.add_zero] at hb
  exact hb

private def h1001 : Array Nat := #[
  1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
private def g1001 : Array Nat := #[
  1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
  0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0]

private theorem word_1001_cert :
    ∀ r : Fin 16, ∀ a z : Bool,
      h1001[stripStep 4 a z r.val]! ≤ 1 ∧
      g1001[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! ≤ 1 ∧
      2 * (r.val % 2) + 0 + h1001[r.val]! +
        g1001[edgeIdx 3 (r.val % 8) (stripStep 4 a z r.val % 8)]! ≤
      1 + (if r.val % 16 = 9 then 1 else 0) + h1001[stripStep 4 a z r.val]! +
        g1001[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! := by
  decide +kernel

/-- Unconditional upper price for isolated white pairs (`1001`): `2 B ≤ K N + Z_1001 + K + N`. -/
theorem bulk_upper_1001_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N ≤ K * N + countWord 4 9 x p S K N + K + N := by
  have hb := upper_patch_bound 3 1 2 1 1 (fun _ _ => 0)
    (fun r _ => if r % 16 = 9 then 1 else 0)
    (fun r => h1001[r]!) (fun r s => g1001[edgeIdx 3 r s]!)
    word_1001_cert x p S K N
  rw [patchCost_zero, patchCost_word 3 4 9 1 (by decide), Nat.add_zero, Nat.one_mul,
      Nat.one_mul, Nat.one_mul, Nat.one_mul] at hb
  exact hb

/-- Excluding `1001` forces limiting bulk density at most `1/2`. -/
theorem bulk_upper_no_1001 (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWordOn 4 9 x p S K N) :
    2 * pooled x p S K N ≤ K * N + K + N := by
  have hb := bulk_upper_1001_price x p S K N
  rw [countWord_eq_zero_of_noWordOn hno, Nat.add_zero] at hb
  exact hb

private def hExactU : Array Nat := #[
  1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0]
private def gExactU : Array Nat := #[
  2, 2, 2, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0]
private def hExactL : Array Nat := #[
  0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1]
private def gExactL : Array Nat := #[
  0, 0, 0, 0, 2, 2, 1, 2, 1, 1, 0, 1, 2, 2, 2, 2,
  0, 0, 0, 1, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0]

private theorem exact_upper_cert :
    ∀ r : Fin 16, ∀ a z : Bool,
      hExactU[stripStep 4 a z r.val]! ≤ 1 ∧
      gExactU[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! ≤ 2 ∧
      2 * (r.val % 2) + (if r.val % 16 = 0 then 1 else 0) + hExactU[r.val]! +
        gExactU[edgeIdx 3 (r.val % 8) (stripStep 4 a z r.val % 8)]! ≤
      1 + (if r.val % 16 = 9 then 1 else 0) + hExactU[stripStep 4 a z r.val]! +
        gExactU[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! := by
  decide +kernel

private theorem exact_lower_cert :
    ∀ r : Fin 16, ∀ a z : Bool,
      hExactL[stripStep 4 a z r.val]! ≤ 1 ∧
      gExactL[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! ≤ 2 ∧
      1 + (if r.val % 16 = 9 then 1 else 0) + hExactL[r.val]! +
        gExactL[edgeIdx 3 (r.val % 8) (stripStep 4 a z r.val % 8)]! ≤
      2 * (r.val % 2) + (if r.val % 16 = 0 then 1 else 0) + hExactL[stripStep 4 a z r.val]! +
        gExactL[edgeIdx 3 (r.val / 2) (stripStep 4 a z r.val / 2)]! := by
  decide +kernel

/-- Exact two-sided bulk conservation law for arbitrary Rule 30 rectangles:
`2 B - K N = Z_1001 - Z_0000 + O(K + N)`. -/
theorem bulk_imbalance_exact_1001_0000 (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N + countWord 4 0 x p S K N ≤
      K * N + countWord 4 9 x p S K N + K + 2 * N ∧
    K * N + countWord 4 9 x p S K N ≤
      2 * pooled x p S K N + countWord 4 0 x p S K N + K + 2 * N := by
  constructor
  · have hb := upper_patch_bound 3 1 2 1 2
      (fun r _ => if r % 16 = 0 then 1 else 0)
      (fun r _ => if r % 16 = 9 then 1 else 0)
      (fun r => hExactU[r]!) (fun r s => gExactU[edgeIdx 3 r s]!)
      exact_upper_cert x p S K N
    rw [patchCost_word 3 4 0 1 (by decide), patchCost_word 3 4 9 1 (by decide),
        Nat.one_mul, Nat.one_mul, Nat.one_mul, Nat.one_mul] at hb
    exact hb
  · have hb := lower_patch_bound 3 1 2 1 2
      (fun r _ => if r % 16 = 9 then 1 else 0)
      (fun r _ => if r % 16 = 0 then 1 else 0)
      (fun r => hExactL[r]!) (fun r s => gExactL[edgeIdx 3 r s]!)
      exact_lower_cert x p S K N
    rw [patchCost_word 3 4 9 1 (by decide), patchCost_word 3 4 0 1 (by decide),
        Nat.one_mul, Nat.one_mul, Nat.one_mul, Nat.one_mul] at hb
    exact hb

/-! ### 2. Molina `3/5` quantitative stability and dyadic-period ceiling drop -/

def molina5Mask : Nat := 0x20010000040000800000080000000

def outsideMolina5 (r s : Nat) : Nat :=
  if molina5Mask.testBit (edgeIdx 5 r s) then 0 else 1

private def hMol5 : Array Nat := #[
  9, 2, 7, 1, 6, 1, 7, 1, 9, 1, 3, 0, 4, 1, 4, 2,
  9, 2, 7, 0, 9, 4, 7, 3, 9, 1, 4, 0, 9, 4, 4, 2]
private def gMol5 : Array Nat := #[
  10, 11, 10, 11, 9, 2, 6, 2, 10, 3, 5, 3, 7, 1, 6, 0,
  11, 7, 8, 7, 6, 0, 6, 0, 8, 1, 5, 0, 7, 0, 7, 0,
  0, 0, 11, 11, 0, 0, 3, 0, 0, 0, 8, 5, 0, 0, 8, 0,
  11, 6, 0, 0, 6, 1, 0, 0, 11, 5, 0, 0, 7, 0, 0, 0]

private theorem molina5_cert :
    ∀ r : Fin 32, ∀ a z : Bool,
      hMol5[stripStep 5 a z r.val]! ≤ 9 ∧
      gMol5[edgeIdx 4 (r.val / 2) (stripStep 5 a z r.val / 2)]! ≤ 11 ∧
      15 * (r.val % 2) + outsideMolina5 r.val (stripStep 5 a z r.val) + hMol5[r.val]! +
        gMol5[edgeIdx 4 (r.val % 16) (stripStep 5 a z r.val % 16)]! ≤
      9 + 0 + hMol5[stripStep 5 a z r.val]! +
        gMol5[edgeIdx 4 (r.val / 2) (stripStep 5 a z r.val / 2)]! := by
  decide +kernel

/-- Quantitative stability of Molina's `3/5` bulk ceiling:
every width-5 patch outside the `11100` wave pays a `1/15` density penalty. -/
theorem molina_stability (x : Int → Bool) (p : Int) (S K N : Nat) :
    15 * pooled x p S K N + patchCost 4 outsideMolina5 x p S K N ≤
      9 * (K * N) + 9 * K + 11 * N := by
  have hb := upper_patch_bound 4 9 15 9 11 outsideMolina5 (fun _ _ => 0)
    (fun r => hMol5[r]!) (fun r s => gMol5[edgeIdx 4 r s]!)
    molina5_cert x p S K N
  rw [patchCost_zero, Nat.add_zero] at hb
  exact hb

/-- The five states of Molina's `11100` wave form a single vertical 5-cycle:
`7 → 25 → 14 → 19 → 28 → 7`. -/
def nextMolina5 (r : Nat) : Nat :=
  match r with
  | 7 => 25
  | 25 => 14
  | 14 => 19
  | 19 => 28
  | 28 => 7
  | _ => 0

private theorem outsideMolina5_eq_zero_imp :
    ∀ r : Fin 32, ∀ a z : Bool,
      outsideMolina5 r.val (stripStep 5 a z r.val) = 0 →
        (r.val = 7 ∨ r.val = 25 ∨ r.val = 14 ∨ r.val = 19 ∨ r.val = 28) ∧
        stripStep 5 a z r.val = nextMolina5 r.val := by
  decide +kernel

private def iterNext5 : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => iterNext5 n (nextMolina5 r)

private theorem iterNext5_five (r : Nat)
    (hr : r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28) :
    iterNext5 5 r = r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem iterNext5_mod5 (n r : Nat)
    (hr : r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28) :
    iterNext5 n r = iterNext5 (n % 5) r := by
  have hstep : ∀ q, iterNext5 (5 * q + n % 5) r = iterNext5 (n % 5) r := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hadd : ∀ a b x, iterNext5 (a + b) x = iterNext5 b (iterNext5 a x) := by
        intro a; induction a with
        | zero => intro b x; simp [iterNext5]
        | succ a iha => intro b x; simp only [Nat.succ_add, iterNext5]; exact iha b (nextMolina5 x)
      rw [show 5 * (q + 1) + n % 5 = 5 + (5 * q + n % 5) by omega, hadd, iterNext5_five r hr, ih]
  rw [← hstep (n / 5), show 5 * (n / 5) + n % 5 = n by omega]

private theorem iterNext5_eq_self_imp_dvd (P r : Nat)
    (hr : r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28)
    (heq : iterNext5 P r = r) : 5 ∣ P := by
  rw [iterNext5_mod5 P r hr] at heq
  have hlt : P % 5 < 5 := Nat.mod_lt P (by decide)
  have hmod0 : P % 5 = 0 := by
    match hm : P % 5, hlt with
    | 0, _ => rfl
    | 1, _ => rw [hm] at heq; rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases heq
    | 2, _ => rw [hm] at heq; rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases heq
    | 3, _ => rw [hm] at heq; rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases heq
    | 4, _ => rw [hm] at heq; rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases heq
  exact Nat.dvd_of_mod_eq_zero hmod0

private theorem sumBelow_add_fn (f g : Nat → Nat) (k : Nat) :
    sumBelow (fun i => f i + g i) k = sumBelow f k + sumBelow g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumBelow, ih]; omega

private theorem patchCost_sum_swap (W : Nat) (cost : Nat → Nat → Nat) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    patchCost W cost x p S K N =
      sumBelow (fun i => sumBelow (fun n =>
        cost (encRowAt x (S + n) (p + i - 1) (W + 1))
          (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) N) K := by
  induction N with
  | zero =>
    unfold patchCost
    induction K with
    | zero => rfl
    | succ k ih => rw [sumBelow, ← ih]; rfl
  | succ n ih =>
    rw [patchCost, ih, ← sumBelow_add_fn]
    rfl

private theorem sumBelow_add_split (f : Nat → Nat) (a b : Nat) :
    sumBelow f (a + b) = sumBelow f a + sumBelow (fun k => f (a + k)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumBelow, sumBelow, ih, Nat.add_assoc]

private theorem sumBelow_const_le (f : Nat → Nat) (c n : Nat) (h : ∀ k < n, c ≤ f k) :
    c * n ≤ sumBelow f n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    simp only [sumBelow, Nat.mul_succ]; omega

private theorem molina_block_defect (x : Int → Bool) (p : Int) (S P : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ j : Nat, j < 5 → evol x (S + P) (p + (j : Int)) = evol x S (p + (j : Int))) :
    1 ≤ sumBelow (fun n =>
      outsideMolina5 (encRowAt x (S + n) (p - 1) 5)
        (encRowAt x (S + (n + 1)) (p - 1) 5)) P := by
  rcases Nat.eq_zero_or_pos (sumBelow (fun n =>
      outsideMolina5 (encRowAt x (S + n) (p - 1) 5)
        (encRowAt x (S + (n + 1)) (p - 1) 5)) P) with hzero | hpos
  · exfalso
    have hall : ∀ n < P, outsideMolina5 (encRowAt x (S + n) (p - 1) 5)
        (encRowAt x (S + (n + 1)) (p - 1) 5) = 0 := by
      intro n hn
      have hsub : ∀ m, sumBelow (fun k =>
          outsideMolina5 (encRowAt x (S + k) (p - 1) 5)
            (encRowAt x (S + (k + 1)) (p - 1) 5)) m = 0 →
          ∀ k < m, outsideMolina5 (encRowAt x (S + k) (p - 1) 5)
            (encRowAt x (S + (k + 1)) (p - 1) 5) = 0 := by
        intro m hm
        induction m with
        | zero => intro k hk; omega
        | succ m ihm =>
          simp only [sumBelow] at hm
          intro k hk
          by_cases hkm : k = m
          · subst hkm; omega
          · exact ihm (by omega) k (by omega)
      exact hsub P hzero n hn
    have hrow0 : encRowAt x (S + P) (p - 1) 5 = encRowAt x S (p - 1) 5 := by
      refine encAt_unique (x := x) (t := S + P) (j := p - 1) (K := 5) (encAt_encRowAt ..)
        ⟨(encAt_encRowAt x 5 S (p - 1)).1, fun k hk => ?_⟩
      rw [(encAt_encRowAt x 5 S (p - 1)).2 k hk]
      rw [show p - 1 + 1 + (k : Int) = p + (k : Int) by omega]; exact (hper k hk).symm
    have hiter : ∀ m ≤ P, encRowAt x (S + m) (p - 1) 5 =
        iterNext5 m (encRowAt x S (p - 1) 5) := by
      intro m hm
      induction m with
      | zero => simp [iterNext5]
      | succ m ihm =>
        have henc := encAt_encRowAt x 5 (S + m) (p - 1)
        have hnxt := encAt_unique (encAt_step henc) (encAt_encRowAt x 5 (S + (m + 1)) (p - 1))
        have h0 := hall m (by omega)
        rw [← hnxt] at h0
        have himp := outsideMolina5_eq_zero_imp ⟨_, henc.1⟩
          (evol x (S + m) (p - 1)) (evol x (S + m) (p - 1 + 1 + ((5 : Nat) : Int))) h0
        have hstep : encRowAt x (S + (m + 1)) (p - 1) 5 = nextMolina5 (encRowAt x (S + m) (p - 1) 5) := by
          rw [← hnxt]; exact himp.2
        rw [hstep, ihm (by omega)]
        have hcomm : ∀ k r, nextMolina5 (iterNext5 k r) = iterNext5 (k + 1) r := by
          intro k; induction k with
          | zero => intro r; rfl
          | succ k ihk => intro r; simp only [iterNext5]; exact ihk (nextMolina5 r)
        exact hcomm m _
    have henc0 := encAt_encRowAt x 5 S (p - 1)
    have hnxt0 := encAt_unique (encAt_step henc0) (encAt_encRowAt x 5 (S + 1) (p - 1))
    have h00 := hall 0 (by omega)
    rw [Nat.add_zero, ← hnxt0] at h00
    have hmem := (outsideMolina5_eq_zero_imp ⟨_, henc0.1⟩
      (evol x S (p - 1)) (evol x S (p - 1 + 1 + ((5 : Nat) : Int))) h00).1
    have heq : iterNext5 P (encRowAt x S (p - 1) 5) = encRowAt x S (p - 1) 5 := by
      rw [← hiter P (Nat.le_refl _), hrow0]
    exact hndvd (iterNext5_eq_self_imp_dvd P _ hmem heq)
  · exact hpos

/-- Strict upper-density drop below `3/5` for every vertically `P`-periodic strip with `5 ∤ P`:
limiting bulk density is at most `3/5 - 1/(15 P)`. -/
theorem molina_strict_of_not_dvd_five (x : Int → Bool) (p : Int) (S K P M : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ t, ∀ j < K + 4, evol x (S + t + P) (p + j) = evol x (S + t) (p + j)) :
    15 * P * pooled x p S K (P * M) ≤
      (9 * P - 1) * (K * (P * M)) + 9 * P * K + 11 * P * (P * M) := by
  have hstab := molina_stability x p S K (P * M)
  have hdef : K * M ≤ patchCost 4 outsideMolina5 x p S K (P * M) := by
    clear hstab
    rw [patchCost_sum_swap]
    have hcol : ∀ i < K, M ≤ sumBelow (fun n =>
        outsideMolina5 (encRowAt x (S + n) (p + (i : Int) - 1) 5)
          (encRowAt x (S + (n + 1)) (p + (i : Int) - 1) 5)) (P * M) := by
      intro i hi
      induction M with
      | zero => simp [sumBelow]
      | succ m ihm =>
        rw [Nat.mul_succ, sumBelow_add_split]
        have hblk := molina_block_defect x (p + (i : Int)) (S + P * m) P hP1 hndvd (fun j hj => by
          have h1 := hper (P * m) (i + j) (by omega)
          have hp_eq : p + ((i + j : Nat) : Int) = p + (i : Int) + (j : Int) := by omega
          rw [hp_eq] at h1
          exact h1)
        have heq_blk : sumBelow (fun k =>
            outsideMolina5 (encRowAt x (S + (P * m + k)) (p + (i : Int) - 1) 5)
              (encRowAt x (S + (P * m + k + 1)) (p + (i : Int) - 1) 5)) P =
            sumBelow (fun k =>
              outsideMolina5 (encRowAt x (S + P * m + k) (p + (i : Int) - 1) 5)
                (encRowAt x (S + P * m + (k + 1)) (p + (i : Int) - 1) 5)) P := by
          congr 1; funext k
          rw [show S + (P * m + k) = S + P * m + k by omega,
              show S + (P * m + k + 1) = S + P * m + (k + 1) by omega]
        rw [← heq_blk] at hblk; omega
    have hle := sumBelow_const_le _ M K hcol
    rw [Nat.mul_comm] at hle; exact hle
  have hmul := Nat.mul_le_mul_left P hstab
  have hdefP : K * (P * M) ≤ P * patchCost 4 outsideMolina5 x p S K (P * M) := by
    have := Nat.mul_le_mul_left P hdef
    have hre : P * (K * M) = K * (P * M) := by rw [Nat.mul_left_comm]
    omega
  have h9P : 1 ≤ 9 * P := by omega
  have hsub : (9 * P - 1) * (K * (P * M)) + K * (P * M) = 9 * P * (K * (P * M)) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel h9P]
  have h1 : P * (15 * pooled x p S K (P * M) + patchCost 4 outsideMolina5 x p S K (P * M)) =
      15 * P * pooled x p S K (P * M) + P * patchCost 4 outsideMolina5 x p S K (P * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P 15]
  have h2 : P * (9 * (K * (P * M)) + 9 * K + 11 * (P * M)) =
      9 * P * (K * (P * M)) + 9 * P * K + 11 * P * (P * M) := by
    have a1 : P * (9 * (K * (P * M))) = 9 * P * (K * (P * M)) := by rw [← Nat.mul_assoc, Nat.mul_comm P 9]
    have a2 : P * (9 * K) = 9 * P * K := by rw [← Nat.mul_assoc, Nat.mul_comm P 9]
    have a3 : P * (11 * (P * M)) = 11 * P * (P * M) := by rw [← Nat.mul_assoc, Nat.mul_comm P 11]
    rw [Nat.mul_add, Nat.mul_add, a1, a2, a3]
  omega

/-- Every dyadic period `P = 2^e` satisfies `5 ∤ 2^e`, so every fixed-period settled western strip
stays strictly below `3/5 - 1/(15 · 2^e)`. -/
theorem not_dvd_five_two_pow (e : Nat) : ¬ (5 ∣ 2 ^ e) := by
  intro hdvd
  have hmod : (2 ^ e) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hcyc : ∀ n, (2 ^ n) % 5 ≠ 0 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      omega
  exact hcyc e hmod

theorem molina_strict_of_pow_two (x : Int → Bool) (p : Int) (S K e M : Nat)
    (hper : ∀ t, ∀ j < K + 4, evol x (S + t + 2 ^ e) (p + j) = evol x (S + t) (p + j)) :
    15 * 2 ^ e * pooled x p S K (2 ^ e * M) ≤
      (9 * 2 ^ e - 1) * (K * (2 ^ e * M)) + 9 * 2 ^ e * K + 11 * 2 ^ e * (2 ^ e * M) :=
  molina_strict_of_not_dvd_five x p S K (2 ^ e) M (Nat.two_pow_pos e) (not_dvd_five_two_pow e) hper

/-! ### 3. Unconditional `Z_11100` sharp upper price (`9/17`), `ring17`, and two-wave stability -/

private def hZ11100 : Array Nat := #[
  10, 0, 5, 0, 10, 3, 5, 3, 11, 1, 2, 0, 8, 2, 4, 2,
  11, 1, 5, 0, 11, 5, 5, 3, 11, 1, 2, 0, 9, 5, 4, 2]
private def gZ11100 : Array Nat := #[
  10, 9, 9, 9, 5, 1, 3, 1, 10, 7, 9, 7, 4, 0, 4, 0,
  10, 8, 7, 8, 7, 0, 7, 0, 7, 4, 6, 4, 10, 0, 9, 0,
  0, 0, 10, 10, 0, 0, 3, 1, 0, 0, 9, 7, 0, 0, 10, 0,
  10, 8, 0, 0, 7, 0, 0, 0, 10, 5, 0, 0, 10, 0, 0, 0]

private theorem word_11100_cert :
    ∀ r : Fin 32, ∀ a z : Bool,
      hZ11100[stripStep 5 a z r.val]! ≤ 11 ∧
      gZ11100[edgeIdx 4 (r.val / 2) (stripStep 5 a z r.val / 2)]! ≤ 10 ∧
      17 * (r.val % 2) + 0 + hZ11100[r.val]! +
        gZ11100[edgeIdx 4 (r.val % 16) (stripStep 5 a z r.val % 16)]! ≤
      9 + (if r.val % 32 = 7 then 6 else 0) + hZ11100[stripStep 5 a z r.val]! +
        gZ11100[edgeIdx 4 (r.val / 2) (stripStep 5 a z r.val / 2)]! := by
  decide +kernel

/-- Unconditional upper price for the Molina word `11100`:
`17 B ≤ 9 K N + 6 Z_11100 + 11 K + 10 N`. -/
theorem bulk_upper_11100_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    17 * pooled x p S K N ≤ 9 * (K * N) + 6 * countWord 5 7 x p S K N + 11 * K + 10 * N := by
  have hb := upper_patch_bound 4 9 17 11 10 (fun _ _ => 0)
    (fun r _ => if r % 32 = 7 then 6 else 0)
    (fun r => hZ11100[r]!) (fun r s => gZ11100[edgeIdx 4 r s]!)
    word_11100_cert x p S K N
  rw [patchCost_zero, patchCost_word 4 5 7 6 (by decide), Nat.add_zero] at hb
  exact hb

/-- Excluding `11100` drops the bulk ceiling from `3/5` to the sharp ceiling `9/17`. -/
theorem bulk_upper_no_11100 (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWordOn 5 7 x p S K N) :
    17 * pooled x p S K N ≤ 9 * (K * N) + 11 * K + 10 * N := by
  have hb := bulk_upper_11100_price x p S K N
  rw [countWord_eq_zero_of_noWordOn hno, Nat.mul_zero, Nat.add_zero] at hb
  exact hb

def bothUpperMask : Nat := 0x210000001001020000100008000080000800008400000004000000000024008000020040000000100000000088000200000000000400000000000

def outsideMolinaOrRing17 (r s : Nat) : Nat :=
  if bothUpperMask.testBit (edgeIdx 7 r s) then 0 else 1

private def hTwoWave : Array Nat := #[
  365, 68, 191, 9, 327, 62, 230, 101, 395, 0, 125, 0, 136, 24, 269, 39,
  339, 25, 302, 0, 327, 150, 210, 101, 395, 96, 202, 0, 180, 63, 167, 101,
  395, 10, 181, 0, 275, 0, 7, 50, 395, 69, 62, 0, 100, 54, 110, 52,
  395, 67, 187, 0, 255, 62, 213, 40, 324, 26, 29, 0, 376, 164, 173, 86,
  395, 78, 269, 116, 395, 109, 287, 173, 395, 0, 125, 4, 395, 241, 342, 119,
  395, 74, 312, 0, 395, 223, 220, 132, 395, 96, 221, 51, 395, 207, 173, 106,
  395, 10, 174, 11, 395, 119, 0, 0, 395, 62, 106, 30, 186, 54, 191, 126,
  395, 67, 187, 14, 395, 192, 206, 60, 339, 26, 36, 0, 347, 164, 191, 86]
private def gTwoWave : Array Nat := #[
  395, 395, 395, 309, 231, 57, 183, 0, 395, 216, 136, 136, 190, 4, 190, 0,
  395, 227, 251, 221, 190, 36, 183, 0, 194, 73, 118, 42, 353, 14, 297, 7,
  395, 362, 395, 358, 115, 19, 115, 10, 395, 210, 255, 217, 306, 0, 313, 0,
  395, 337, 395, 256, 210, 38, 210, 0, 346, 37, 226, 60, 374, 53, 370, 42,
  395, 395, 395, 381, 217, 47, 87, 54, 160, 93, 189, 93, 181, 0, 181, 0,
  391, 303, 395, 222, 221, 30, 221, 0, 395, 14, 276, 89, 321, 0, 321, 0,
  395, 372, 395, 353, 223, 0, 72, 0, 265, 144, 197, 127, 375, 7, 326, 0,
  380, 266, 163, 186, 279, 0, 279, 3, 395, 242, 348, 185, 395, 78, 385, 0,
  0, 0, 395, 366, 0, 0, 276, 106, 0, 0, 378, 191, 0, 0, 193, 0,
  0, 0, 290, 203, 0, 0, 257, 45, 0, 0, 328, 292, 0, 0, 373, 82,
  0, 0, 395, 349, 0, 0, 65, 0, 0, 0, 329, 267, 0, 0, 337, 4,
  0, 0, 220, 256, 0, 0, 337, 62, 0, 0, 370, 189, 0, 0, 385, 0,
  395, 395, 0, 0, 228, 33, 0, 0, 279, 213, 0, 0, 124, 0, 0, 0,
  391, 289, 0, 0, 251, 74, 0, 0, 395, 93, 0, 0, 395, 81, 0, 0,
  395, 379, 0, 0, 230, 0, 0, 0, 395, 277, 0, 0, 395, 0, 0, 0,
  395, 266, 0, 0, 279, 14, 0, 0, 395, 213, 0, 0, 395, 98, 0, 0]

private theorem two_wave_upper_cert :
    ∀ r : Fin 128, ∀ a z : Bool,
      hTwoWave[stripStep 7 a z r.val]! ≤ 395 ∧
      gTwoWave[edgeIdx 6 (r.val / 2) (stripStep 7 a z r.val / 2)]! ≤ 395 ∧
      578 * (r.val % 2) + 7 * outsideMolinaOrRing17 r.val (stripStep 7 a z r.val) + hTwoWave[r.val]! +
        gTwoWave[edgeIdx 6 (r.val % 64) (stripStep 7 a z r.val % 64)]! ≤
      306 + (if r.val % 32 = 7 then 204 else 0) + hTwoWave[stripStep 7 a z r.val]! +
        gTwoWave[edgeIdx 6 (r.val / 2) (stripStep 7 a z r.val / 2)]! := by
  decide +kernel

private theorem patchCost_scale (W c : Nat) (cost : Nat → Nat → Nat) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    patchCost W (fun r s => c * cost r s) x p S K N = c * patchCost W cost x p S K N := by
  induction N with
  | zero => simp [patchCost]
  | succ n ih =>
    rw [patchCost, patchCost, ih, Nat.mul_add]
    congr 1
    clear ih
    induction K with
    | zero => simp [sumBelow]
    | succ k ihk => rw [sumBelow, sumBelow, ihk, Nat.mul_add]

/-- Exact upper-side analogue of `R459`'s unconditional two-wave stability price:
`578 B + 7 D_(molina5 ∪ ring17) ≤ 306 K N + 204 Z_11100 + 395 K + 395 N`. -/
theorem bulk_upper_11100_stability (x : Int → Bool) (p : Int) (S K N : Nat) :
    578 * pooled x p S K N + 7 * patchCost 6 outsideMolinaOrRing17 x p S K N ≤
      306 * (K * N) + 204 * countWord 5 7 x p S K N + 395 * K + 395 * N := by
  have hb := upper_patch_bound 6 306 578 395 395
    (fun r s => 7 * outsideMolinaOrRing17 r s)
    (fun r _ => if r % 32 = 7 then 204 else 0)
    (fun r => hTwoWave[r]!) (fun r s => gTwoWave[edgeIdx 6 r s]!)
    two_wave_upper_cert x p S K N
  rw [patchCost_scale, patchCost_word 6 5 7 204 (by decide)] at hb
  exact hb

/-! ### 4. Periodic ring machinery and explicit witnesses (`ring17`, `diag3`, `diag8White`, `diag8Black`) -/

def ringStepAux (L r : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let acc := ringStepAux L r m
    let lm := if m = 0 then L - 1 else m - 1
    let rm := if m + 1 = L then 0 else m + 1
    if rule (r.testBit lm) (r.testBit m) (r.testBit rm) then acc ||| (1 <<< m) else acc

/-- One step of Rule 30 on an `L`-bit cyclic ring represented as a `Nat`. -/
def ringStep (L r : Nat) : Nat := ringStepAux L r L

def ringEvol (L r : Nat) : Nat → Nat
  | 0 => r
  | t + 1 => ringStep L (ringEvol L r t)

def periodicBits (L r : Nat) (j : Int) : Bool :=
  r.testBit (j % (L : Int)).toNat

private theorem testBit_one_of_pos (k : Nat) (hk : 0 < k) : (1 : Nat).testBit k = false := by
  have hlt : (1 : Nat) < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

private theorem ringStepAux_testBit (L r m i : Nat) :
    (ringStepAux L r m).testBit i =
      if i < m then
        rule (r.testBit (if i = 0 then L - 1 else i - 1))
             (r.testBit i)
             (r.testBit (if i + 1 = L then 0 else i + 1))
      else false := by
  induction m with
  | zero => simp [ringStepAux]
  | succ m ih =>
    unfold ringStepAux
    dsimp only
    cases hrv : rule (r.testBit (if m = 0 then L - 1 else m - 1))
      (r.testBit m) (r.testBit (if m + 1 = L then 0 else m + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases him : i = m
      · subst him; simp [hrv]
      · by_cases hlt : i < m
        · simp [hlt, show i < m + 1 by omega]
        · simp [hlt, show ¬ (i < m + 1) by omega]
    · simp only [↓reduceIte, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases him : i = m
      · subst him; simp [hrv]
      · by_cases hlt : i < m
        · simp [hlt, show i < m + 1 by omega, show ¬ (m ≤ i) by omega]
        · have hpos : 0 < i - m := by omega
          simp [hlt, show ¬ (i < m + 1) by omega, testBit_one_of_pos (i - m) hpos]

private theorem ringStep_testBit (L r i : Nat) (hi : i < L) :
    (ringStep L r).testBit i =
      rule (r.testBit (if i = 0 then L - 1 else i - 1))
           (r.testBit i)
           (r.testBit (if i + 1 = L then 0 else i + 1)) := by
  unfold ringStep
  simpa [hi] using ringStepAux_testBit L r L i

private theorem emod_toNat_lt (j : Int) (L : Nat) (hL : 0 < L) :
    (j % (L : Int)).toNat < L := by
  have h1 := Int.emod_nonneg j (by omega : (L : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos j (by omega : (0 : Int) < L)
  omega

private theorem emod_add_nat (j : Int) (k L : Nat) (hL : 0 < L) :
    ((j + (k : Int)) % (L : Int)).toNat = ((j % (L : Int)).toNat + k) % L := by
  have h1 := Int.emod_nonneg j (by omega : (L : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos j (by omega : (0 : Int) < L)
  have hadd : (j + (k : Int)) % (L : Int) = (j % (L : Int) + (k : Int)) % (L : Int) := by
    calc (j + (k : Int)) % (L : Int)
      _ = (j % (L : Int) + (k : Int) % (L : Int)) % (L : Int) := Int.add_emod ..
      _ = ((j % (L : Int)) % (L : Int) + (k : Int) % (L : Int)) % (L : Int) := by rw [Int.emod_emod]
      _ = (j % (L : Int) + (k : Int)) % (L : Int) := (Int.add_emod ..).symm
  rw [hadd]
  have heq : j % (L : Int) + (k : Int) = (((j % (L : Int)).toNat + k : Nat) : Int) := by omega
  rw [heq]
  omega

private theorem emod_sub_one (j : Int) (L : Nat) (hL : 0 < L) :
    ((j - 1) % (L : Int)).toNat =
      if (j % (L : Int)).toNat = 0 then L - 1 else (j % (L : Int)).toNat - 1 := by
  have h1 := Int.emod_nonneg j (by omega : (L : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos j (by omega : (0 : Int) < L)
  have hsub : (j - 1) % (L : Int) = (j % (L : Int) - 1) % (L : Int) := by
    calc (j - 1) % (L : Int)
      _ = (j % (L : Int) - 1 % (L : Int)) % (L : Int) := Int.sub_emod ..
      _ = ((j % (L : Int)) % (L : Int) - 1 % (L : Int)) % (L : Int) := by rw [Int.emod_emod]
      _ = (j % (L : Int) - 1) % (L : Int) := (Int.sub_emod ..).symm
  rw [hsub]
  split
  · rename_i hz
    have hm0 : j % (L : Int) = 0 := by omega
    rw [hm0]
    have hneg : ((0 : Int) - 1) % (L : Int) = ((L - 1 : Nat) : Int) := by
      have : (0 : Int) - 1 = (-1) * (L : Int) + ((L - 1 : Nat) : Int) := by omega
      rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hneg]; omega
  · rename_i hnz
    have hlt : (j % (L : Int) - 1) % (L : Int) = j % (L : Int) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hlt]; omega

private theorem emod_add_one (j : Int) (L : Nat) (hL : 0 < L) :
    ((j + 1) % (L : Int)).toNat =
      if (j % (L : Int)).toNat + 1 = L then 0 else (j % (L : Int)).toNat + 1 := by
  have hlt := emod_toNat_lt j L hL
  have h1 := emod_add_nat j 1 L hL
  change ((j + 1) % (L : Int)).toNat = _ at h1
  rw [h1]
  split
  · rename_i heq; rw [heq, Nat.mod_self]
  · rename_i hne; exact Nat.mod_eq_of_lt (by omega)

private theorem evol_periodicBits (L r : Nat) (hL : 0 < L) (t : Nat) (j : Int) :
    evol (periodicBits L r) t j = periodicBits L (ringEvol L r t) j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [evol, ringEvol, periodicBits]
    rw [ih (j - 1), ih j, ih (j + 1)]
    simp only [periodicBits]
    rw [ringStep_testBit L (ringEvol L r t) _ (emod_toNat_lt j L hL),
        emod_sub_one j L hL, emod_add_one j L hL]

private theorem periodicBits_add_period (L r : Nat) (j : Int) :
    periodicBits L r (j + (L : Int)) = periodicBits L r j := by
  unfold periodicBits
  rw [Int.add_emod_right]

private def popcountL (L r : Nat) : Nat :=
  score r.testBit L

private theorem score_congr' (k : Nat) (f g : Nat → Bool) (h : ∀ j < k, f j = g j) :
    score f k = score g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [score, score, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem score_periodic_shift (L r : Nat) (hL : 0 < L) (p : Int) :
    score (fun j => periodicBits L r (p + (j : Int))) L = popcountL L r := by
  have hrot : ∀ q < L, score (fun j => r.testBit ((q + j) % L)) L = score r.testBit L := by
    intro q hq
    have hsplit : ∀ k ≤ L,
        score (fun j => r.testBit ((q + j) % L)) k =
        if k ≤ L - q then
          score (fun j => r.testBit (q + j)) k
        else
          score (fun j => r.testBit (q + j)) (L - q) + score r.testBit (k - (L - q)) := by
      intro k hk
      induction k with
      | zero => simp [score]
      | succ k ih =>
        rw [score, ih (by omega)]
        by_cases hle : k + 1 ≤ L - q
        · have hk1 : k ≤ L - q := by omega
          have hmod : (q + k) % L = q + k := Nat.mod_eq_of_lt (by omega)
          simp [hle, hk1, hmod, score]
        · by_cases hk1 : k ≤ L - q
          · have hkeq : k = L - q := by omega
            subst hkeq
            have hmod : (q + (L - q)) % L = 0 := by rw [Nat.add_sub_cancel' (by omega)]; exact Nat.mod_self L
            simp [hle, hmod, score]
          · have hsub : k + 1 - (L - q) = (k - (L - q)) + 1 := by omega
            have hmod : (q + k) % L = k - (L - q) := by
              have : q + k = L + (k - (L - q)) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simp only [hle, hk1, ite_false, hsub, score, hmod, Nat.add_assoc]
    have hLval := hsplit L (Nat.le_refl L)
    by_cases hq0 : q = 0
    · subst hq0
      exact score_congr' L _ _ (fun j hj => by rw [Nat.zero_add, Nat.mod_eq_of_lt hj])
    · have hnot : ¬ (L ≤ L - q) := by omega
      simp only [hnot, ite_false, show L - (L - q) = q by omega] at hLval
      rw [hLval]
      have hcat : ∀ a b, score r.testBit (a + b) = score r.testBit a + score (fun j => r.testBit (a + j)) b := by
        intro a b; induction b with
        | zero => simp [score]
        | succ b ihb => rw [show a + (b + 1) = (a + b) + 1 by omega, score, score, ihb, Nat.add_assoc]
      have htot := hcat q (L - q)
      rw [Nat.add_sub_cancel' (by omega)] at htot
      omega
  have hq : (p % (L : Int)).toNat < L := emod_toNat_lt p L hL
  have hcongr : score (fun j => periodicBits L r (p + (j : Int))) L =
      score (fun j => r.testBit (((p % (L : Int)).toNat + j) % L)) L :=
    score_congr' L _ _ (fun j _ => by unfold periodicBits; rw [emod_add_nat p j L hL])
  rw [hcongr]
  exact hrot _ hq

private theorem score_periodic_mul (L r : Nat) (hL : 0 < L) (p : Int) (a : Nat) :
    score (fun j => periodicBits L r (p + (j : Int))) (L * a) = a * popcountL L r := by
  induction a with
  | zero => simp [score]
  | succ a ih =>
    have hcat : ∀ m n (f : Nat → Bool), score f (m + n) = score f m + score (fun k => f (m + k)) n := by
      intro m n f; induction n with
      | zero => simp [score]
      | succ n ihn => rw [show m + (n + 1) = (m + n) + 1 by omega, score, score, ihn, Nat.add_assoc]
    rw [Nat.mul_succ, hcat, ih]
    have hshift : score (fun k => periodicBits L r (p + ((L * a + k : Nat) : Int))) L =
        score (fun k => periodicBits L r ((p + ((L * a : Nat) : Int)) + (k : Int))) L :=
      score_congr' L _ _ (fun k _ => by congr 1; omega)
    rw [hshift, score_periodic_shift L r hL, Nat.succ_mul]

private theorem pooled_ring_block (L r P total : Nat) (hL : 0 < L)
    (hstep : ∀ t, popcountL L (ringEvol L r (t + P)) = popcountL L (ringEvol L r t))
    (hsum : sumBelow (fun t => popcountL L (ringEvol L r t)) P = total)
    (p : Int) (S a b : Nat) :
    pooled (periodicBits L r) p S (L * a) (P * b) = total * a * b := by
  have hrow (t : Nat) : score (fun j => evol (periodicBits L r) t (p + (j : Int))) (L * a) =
      a * popcountL L (ringEvol L r t) := by
    rw [score_congr' (L * a) _ _ (fun j _ => evol_periodicBits L r hL t (p + (j : Int)))]
    exact score_periodic_mul L (ringEvol L r t) hL p a
  have hper_sum (T : Nat) : sumBelow (fun t => popcountL L (ringEvol L r (T + t))) P = total := by
    induction T with
    | zero =>
      have : sumBelow (fun t => popcountL L (ringEvol L r (0 + t))) P =
          sumBelow (fun t => popcountL L (ringEvol L r t)) P := by
        congr 1; funext t; rw [Nat.zero_add]
      rw [this, hsum]
    | succ T ih =>
      have h1 : sumBelow (fun t => popcountL L (ringEvol L r (T + t))) (P + 1) =
          sumBelow (fun t => popcountL L (ringEvol L r (T + t))) P +
          popcountL L (ringEvol L r (T + P)) := rfl
      have hshift : ∀ n (f : Nat → Nat), sumBelow f (n + 1) = f 0 + sumBelow (fun k => f (k + 1)) n := by
        intro n f; induction n with
        | zero => simp [sumBelow]
        | succ n ihn => rw [sumBelow, ihn, sumBelow, Nat.add_assoc]
      have h2 := hshift P (fun t => popcountL L (ringEvol L r (T + t)))
      have h2' : sumBelow (fun k => popcountL L (ringEvol L r (T + (k + 1)))) P =
          sumBelow (fun k => popcountL L (ringEvol L r (T + 1 + k))) P := by
        congr 1; funext k; congr 2; omega
      have hT0 : popcountL L (ringEvol L r (T + 0)) = popcountL L (ringEvol L r T) := by rw [Nat.add_zero]
      rw [hT0, h2'] at h2
      have hp := hstep T
      rw [ih, hp] at h1
      omega
  have hpooled_eq (N : Nat) :
      pooled (periodicBits L r) p S (L * a) N =
      a * sumBelow (fun t => popcountL L (ringEvol L r (S + t))) N := by
    induction N with
    | zero => simp [pooled, sumBelow]
    | succ n ih => rw [pooled, sumBelow, ih, hrow (S + n), Nat.mul_add]
  rw [hpooled_eq]
  induction b with
  | zero => simp [sumBelow]
  | succ b ihb =>
    rw [Nat.mul_succ, sumBelow_add_split, Nat.mul_add, ihb]
    have hblk : sumBelow (fun k => popcountL L (ringEvol L r (S + (P * b + k)))) P = total := by
      have := hper_sum (S + P * b)
      have heq : sumBelow (fun k => popcountL L (ringEvol L r (S + (P * b + k)))) P =
          sumBelow (fun k => popcountL L (ringEvol L r (S + P * b + k))) P := by
        congr 1; funext k; rw [Nat.add_assoc]
      rw [heq, this]
    rw [hblk, Nat.mul_succ]
    have : a * total = total * a := Nat.mul_comm a total
    omega

def ringRotLeftAux (L k r : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let acc := ringRotLeftAux L k r m
    if r.testBit ((m + k) % L) then acc ||| (1 <<< m) else acc

/-- Rotate an `L`-bit ring left by `k` cells: bit `i` of `ringRotLeft L k r`
is bit `(i + k) % L` of `r`. -/
def ringRotLeft (L k r : Nat) : Nat := ringRotLeftAux L k r L

private theorem ringRotLeftAux_testBit (L k r m i : Nat) :
    (ringRotLeftAux L k r m).testBit i = if i < m then r.testBit ((i + k) % L) else false := by
  induction m with
  | zero => simp [ringRotLeftAux]
  | succ m ih =>
    unfold ringRotLeftAux
    dsimp only
    cases hrv : r.testBit ((m + k) % L)
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases him : i = m
      · subst him; simp [hrv]
      · by_cases hlt : i < m
        · simp [hlt, show i < m + 1 by omega]
        · simp [hlt, show ¬ (i < m + 1) by omega]
    · simp only [↓reduceIte, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases him : i = m
      · subst him; simp [hrv]
      · by_cases hlt : i < m
        · simp [hlt, show i < m + 1 by omega, show ¬ (m ≤ i) by omega]
        · have hpos : 0 < i - m := by omega
          simp [hlt, show ¬ (i < m + 1) by omega, testBit_one_of_pos (i - m) hpos]

private theorem ringRotLeft_testBit (L k r i : Nat) (hi : i < L) :
    (ringRotLeft L k r).testBit i = r.testBit ((i + k) % L) := by
  unfold ringRotLeft
  simpa [hi] using ringRotLeftAux_testBit L k r L i

private theorem periodicBits_ringRotLeft (L k r : Nat) (hL : 0 < L) (j : Int) :
    periodicBits L (ringRotLeft L k r) j = periodicBits L r (j + (k : Int)) := by
  unfold periodicBits
  rw [ringRotLeft_testBit L k r _ (emod_toNat_lt j L hL), ← emod_add_nat j k L hL]

private theorem evol_shift_comm (x : Int → Bool) (d : Int) (t : Nat) (j : Int) :
    evol (fun i => x (i + d)) t j = evol x t (j + d) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [evol]
    rw [ih (j - 1), ih j, ih (j + 1)]
    have h1 : j - 1 + d = j + d - 1 := by omega
    have h2 : j + 1 + d = j + d + 1 := by omega
    rw [h1, h2]

private theorem evol_add_time (x : Int → Bool) (a b : Nat) (j : Int) :
    evol x (a + b) j = evol (fun i => evol x a i) b j := by
  induction b generalizing j with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [evol]
    rw [ih (j - 1), ih j, ih (j + 1)]

private theorem diag_period_of_ring (L P r : Nat) (hL : 0 < L)
    (hrot : ringEvol L r P = ringRotLeft L P r) (t : Nat) (j : Int) :
    evol (periodicBits L r) (t + P) (j - (P : Int)) = evol (periodicBits L r) t j := by
  rw [Nat.add_comm t P, evol_add_time]
  have heq : (fun i => evol (periodicBits L r) P i) = (fun i => periodicBits L r (i + (P : Int))) := by
    funext i
    rw [evol_periodicBits L r hL P i, hrot, periodicBits_ringRotLeft L P r hL i]
  rw [heq, evol_shift_comm]
  congr 1; omega

private theorem popcountL_diag_step (L P r : Nat) (hL : 0 < L)
    (hrot : ringEvol L r P = ringRotLeft L P r) (t : Nat) :
    popcountL L (ringEvol L r (t + P)) = popcountL L (ringEvol L r t) := by
  have h1 := score_periodic_shift L (ringEvol L r (t + P)) hL (-(P : Int))
  have h2 := score_periodic_shift L (ringEvol L r t) hL 0
  rw [← h1, ← h2]
  apply score_congr' L
  intro j _
  rw [← evol_periodicBits L r hL (t + P), ← evol_periodicBits L r hL t]
  have := diag_period_of_ring L P r hL hrot t (0 + (j : Int))
  simpa only [show -(P : Int) + (j : Int) = 0 + (j : Int) - (P : Int) by omega] using this

/-! #### 4a. Sharp `9/17` witness `ring17Row` (no `11100`, temporal period 17) -/

def ring17Init : Nat := 0x174d8
def ring17Row (j : Int) : Bool := periodicBits 17 ring17Init j

private theorem ring17_evol_17 : ringEvol 17 ring17Init 17 = ring17Init := by decide +kernel
private theorem ring17_pop_sum : sumBelow (fun t => popcountL 17 (ringEvol 17 ring17Init t)) 17 = 153 := by decide +kernel

private def ringNo11100 (L r T : Nat) : Bool :=
  allBelow (fun t =>
    let row := ringEvol L r t
    allBelow (fun i =>
      !(row.testBit i && row.testBit ((i + 1) % L) && row.testBit ((i + 2) % L) &&
        !(row.testBit ((i + 3) % L)) && !(row.testBit ((i + 4) % L)))) L) T

private theorem ring17_no11100_check : ringNo11100 17 ring17Init 17 = true := by decide +kernel

private theorem ring17_evol_shift (k : Nat) :
    ringEvol 17 ring17Init (k + 17) = ringEvol 17 ring17Init k := by
  induction k with
  | zero => rw [Nat.zero_add]; exact ring17_evol_17
  | succ k ih =>
    rw [show (k + 1) + 17 = (k + 17) + 1 by omega]
    exact congrArg (ringStep 17) ih

theorem ring17_period (t : Nat) (j : Int) : evol ring17Row (t + 17) j = evol ring17Row t j := by
  unfold ring17Row
  rw [evol_periodicBits 17 ring17Init (by decide), evol_periodicBits 17 ring17Init (by decide),
      ring17_evol_shift t]

theorem ring17_attains (p : Int) (S a b : Nat) :
    pooled ring17Row p S (17 * a) (17 * b) = 153 * a * b :=
  pooled_ring_block 17 ring17Init 17 153 (by decide)
    (fun t => congrArg (popcountL 17) (ring17_evol_shift t)) ring17_pop_sum p S a b

theorem ring17_no_11100 (p : Int) (S K N : Nat) : NoWordOn 5 7 ring17Row p S K N := by
  intro n _ i _ h7
  have hper_mod : ∀ t, ringEvol 17 ring17Init t = ringEvol 17 ring17Init (t % 17) := by
    intro t
    have hdiv : ∀ q, ringEvol 17 ring17Init (17 * q + t % 17) = ringEvol 17 ring17Init (t % 17) := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        rw [show 17 * (q + 1) + t % 17 = (17 * q + t % 17) + 17 by omega, ring17_evol_shift, ih]
    rw [← hdiv (t / 17), show 17 * (t / 17) + t % 17 = t by omega]
  have hbit (k : Nat) (hk : k < 5) :
      evol ring17Row (S + n) (p + (i : Int) + (k : Int)) = (7 : Nat).testBit k := by
    have h := (encAt_encRowAt ring17Row 5 (S + n) (p + (i : Int) - 1)).2 k hk
    rw [h7, show p + (i : Int) - 1 + 1 + (k : Int) = p + (i : Int) + (k : Int) by omega] at h
    exact h.symm
  have hb0 : evol ring17Row (S + n) (p + (i : Int) + ((0 : Nat) : Int)) = true := hbit 0 (by decide)
  have hb1 : evol ring17Row (S + n) (p + (i : Int) + ((1 : Nat) : Int)) = true := hbit 1 (by decide)
  have hb2 : evol ring17Row (S + n) (p + (i : Int) + ((2 : Nat) : Int)) = true := hbit 2 (by decide)
  have hb3 : evol ring17Row (S + n) (p + (i : Int) + ((3 : Nat) : Int)) = false := hbit 3 (by decide)
  have hb4 : evol ring17Row (S + n) (p + (i : Int) + ((4 : Nat) : Int)) = false := hbit 4 (by decide)
  let t0 := (S + n) % 17
  let row := ringEvol 17 ring17Init t0
  let i0 := ((p + (i : Int)) % ((17 : Nat) : Int)).toNat
  have hi0 : i0 < 17 := emod_toNat_lt (p + (i : Int)) 17 (by decide)
  have hr (k : Nat) : evol ring17Row (S + n) (p + (i : Int) + (k : Int)) = row.testBit ((i0 + k) % 17) := by
    unfold ring17Row
    rw [evol_periodicBits 17 ring17Init (by decide), hper_mod (S + n)]
    unfold periodicBits
    rw [emod_add_nat (p + (i : Int)) k 17 (by decide)]
  have hc1 := allBelow_sound ring17_no11100_check t0 (Nat.mod_lt _ (by decide))
  have hc2 := allBelow_sound hc1 i0 hi0
  have r0 : row.testBit i0 = true := by
    have := hr 0; rw [Nat.add_zero, Nat.mod_eq_of_lt hi0] at this
    exact this.symm.trans hb0
  have r1 : row.testBit ((i0 + 1) % 17) = true := (hr 1).symm.trans hb1
  have r2 : row.testBit ((i0 + 2) % 17) = true := (hr 2).symm.trans hb2
  have r3 : row.testBit ((i0 + 3) % 17) = false := (hr 3).symm.trans hb3
  have r4 : row.testBit ((i0 + 4) % 17) = false := (hr 4).symm.trans hb4
  simp [row, r0, r1, r2, r3, r4] at hc2

/-! #### 4b. Permanently biased diagonal-periodic western strip witnesses (`P = 3` and dyadic `P = 8`) -/

def diag3Init : Nat := 0xe8d95c5a9
def diag3Row (j : Int) : Bool := periodicBits 36 diag3Init j

private theorem diag3_rot : ringEvol 36 diag3Init 3 = ringRotLeft 36 3 diag3Init := by decide +kernel
private theorem diag3_pop : sumBelow (fun t => popcountL 36 (ringEvol 36 diag3Init t)) 3 = 57 := by decide +kernel
private theorem diag3_z :
    allBelow (fun t => !(ringEvol 36 diag3Init t).testBit ((37 - t) % 36)) 3 = true := by decide +kernel

/-- Left-moving diagonal period `P = 3` with spatial period `36`, permanently white diagonal,
and exact bulk black density `57 / 108 = 19 / 36 > 1 / 2` (`+1/36` permanent black excess). -/
theorem diag3_diag_period (t : Nat) (j : Int) : evol diag3Row (t + 3) (j - 3) = evol diag3Row t j :=
  diag_period_of_ring 36 3 diag3Init (by decide) diag3_rot t j

theorem diag3_space_period (t : Nat) (j : Int) : evol diag3Row t (j + 36) = evol diag3Row t j := by
  unfold diag3Row
  rw [evol_periodicBits 36 diag3Init (by decide), evol_periodicBits 36 diag3Init (by decide)]
  exact periodicBits_add_period 36 (ringEvol 36 diag3Init t) j

theorem diag3_has_white_diag : ∀ t : Nat, evol diag3Row t (1 - (t : Int)) = false := by
  intro t
  have hmod : ∀ q r, r < 3 → evol diag3Row (3 * q + r) (1 - ((3 * q + r : Nat) : Int)) =
      evol diag3Row r (1 - (r : Int)) := by
    intro q r _
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep := diag3_diag_period (3 * q + r) (1 - ((3 * q + r : Nat) : Int))
      rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by omega,
          show 1 - (((3 * q + r) + 3 : Nat) : Int) = (1 - ((3 * q + r : Nat) : Int)) - 3 by omega,
          hstep, ih]
  rw [show t = 3 * (t / 3) + t % 3 by omega, hmod (t / 3) (t % 3) (Nat.mod_lt t (by decide))]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  have hz := allBelow_sound diag3_z (t % 3) hlt
  have hidx : ((1 - ((t % 3 : Nat) : Int)) % ((36 : Nat) : Int)).toNat = (37 - t % 3) % 36 := by omega
  unfold diag3Row
  rw [evol_periodicBits 36 diag3Init (by decide)]
  unfold periodicBits
  rw [hidx]
  cases hv : (ringEvol 36 diag3Init (t % 3)).testBit ((37 - t % 3) % 36)
  · rfl
  · simp [hv] at hz

theorem diag3_attains (p : Int) (S a b : Nat) :
    pooled diag3Row p S (36 * a) (3 * b) = 57 * a * b :=
  pooled_ring_block 36 diag3Init 3 57 (by decide)
    (popcountL_diag_step 36 3 diag3Init (by decide) diag3_rot) diag3_pop p S a b

def diag8WhiteInit : Nat := 0x1db34819ff94198c044d894c485d0448
def diag8WhiteRow (j : Int) : Bool := periodicBits 128 diag8WhiteInit j

private theorem diag8White_rot :
    ringEvol 128 diag8WhiteInit 8 = ringRotLeft 128 8 diag8WhiteInit := by decide +kernel
private theorem diag8White_pop :
    sumBelow (fun t => popcountL 128 (ringEvol 128 diag8WhiteInit t)) 8 = 492 := by decide +kernel
private theorem diag8White_z :
    allBelow (fun t => !(ringEvol 128 diag8WhiteInit t).testBit ((129 - t) % 128)) 8 = true := by
  decide +kernel

/-- Dyadic left-moving diagonal period `P = 8` with spatial period `128`, permanently white diagonal,
and exact bulk black density `492 / 1024 = 123 / 256 < 1 / 2` (permanent `-5/256` white excess). -/
theorem diag8White_diag_period (t : Nat) (j : Int) :
    evol diag8WhiteRow (t + 8) (j - 8) = evol diag8WhiteRow t j :=
  diag_period_of_ring 128 8 diag8WhiteInit (by decide) diag8White_rot t j

theorem diag8White_space_period (t : Nat) (j : Int) :
    evol diag8WhiteRow t (j + 128) = evol diag8WhiteRow t j := by
  unfold diag8WhiteRow
  rw [evol_periodicBits 128 diag8WhiteInit (by decide), evol_periodicBits 128 diag8WhiteInit (by decide)]
  exact periodicBits_add_period 128 (ringEvol 128 diag8WhiteInit t) j

theorem diag8White_has_white_diag : ∀ t : Nat, evol diag8WhiteRow t (1 - (t : Int)) = false := by
  intro t
  have hmod : ∀ q r, r < 8 → evol diag8WhiteRow (8 * q + r) (1 - ((8 * q + r : Nat) : Int)) =
      evol diag8WhiteRow r (1 - (r : Int)) := by
    intro q r _
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep := diag8White_diag_period (8 * q + r) (1 - ((8 * q + r : Nat) : Int))
      rw [show 8 * (q + 1) + r = (8 * q + r) + 8 by omega,
          show 1 - (((8 * q + r) + 8 : Nat) : Int) = (1 - ((8 * q + r : Nat) : Int)) - 8 by omega,
          hstep, ih]
  rw [show t = 8 * (t / 8) + t % 8 by omega, hmod (t / 8) (t % 8) (Nat.mod_lt t (by decide))]
  have hlt : t % 8 < 8 := Nat.mod_lt t (by decide)
  have hz := allBelow_sound diag8White_z (t % 8) hlt
  have hidx : ((1 - ((t % 8 : Nat) : Int)) % ((128 : Nat) : Int)).toNat = (129 - t % 8) % 128 := by omega
  unfold diag8WhiteRow
  rw [evol_periodicBits 128 diag8WhiteInit (by decide)]
  unfold periodicBits
  rw [hidx]
  cases hv : (ringEvol 128 diag8WhiteInit (t % 8)).testBit ((129 - t % 8) % 128)
  · rfl
  · simp [hv] at hz

theorem diag8White_attains (p : Int) (S a b : Nat) :
    pooled diag8WhiteRow p S (128 * a) (8 * b) = 492 * a * b :=
  pooled_ring_block 128 diag8WhiteInit 8 492 (by decide)
    (popcountL_diag_step 128 8 diag8WhiteInit (by decide) diag8White_rot) diag8White_pop p S a b

def diag8BlackInit : Nat := 0x128a7f655bbdc029f52c74f77
def diag8BlackRow (j : Int) : Bool := periodicBits 98 diag8BlackInit j

private theorem diag8Black_rot :
    ringEvol 98 diag8BlackInit 8 = ringRotLeft 98 8 diag8BlackInit := by decide +kernel
private theorem diag8Black_pop :
    sumBelow (fun t => popcountL 98 (ringEvol 98 diag8BlackInit t)) 8 = 394 := by decide +kernel

/-- Dyadic left-moving diagonal period `P = 8` with spatial period `98`,
and exact bulk black density `394 / 784 = 197 / 392 > 1 / 2` (permanent `+1/392` black excess). -/
theorem diag8Black_diag_period (t : Nat) (j : Int) :
    evol diag8BlackRow (t + 8) (j - 8) = evol diag8BlackRow t j :=
  diag_period_of_ring 98 8 diag8BlackInit (by decide) diag8Black_rot t j

theorem diag8Black_space_period (t : Nat) (j : Int) :
    evol diag8BlackRow t (j + 98) = evol diag8BlackRow t j := by
  unfold diag8BlackRow
  rw [evol_periodicBits 98 diag8BlackInit (by decide), evol_periodicBits 98 diag8BlackInit (by decide)]
  exact periodicBits_add_period 98 (ringEvol 98 diag8BlackInit t) j

theorem diag8Black_attains (p : Int) (S a b : Nat) :
    pooled diag8BlackRow p S (98 * a) (8 * b) = 394 * a * b :=
  pooled_ring_block 98 diag8BlackInit 8 394 (by decide)
    (popcountL_diag_step 98 8 diag8BlackInit (by decide) diag8Black_rot) diag8Black_pop p S a b

end Ruliology.CellularAutomata.Rule30BulkUpperPrice
