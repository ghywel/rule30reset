import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30StripCertificates
import Ruliology.CellularAutomata.Rule30ParametricStripCertificates
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30PairedColumnRuns

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### Carried from the kit, newer than the verifier's commit: uniqueness of a strip encoding (kit PR #531), from Rule30PaddedWords -/

namespace Rule30PaddedWords
open Rule30ParametricStripCertificates

theorem encAt_unique {x : Int → Bool} {K t : Nat} {j : Int} {a b : Nat}
    (ha : EncAt x K t j a) (hb : EncAt x K t j b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · rw [ha.2 i hi, hb.2 i hi]
  · have hp : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb.1 hp)]

end Rule30PaddedWords

/-! ### Carried from the kit, newer than the verifier's commit: counts in stationary rectangles (Mateo Molina with GPT), from Rule30BulkStationaryDensity -/

namespace Rule30BulkStationaryDensity
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30StripCertificates (stripStep)
open Ruliology.CellularAutomata.Rule30ParametricStripCertificates (EncAt encAt_step encAt_encRowAt encRowAt)

def score (v : Nat→Bool) : Nat→Nat
  | 0 => 0
  | k+1 => score v k+(v k).toNat

def pooled (x : Int→Bool) (p : Int) (S K : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => pooled x p S K n+score (fun j=>evol x (S+n) (p+j)) K

end Rule30BulkStationaryDensity

/-! ### Carried from the kit, newer than the verifier's commit: finite sums (AIOvernight with Claude and Codex), from Rule30PeriodTwoLadder -/

namespace Rule30PeriodTwoLadder

/-- `sumBelow f N = f 0 + ⋯ + f (N - 1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_congr {f g : Nat → Nat} : ∀ n, (∀ k, k < n → f k = g k) →
    sumBelow f n = sumBelow g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumBelow]
    rw [sumBelow_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem sumBelow_add_distrib (f g : Nat → Nat) : ∀ n,
    sumBelow (fun k => f k + g k) n = sumBelow f n + sumBelow g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumBelow]
    rw [sumBelow_add_distrib f g n]; omega

theorem sumBelow_mul_right (f : Nat → Nat) (a : Nat) : ∀ n,
    sumBelow (fun k => f k * a) n = sumBelow f n * a
  | 0 => by simp [sumBelow]
  | n + 1 => by
    simp only [sumBelow]
    rw [sumBelow_mul_right f a n, Nat.add_mul]

theorem sumBelow_append (f : Nat → Nat) (m : Nat) : ∀ n,
    sumBelow f (m + n) = sumBelow f m + sumBelow (fun k => f (m + k)) n
  | 0 => rfl
  | n + 1 => by
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [sumBelow]
    rw [sumBelow_append f m n]; omega

theorem sumBelow_const (c : Nat) : ∀ n, sumBelow (fun _ => c) n = n * c
  | 0 => by simp [sumBelow]
  | n + 1 => by simp only [sumBelow]; rw [sumBelow_const c n, Nat.succ_mul]

theorem sumBelow_le_sumBelow {f g : Nat → Nat} :
    ∀ N : Nat, (∀ k < N, f k ≤ g k) → sumBelow f N ≤ sumBelow g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => by
    simp only [sumBelow]
    have ih := sumBelow_le_sumBelow N (fun k hk => h k (by omega))
    have hN := h N (by omega)
    omega

end Rule30PeriodTwoLadder

/-! ### Carried from the kit, newer than the verifier's commit: potentials on patches of two rows (Gareth Herbert, Gemini, Claude, GPT), from Rule30BulkLowerDensity -/

namespace Rule30BulkLowerDensity
set_option autoImplicit false
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ evol_restart evol_shift_all)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_mul_right sumBelow_add_distrib sumBelow_const)
open Rule30ParametricStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)
open Rule30BulkStationaryDensity (score pooled)
open Rule30PaddedWords (encAt_unique)

/-- No `L` adjacent white cells occur in the `K` columns from `p` at any tick from `S` to
`S + N`. -/
def NoWhiteRunOn (x : Int → Bool) (p : Int) (S K N : Nat) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), S ≤ t → t ≤ S + N → p ≤ i → i + (L : Int) ≤ p + (K : Int) →
    ∃ j : Nat, j < L ∧ evol x t (i + j) = true

/-- A score is a sum of bits. -/
theorem score_eq_sumBelow (v : Nat → Bool) (n : Nat) :
    score v n = sumBelow (fun j => (v j).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [score, sumBelow, ih]

private theorem pooled_eq_sumBelow (x : Int → Bool) (p : Int) (S K N : Nat) :
    pooled x p S K N = sumBelow (fun u => score (fun v => evol x (S + u) (p + v)) K) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pooled, sumBelow, ih]

/-- The total of a weight `w` over the patches of two rows and `W + 1` columns whose first cell, the
upper left one, lies in the `K × N` rectangle at column `p` and tick `S`. -/
def patchSum (W : Nat) (w : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Nat :=
  sumBelow (fun n => sumBelow (fun i => w (encRowAt x (S + n) (p + i - 1) (W + 1))
    (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) K) N

/-- Integer potentials on patches of two rows bound one weight `lhs` by another, `rhs`. A patch is a
word `r` of `W + 1` cells and the word below it, `stripStep (W + 1) a z r`, for the outside parents
`a` and `z`. `h` is charged to each word, and `g` to the two `W`-cell words that neighbouring patches
share. If the inequality holds on every patch of allowed words, then the totals over a rectangle differ
by at most the two boundary terms. -/
theorem patch_sum_bound (W T U : Nat) (lhs rhs : Nat → Nat → Nat)
    (allowed : Nat → Bool) (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), allowed r.val = true → ∀ a z : Bool,
      allowed (stripStep (W + 1) a z r.val) = true →
        h (stripStep (W + 1) a z r.val) ≤ T ∧
        g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
        lhs r.val (stripStep (W + 1) a z r.val) +
          h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
        rhs r.val (stripStep (W + 1) a z r.val) +
          h (stripStep (W + 1) a z r.val) +
          g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (seen : ∀ n ≤ N, ∀ i < K, allowed (encRowAt x (S + n) (p + i - 1) (W + 1)) = true) :
    patchSum W lhs x p S K N ≤ patchSum W rhs x p S K N + T * K + U * N := by
  let row (n i : Nat) := encRowAt x (S + n) (p + i - 1) (W + 1)
  let edge (n i : Nat) := encRowAt x (S + n) (p + i - 1) W
  have enc (n i : Nat) : EncAt x (W + 1) (S + n) (p + i - 1) (row n i) := encAt_encRowAt ..
  have low (n i : Nat) : row n i % 2 ^ W = edge n i := by
    refine encAt_unique (x := x) (t := S + n) (j := p + i - 1) (K := W)
      ⟨Nat.mod_lt _ (Nat.two_pow_pos W), fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_mod_two_pow, (enc n i).2 k (by omega)]; simp [hk]
  have high (n i : Nat) : row n i / 2 = edge n (i + 1) := by
    refine encAt_unique (x := x) (t := S + n) (j := p + (i + 1 : Nat) - 1) (K := W)
      ⟨by have := (enc n i).1; rw [Nat.pow_succ] at this; omega, fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_div_two, (enc n i).2 (k + 1) (by omega)]; congr 1; omega
  have cell (n i : Nat) (hn : n < N) (hi : i < K) :
      h (row (n + 1) i) ≤ T ∧ g (edge n (i + 1)) (edge (n + 1) (i + 1)) ≤ U ∧
      lhs (row n i) (row (n + 1) i) + h (row n i) + g (edge n i) (edge (n + 1) i) ≤
        rhs (row n i) (row (n + 1) i) + h (row (n + 1) i) +
          g (edge n (i + 1)) (edge (n + 1) (i + 1)) := by
    have next := encAt_unique (encAt_step (enc n i)) (enc (n + 1) i)
    have := checked ⟨row n i, (enc n i).1⟩ (seen n (by omega) i hi) _ _ (by
      rw [next]; exact seen (n + 1) (by omega) i hi)
    simp only [next] at this
    rwa [low, low, high, high] at this
  have line (n : Nat) (hn : n < N) (k : Nat) (hk : k ≤ K) :
      sumBelow (fun i => lhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row n i)) k + g (edge n 0) (edge (n + 1) 0) ≤
      sumBelow (fun i => rhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row (n + 1) i)) k + g (edge n k) (edge (n + 1) k) := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell n k hn (by omega)).2.2
      simp only [sumBelow]; omega
  rcases K with _ | K
  · simp [patchSum, sumBelow, sumBelow_const]
  have total (n : Nat) (hn : n ≤ N) :
      patchSum W lhs x p S (K + 1) n + sumBelow (fun i => h (row 0 i)) (K + 1) ≤
      patchSum W rhs x p S (K + 1) n + sumBelow (fun i => h (row n i)) (K + 1) + U * n := by
    induction n with
    | zero => simp [patchSum, sumBelow]
    | succ n ih =>
      have := ih (by omega); have := line n (by omega) (K + 1) (Nat.le_refl _)
      have := (cell n K (by omega) (by omega)).2.1
      have next (f : Nat → Nat → Nat) : patchSum W f x p S (K + 1) (n + 1) =
          patchSum W f x p S (K + 1) n + sumBelow (fun i => f (row n i) (row (n + 1) i)) (K + 1) := rfl
      rw [next, next, Nat.mul_succ]; omega
  rcases N with _ | N
  · simp [patchSum, sumBelow]
  have last (k : Nat) (hk : k ≤ K + 1) : sumBelow (fun i => h (row (N + 1) i)) k ≤ T * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell N k (by omega) (by omega)).1
      simp only [sumBelow, Nat.mul_succ]; omega
  have := total (N + 1) (Nat.le_refl _); have := last (K + 1) (Nat.le_refl _)
  omega

theorem patchSum_const (W c : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun _ _ => c) x p S K N = c * (K * N) := by
  simp only [patchSum, sumBelow_const]
  rw [Nat.mul_comm N, Nat.mul_comm K, Nat.mul_assoc]

theorem patchSum_add (W : Nat) (f g : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r s => f r s + g r s) x p S K N =
      patchSum W f x p S K N + patchSum W g x p S K N := by
  simp only [patchSum, sumBelow_add_distrib]

theorem patchSum_scale (W c : Nat) (f : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r s => c * f r s) x p S K N = c * patchSum W f x p S K N := by
  simp only [patchSum, Nat.mul_comm c, sumBelow_mul_right]

/-- The first cells of the patches are the cells of the rectangle. -/
theorem patchSum_black (W : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => r % 2) x p S K N = pooled x p S K N := by
  rw [pooled_eq_sumBelow]
  refine sumBelow_congr _ fun n _ => ?_
  rw [score_eq_sumBelow]
  refine sumBelow_congr _ fun i _ => ?_
  have := (encAt_encRowAt x (W + 1) (S + n) (p + i - 1)).2 0 (by omega)
  rw [Nat.testBit_zero, show p + (i : Int) - 1 + 1 + (0 : Nat) = p + i by omega] at this
  rw [← this]
  rcases Nat.mod_two_eq_zero_or_one (encRowAt x (S + n) (p + i - 1) (W + 1)) with e | e <;> simp [e]

/-- The index of a shared edge: its upper word `r` of `W` cells, and the first and last cells of the
lower word `s`. The rule fixes the rest of `s`. -/
def edgeIndex (W r s : Nat) : Nat := 4 * r + 2 * (s >>> (W - 1)) + s % 2

end Rule30BulkLowerDensity

namespace Rule30BulkLowerDensity
set_option autoImplicit false
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ evol_restart evol_shift_all)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_mul_right sumBelow_add_distrib sumBelow_const)
open Rule30ParametricStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)
open Rule30BulkStationaryDensity (score pooled)
open Rule30PaddedWords (encAt_unique)
open Rule30PairedColumnRuns (PerAll per_mod zero_run_le)

theorem paired_columns_no_white_run (x : Int → Bool) (P : Nat) (hP : 2 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (t : Nat) (i : Int) (hi : i + (2 * P - 1 : Int) ≤ c) :
    ∃ j : Nat, j < 2 * P - 1 ∧ evol x t (i + j) = true := by
  refine Classical.byContradiction fun no => ?_
  let y : Int → Bool := fun q => evol x t (q + c)
  have moved (s : Nat) (q : Int) : evol y s q = evol x (t + s) (q + c) :=
    (evol_shift_all (x := y) (d := c) (fun _ => rfl) s q).symm.trans (evol_restart x t s (q + c))
  have hy0 : PerAll y 0 P := fun s => by
    rw [moved, moved, Int.zero_add, ← Nat.add_assoc]; exact h0 (t + s)
  have hy1 : PerAll y 1 P := fun s => by
    rw [moved, moved, Int.add_comm 1 c, ← Nat.add_assoc]; exact h1 (t + s)
  obtain ⟨u, hu⟩ := hnz
  have late : t ≤ u + t * P := Nat.le_trans (Nat.le_mul_of_pos_right t (by omega)) (Nat.le_add_left _ _)
  have hle := zero_run_le y P hP hy0 hy1
    ⟨u + t * P - t, by
      rw [moved, Int.zero_add, show t + (u + t * P - t) = u + t * P by omega, per_mod x c P h0, hu]⟩
    (c - i - (2 * P - 2 : Nat)).toNat (2 * P - 1) (by omega) (fun k k1 k2 => by
      refine Bool.eq_false_iff.mpr fun black => no ⟨(-(k : Int) + c - i).toNat, by omega, ?_⟩
      rw [show i + ↑((-(k : Int) + c - i).toNat) = -(k : Int) + c by omega]; exact black)
  omega

end Rule30BulkLowerDensity

/-! ### Carried from the kit, newer than the verifier's commit: counting words in a rectangle (Gareth Herbert, Gemini, GPT, Claude), from Rule30BulkDensityPrices -/

namespace Rule30BulkDensityPrices
set_option autoImplicit false
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_mul_right sumBelow_add_distrib sumBelow_const sumBelow_le_sumBelow)
open Rule30ParametricStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)
open Rule30BulkStationaryDensity (score pooled)
open Rule30PaddedWords (encAt_unique)
open Rule30PairedColumnRuns (PerAll)
open Rule30BulkLowerDensity (NoWhiteRunOn patchSum patch_sum_bound patchSum_const patchSum_black patchSum_add patchSum_scale edgeIndex score_eq_sumBelow paired_columns_no_white_run)

/-- The number of places in the `K × N` rectangle at column `p` and tick `S` where the `W`-cell word
`pat` begins, reading east. Bit `k` of `pat` is cell `k` of the word. -/
def countWord (W pat : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Nat :=
  sumBelow (fun n => sumBelow (fun i =>
    if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) K) N

/-- The word `pat` begins nowhere in the rectangle. -/
def NoWordOn (W pat : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Prop :=
  ∀ n < N, ∀ i < K, encRowAt x (S + n) (p + i - 1) W ≠ pat

private theorem encRowAt_mod_eq (x : Int → Bool) (t : Nat) (j : Int) (W V : Nat) (hVW : V ≤ W) :
    encRowAt x t j W % 2 ^ V = encRowAt x t j V := by
  refine encAt_unique (x := x) (t := t) (j := j) (K := V)
    ⟨Nat.mod_lt _ (Nat.two_pow_pos V), fun k hk => ?_⟩ (encAt_encRowAt ..)
  rw [Nat.testBit_mod_two_pow, (encAt_encRowAt x W t j).2 k (by omega)]
  simp [hk]

/-- The count of a word as a total over patches of two rows, for use with `patch_sum_bound`. -/
theorem patchSum_word (W V pat c : Nat) (hVW : V ≤ W + 1)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => if r % 2 ^ V = pat then c else 0) x p S K N =
      c * countWord V pat x p S K N := by
  simp only [patchSum, countWord, Nat.mul_comm c, ← sumBelow_mul_right]
  refine sumBelow_congr _ fun n _ => sumBelow_congr _ fun i _ => ?_
  rw [encRowAt_mod_eq _ _ _ (W + 1) V hVW]
  split <;> simp

theorem countWord_eq_zero_of_noWordOn {W pat : Nat} {x : Int → Bool} {p : Int}
    {S K N : Nat} (h : NoWordOn W pat x p S K N) : countWord W pat x p S K N = 0 := by
  have (n : Nat) (hn : n < N) : sumBelow (fun i =>
      if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) K = 0 := by
    rw [sumBelow_congr K fun i hi => ite_eq_right (h n hn i hi), sumBelow_const, Nat.mul_zero]
  rw [countWord, sumBelow_congr N this, sumBelow_const, Nat.mul_zero]

/-- The number `encRowAt` of `W` cells is `pat` when the cells are the bits of `pat`. -/
theorem encRowAt_eq_iff {W pat : Nat} (hpat : pat < 2 ^ W) (x : Int → Bool) (t : Nat)
    (q : Int) : encRowAt x t (q - 1) W = pat ↔ ∀ k < W, evol x t (q + k) = pat.testBit k := by
  have cell (k : Nat) : q - 1 + 1 + (k : Int) = q + k := by omega
  exact ⟨fun h k hk => by rw [← h, (encAt_encRowAt x W t (q - 1)).2 k hk, cell],
    fun h => encAt_unique (encAt_encRowAt x W t (q - 1)) ⟨hpat, fun k hk => by rw [cell, h k hk]⟩⟩

end Rule30BulkDensityPrices

/-!
# What long white runs cost in the black density of Rule 30

As in `Rule30BulkDensityPrices`, `B = pooled x p S K N` counts the black cells of a `K × N` rectangle
and `Z(w) = countWord W w x p S K N` the places where the word `w` begins, for any initial row `x`.
Every bound is an explicit inequality for finite `K` and `N`.

* `white_run_law`: `2 Z(0^m) ≤ (n + 1) (Z(1^m) + Z(0^(m + 2 n)))` up to boundary terms, for all `m` and
  all `n ≥ 1`. The row before `0^m` has `0^(m + 2)`, or `1^m` with a black cell among the next two. The
  number of these black words is convex in `m`. No finite table is used.
* `five_white_price`: `K N ≤ 2 B + Z(0^5)`. Both coefficients are best possible, by `altZ`, which has no
  two adjacent white cells and density one half, and by the white row.
* `black_five_price` and `black_seven_price`: `5 Z(1^5) ≤ B` and `7 Z(1^7) ≤ B`.
* `white_run_price`: `14 K N ≤ (r + 29) B + 7 r Z(0^(2 r + 1))` for all `r ≥ 2`, from the four above. So
  without `2 r + 1` adjacent white cells the limiting density is at least `14 / (r + 29)`
  (`bulk_lower_no_long_white_run`). From `r = 3` on this is more than the `3 / (r + 4)` of
  `Rule30BulkLowerDensity.bulk_lower_no_white_run`.
* `paired_columns_floor`: west of two adjacent columns of a common period `P ≥ 3`, the left one black at
  least once, the limiting density is at least `14 / (P + 28)`. From `P = 4` on this is more than the
  `3 / (P + 3)` of `Rule30BulkLowerDensity.paired_columns_bulk_lower`.

For up to nine white cells `Rule30BulkDensityPrices.bulk_lower_no_nine_whites` has the better `13/28`.

The three bounds with tables use `Rule30BulkLowerDensity.patch_sum_bound`, on 256, 1024 and 2048 patches
of two rows. None of them bounds the density of a single column.
-/

namespace Rule30WhiteRunPrices

set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_add_distrib
  sumBelow_const sumBelow_le_sumBelow)
open Rule30BulkStationaryDensity (pooled)
open Rule30PairedColumnRuns (PerAll)
open Rule30BulkLowerDensity
  (NoWhiteRunOn patch_sum_bound patchSum_const patchSum_black patchSum_add patchSum_scale edgeIndex
   paired_columns_no_white_run)
open Rule30BulkDensityPrices
  (countWord NoWordOn patchSum_word countWord_eq_zero_of_noWordOn encRowAt_eq_iff)

/-! ### The row before a white run -/

/-- The cells `i, …, i + m - 1` are white. -/
private def white : Nat → (Int → Bool) → Int → Bool
  | 0, _, _ => true
  | m + 1, row, i => !row i && white m row (i + 1)

/-- The cells `i, …, i + m - 1` are black, and one of the next two is. -/
private def black : Nat → (Int → Bool) → Int → Bool
  | 0, row, i => row i || row (i + 1)
  | m + 1, row, i => row i && black m row (i + 1)

private theorem white_iff (m : Nat) (row : Int → Bool) (i : Int) :
    white m row i = true ↔ ∀ k < m, row (i + k) = false := by
  induction m generalizing i with
  | zero => simp [white]
  | succ m ih =>
    rw [white, Bool.and_eq_true, ih, Bool.not_eq_true']
    refine ⟨fun h k hk => ?_, fun h => ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩⟩
    · cases k with
      | zero => simpa using h.1
      | succ k => rw [← h.2 k (by omega)]; congr 1; omega
    · rw [← h (k + 1) (by omega)]; congr 1; omega

private theorem black_cells (m : Nat) (row : Int → Bool) (i : Int) (h : black m row i = true) :
    ∀ k < m, row (i + k) = true := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [black, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k => rw [← ih _ h.2 k (by omega)]; congr 1; omega

private theorem black_head (m : Nat) (row : Int → Bool) (i : Int) (h : black m row i = true) :
    (row i || row (i + 1)) = true := by
  cases m with
  | zero => exact h
  | succ m => rw [black, Bool.and_eq_true] at h; rw [h.1]; rfl

private theorem black_mono (m : Nat) (row : Int → Bool) (i : Int) (h : black (m + 1) row i = true) :
    black m row i = true := by
  induction m generalizing i with
  | zero => rw [black, Bool.and_eq_true] at h; rw [black, h.1]; rfl
  | succ m ih =>
    rw [black, Bool.and_eq_true] at h
    rw [black, h.1, ih _ h.2]; rfl

/-- The row before `m` white cells: `m + 2` white cells, or `black m`. -/
private theorem white_next (m : Nat) (x : Int → Bool) (t : Nat) (i : Int) :
    (white m (evol x (t + 1)) (i + 1)).toNat =
      (white (m + 2) (evol x t) i).toNat + (black m (evol x t) i).toNat := by
  induction m generalizing i with
  | zero => simp only [white, black]; cases evol x t i <;> cases evol x t (i + 1) <;> rfl
  | succ m ih =>
    have next := ih (i + 1)
    have head := black_head m (evol x t) (i + 1)
    have step := evol_succ x t (i + 1)
    rw [show i + 1 - 1 = i by omega] at step
    rw [show m + 1 + 2 = m + 2 + 1 by omega, white, white, black, step]
    simp only [white] at next ⊢
    revert next head
    cases evol x t i <;> cases evol x t (i + 1) <;> cases evol x t (i + 1 + 1) <;>
      cases white m (evol x (t + 1)) (i + 1 + 1) <;> cases black m (evol x t) (i + 1) <;>
      cases white m (evol x t) (i + 1 + 1 + 1) <;> decide

/-- `black m` is convex in `m`, up to a shift by two cells. -/
private theorem black_convex (m : Nat) (row : Int → Bool) (i : Int) :
    (black (m + 2) row i).toNat + (black (m + 2) row (i + 2)).toNat ≤
      (black m row (i + 2)).toNat + (black (m + 4) row i).toNat := by
  have mono := fun h => black_mono m row (i + 2) (black_mono (m + 1) row (i + 2) h)
  have two (k : Nat) : black (k + 2) row i = (row i && (row (i + 1) && black k row (i + 2))) := by
    rw [black, black, show i + 1 + 1 = i + 2 by omega]
  rw [two, show m + 4 = m + 2 + 2 by omega, two]
  revert mono
  cases row i <;> cases row (i + 1) <;> cases black m row (i + 2) <;>
    cases black (m + 2) row (i + 2) <;> decide

/-! ### Totals over a rectangle -/

private def total (f : Nat → Int → Bool) (p : Int) (S K N : Nat) : Nat :=
  sumBelow (fun n => sumBelow (fun i => (f (S + n) (p + i)).toNat) K) N

private theorem total_add_le {f f' g g' : Nat → Int → Bool}
    (h : ∀ t i, (f t i).toNat + (f' t i).toNat ≤ (g t i).toNat + (g' t i).toNat)
    (p : Int) (S K N : Nat) :
    total f p S K N + total f' p S K N ≤ total g p S K N + total g' p S K N := by
  simp only [total, ← sumBelow_add_distrib]
  exact sumBelow_le_sumBelow N fun n _ => sumBelow_le_sumBelow K fun i _ => h _ _

private theorem sum_le {g : Nat → Nat} {c : Nat} (hg : ∀ k, g k ≤ c) (n : Nat) :
    sumBelow g n ≤ n * c :=
  Nat.le_trans (sumBelow_le_sumBelow n fun k _ => hg k) (Nat.le_of_eq (sumBelow_const c n))

private theorem sum_shift {g : Nat → Nat} {c : Nat} (hg : ∀ k, g k ≤ c) (d n : Nat) :
    sumBelow (fun k => g (k + d)) n ≤ sumBelow g n + d * c ∧
      sumBelow g n ≤ sumBelow (fun k => g (k + d)) n + d * c := by
  have front := sumBelow_append g d n
  have back := sumBelow_append g n d
  have h1 := sum_le hg d
  have h2 := sum_le (g := fun k => g (n + k)) (fun k => hg _) d
  rw [Nat.add_comm d n] at front
  rw [sumBelow_congr n fun k _ => congrArg g (Nat.add_comm d k)] at front
  omega

private theorem total_shift (f : Nat → Int → Bool) (e d : Nat) (p : Int) (S K N : Nat) :
    total (fun t i => f (t + e) (i + d)) p S K N ≤ total f p S K N + e * K + d * N ∧
      total f p S K N ≤ total (fun t i => f (t + e) (i + d)) p S K N + e * K + d * N := by
  let row (t : Nat) := sumBelow (fun i => (f t (p + i)).toNat) K
  have cell (t : Nat) (i : Int) : (f t i).toNat ≤ 1 := Bool.toNat_le _
  have east (t : Nat) := sum_shift (g := fun i => (f t (p + i)).toNat) (fun i => cell t _) d K
  have rowLe (t : Nat) : row t ≤ K := by simpa using sum_le (fun i => cell t (p + i)) K
  have time : sumBelow (fun n => row (S + (n + e))) N ≤ sumBelow (fun n => row (S + n)) N + e * K ∧
      sumBelow (fun n => row (S + n)) N ≤ sumBelow (fun n => row (S + (n + e))) N + e * K :=
    sum_shift (g := fun n => row (S + n)) (fun n => rowLe _) e N
  have shape : total (fun t i => f (t + e) (i + d)) p S K N =
      sumBelow (fun n => sumBelow (fun i => (f (S + (n + e)) (p + ((i + d : Nat) : Int))).toNat) K) N :=
    sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => by
      rw [show S + (n + e) = S + n + e by omega, show p + ((i + d : Nat) : Int) = p + i + d by omega]
  have le1 := sumBelow_le_sumBelow N fun n _ => (east (S + (n + e))).1
  have le2 := sumBelow_le_sumBelow N fun n _ => (east (S + (n + e))).2
  rw [sumBelow_add_distrib, sumBelow_const, Nat.mul_one, Nat.mul_comm N d] at le1 le2
  rw [shape, show total f p S K N = sumBelow (fun n => row (S + n)) N from rfl]
  change _ ≤ sumBelow (fun n => row (S + (n + e))) N + _ at le1
  change sumBelow (fun n => row (S + (n + e))) N ≤ _ at le2
  omega

private theorem countWord_white (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    countWord m 0 x p S K N = total (fun t => white m (evol x t)) p S K N := by
  refine sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => ?_
  have h := encRowAt_eq_iff (Nat.two_pow_pos m) x (S + n) (p + i)
  simp only [Nat.zero_testBit, ← white_iff] at h
  change _ = (white m (evol x (S + n)) (p + i)).toNat
  cases hw : white m (evol x (S + n)) (p + i) with
  | false => exact ite_eq_right fun e => by rw [h.mp e] at hw; cases hw
  | true => exact ite_eq_left (h.mpr hw)

private theorem black_le_countWord (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    total (fun t => black m (evol x t)) p S K N ≤ countWord m (2 ^ m - 1) x p S K N := by
  refine sumBelow_le_sumBelow N fun n _ => sumBelow_le_sumBelow K fun i _ => ?_
  change (black m (evol x (S + n)) (p + i)).toNat ≤ _
  cases h : black m (evol x (S + n)) (p + i) with
  | false => exact Nat.zero_le _
  | true =>
    have pos := Nat.two_pow_pos m
    rw [ite_eq_left ((encRowAt_eq_iff (by omega) x (S + n) (p + i)).mpr fun k hk => ?_)]
    · exact Nat.le_refl 1
    · rw [black_cells m _ _ h k hk, Nat.testBit_two_pow_sub_one]; simp [hk]

/-! ### The law for white runs of every length -/

private theorem black_total_convex (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * total (fun t => black (m + 2) (evol x t)) p S K N ≤
      total (fun t => black m (evol x t)) p S K N +
        total (fun t => black (m + 4) (evol x t)) p S K N + 4 * N := by
  have h := total_add_le (fun t i => black_convex m (evol x t) i) p S K N
  have h1 := total_shift (fun t => black (m + 2) (evol x t)) 0 2 p S K N
  have h2 := total_shift (fun t => black m (evol x t)) 0 2 p S K N
  simp only [Nat.add_zero, show ((2 : Nat) : Int) = 2 from rfl] at h1 h2
  omega

private theorem white_total_step (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    countWord m 0 x p S K N ≤ countWord (m + 2) 0 x p S K N +
        total (fun t => black m (evol x t)) p S K N + (K + N) ∧
      total (fun t => black m (evol x t)) p S K N ≤ countWord m 0 x p S K N + (K + N) := by
  have h := total_shift (fun t => white m (evol x t)) 1 1 p S K N
  have e : total (fun t i => white m (evol x (t + 1)) (i + (1 : Nat))) p S K N =
      total (fun t => white (m + 2) (evol x t)) p S K N +
        total (fun t => black m (evol x t)) p S K N := by
    simp only [total, ← sumBelow_add_distrib]
    exact sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => white_next m x (S + n) (p + i)
  rw [countWord_white, countWord_white]
  omega

/-- A sequence `z` that drops by at most `f`, for a convex `f`: the sum of the drops is at most that
of the chord. -/
private theorem convex_chain (z f : Nat → Int) (A e : Int) (he : 0 ≤ e)
    (hz : ∀ i, z i ≤ z (i + 1) + f i + A)
    (hf : ∀ i, 2 * f (i + 1) ≤ f i + f (i + 2) + 4 * e) (n : Nat) :
    2 * z 0 ≤ 2 * z (n + 1) + ((n : Int) + 2) * f 0 + (n : Int) * f (n + 1) +
      2 * ((n : Int) + 1) * A + ((n : Int) + 1) ^ 3 * e := by
  have chord : ∀ n : Nat, ((n : Int) + 1) * f n ≤
      f 0 + (n : Int) * f (n + 1) + 2 * (n : Int) * ((n : Int) + 1) * e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Int.mul_le_mul_of_nonneg_left (hf n) (show (0 : Int) ≤ (n : Int) + 1 by omega)
      rw [Int.natCast_succ]
      grind
  induction n with
  | zero => have h := hz 0; simp only [Nat.zero_add] at h ⊢; grind
  | succ n ih =>
    have h1 := hz (n + 1)
    have h2 := chord (n + 1)
    have h3 : 0 ≤ (n : Int) * (n : Int) * e := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) he
    have h4 : 0 ≤ (n : Int) * e := Int.mul_nonneg (by omega) he
    rw [Int.natCast_succ] at h2 ⊢
    grind

/-- White runs of length `m` cost black runs of length `m`, or white runs that are longer by `2 n`. -/
theorem white_run_law (m n : Nat) (hn : 1 ≤ n) (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * countWord m 0 x p S K N ≤
      (n + 1) * (countWord m (2 ^ m - 1) x p S K N + countWord (m + 2 * n) 0 x p S K N) +
        3 * n * K + (n ^ 3 + 3 * n) * N := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let f (i : Nat) := total (fun t => black (m + 2 * i) (evol x t)) p S K N
  have h := convex_chain (fun i => (countWord (m + 2 * i) 0 x p S K N : Int)) (fun i => (f i : Int))
    ((K : Int) + N) N (by omega)
    (fun i => by
      have := (white_total_step (m + 2 * i) x p S K N).1
      simp only [f, show m + 2 * (i + 1) = m + 2 * i + 2 by omega]; omega)
    (fun i => by
      have := black_total_convex (m + 2 * i) x p S K N
      simp only [f, show m + 2 * (i + 1) = m + 2 * i + 2 by omega,
        show m + 2 * (i + 2) = m + 2 * i + 4 by omega]; omega) k
  have first : (f 0 : Int) ≤ (countWord m (2 ^ m - 1) x p S K N : Int) :=
    Int.ofNat_le.mpr (black_le_countWord m x p S K N)
  have last := (white_total_step (m + 2 * (k + 1)) x p S K N).2
  have last' : (f (k + 1) : Int) ≤ (countWord (m + 2 * (k + 1)) 0 x p S K N : Int) + (K + N) := by
    simp only [f]; omega
  have h1 := Int.mul_le_mul_of_nonneg_left first (show (0 : Int) ≤ (k : Int) + 2 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left last' (show (0 : Int) ≤ (k : Int) by omega)
  have hK : (0 : Int) ≤ K := by omega
  have hN : (0 : Int) ≤ N := by omega
  simp only [Nat.mul_zero, Nat.add_zero] at h
  apply Int.ofNat_le.mp
  push_cast at h ⊢
  grind

/-! ### Three small tables -/

/-- Entry `i` of a table whose entries are hexadecimal digits, 64 to a number. -/
private def digit (table : Nat → Nat) (i : Nat) : Nat := (table (i / 64) >>> (4 * (i % 64))) % 16

private def whiteRows : Nat → Nat := fun _ =>
  0x2222222222212200222222222222220022222222222122002222210022222200

private def whiteEdges : Nat → Nat
  | 0 => 0x6666444454662222666633334444000066664343444400006466222244440000
  | _ => 0x66004400660022006600330044000066004400540022006400220044000000

private theorem whiteTable : ∀ r : Fin (2 ^ (5 + 1)), true = true → ∀ a z : Bool, true = true →
    digit whiteRows (stripStep (5 + 1) a z r.val) ≤ 2 ∧
    digit whiteEdges (edgeIndex 5 (r.val / 2) (stripStep (5 + 1) a z r.val / 2)) ≤ 6 ∧
    2 + digit whiteRows r.val +
        digit whiteEdges (edgeIndex 5 (r.val % 2 ^ 5) (stripStep (5 + 1) a z r.val % 2 ^ 5)) ≤
      (2 * 2 * (r.val % 2) + (if r.val % 2 ^ 5 = 0 then 2 else 0)) +
        digit whiteRows (stripStep (5 + 1) a z r.val) +
        digit whiteEdges (edgeIndex 5 (r.val / 2) (stripStep (5 + 1) a z r.val / 2)) := by
  decide +kernel

/-- `K N ≤ 2 B + Z(0^5)` up to boundary terms. Both coefficients are best possible: `altZ` has
`B = K N / 2` and no two adjacent white cells, and the white row has `B = 0`. -/
theorem five_white_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    K * N ≤ 2 * pooled x p S K N + countWord 5 0 x p S K N + K + 3 * N := by
  have h := patch_sum_bound 5 2 6 (fun _ _ => 2)
    (fun r _ => 2 * 2 * (r % 2) + (if r % 2 ^ 5 = 0 then 2 else 0))
    (fun _ => true) (digit whiteRows) (fun r s => digit whiteEdges (edgeIndex 5 r s))
    whiteTable x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_const, patchSum_add, patchSum_scale, patchSum_black,
    patchSum_word 5 5 0 2 (by decide)] at h
  omega

private def blackRows5 : Nat → Nat
  | 0 => 0x223223221124434221321103220523312141110432130041125312152342234
  | 1 => 0x111000110023000021200001113210001200310111220111111101110022
  | 2 => 0x212624320226545322421106521525532522244531330234525525452332245
  | _ => 0x22242235002234210032311133113245353444431211232422221122111244

private def blackEdges5 : Nat → Nat
  | 0 => 0x204003010101021002110000201020311103130000302000023003001000001
  | 1 => 0x1022103000100021000010211043002410102030000100100012000204330021
  | 2 => 0x113001000100021000000000124002300210050010200020011102000120101
  | 3 => 0x1000000130040000100120023001410120030020230310041101011110011
  | 4 => 0x2500110000002400320000000000110042002100000011003400100000002100
  | 5 => 0x100022001200000000003400220000000000010020004300110023001100
  | 6 => 0x66006300310065002100100024002400530060001300020023002000330023
  | _ => 0x1002200440052005400010045002500240030001300420052003200110011

private theorem blackTable5 : ∀ r : Fin (2 ^ (7 + 1)), true = true → ∀ a z : Bool, true = true →
    digit blackRows5 (stripStep (7 + 1) a z r.val) ≤ 6 ∧
    digit blackEdges5 (edgeIndex 7 (r.val / 2) (stripStep (7 + 1) a z r.val / 2)) ≤ 6 ∧
    (if r.val % 2 ^ 5 = 31 then 5 else 0) + digit blackRows5 r.val +
        digit blackEdges5 (edgeIndex 7 (r.val % 2 ^ 7) (stripStep (7 + 1) a z r.val % 2 ^ 7)) ≤
      r.val % 2 + digit blackRows5 (stripStep (7 + 1) a z r.val) +
        digit blackEdges5 (edgeIndex 7 (r.val / 2) (stripStep (7 + 1) a z r.val / 2)) := by
  decide +kernel

/-- Black runs of five cells: `5 Z(1^5) ≤ B` up to boundary terms. -/
theorem black_five_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    5 * countWord 5 31 x p S K N ≤ pooled x p S K N + 6 * K + 6 * N := by
  have h := patch_sum_bound 7 6 6
    (fun r _ => if r % 2 ^ 5 = 31 then 5 else 0) (fun r _ => r % 2)
    (fun _ => true) (digit blackRows5) (fun r s => digit blackEdges5 (edgeIndex 7 r s))
    blackTable5 x p S K N (fun _ _ _ _ => rfl)
  rwa [patchSum_word 7 5 31 5 (by decide), patchSum_black] at h

private def blackRows7 : Nat → Nat
  | 0 => 0x2245221220001313314533222212314520353322110054114324645653223346
  | 1 => 0x2523722060304224002322128615502341075242310022132428210434283102
  | 2 => 0x3525660020220011013333236632100120004301002200300000220000125533
  | 3 => 0x11111034122211311333230011000012101252340113220014420022691115
  | 4 => 0x4436625350221327313433228521317274776437220095336534648653223368
  | 5 => 0x253262318a126524332333238137507852064245200022132428323466396316
  | 6 => 0x4565555650112111103333337635102243344444012303431111320033225544
  | _ => 0x44332175414412312433233222003110103235221113335311424466583237

private def blackEdges7 : Nat → Nat
  | 0 => 0x300033200000100000000000120010200122131021301430000002000000002
  | 1 => 0x34003102120000000000001120000310135002001100201001000004220323
  | 2 => 0x1032115000040431000100003111000100204150010200033030707100310102
  | 3 => 0x405104006060011121500100024000400021020000100101207203043420212
  | 4 => 0x3002101010102204000001114002100012000031120000004207011500012
  | 5 => 0x130604a4a0011000120210023030610110000000020101005000012410010
  | 6 => 0x3050103100105050222110001020110100200091050612110011649400020005
  | 7 => 0x2000000001131004200100054013410111140000001000143204132640004
  | 8 => 0x4400130012003400510000001300100055004000010053002500220000000400
  | 9 => 0x2000000003001200010000004200240021006000000010006600100011002100
  | 10 => 0x2300100010003300010000000100000000000000030013003300610022000000
  | 11 => 0x2200000001001100550000002200110030000000020000004400420043005600
  | 12 => 0x35006400110045005000100044003400120011001200000037007000500023
  | 13 => 0x2006400390067000400100035000600020000000000200006003000410031
  | 14 => 0x30003100120033000000000020001200550061000600550055008300140027
  | _ => 0x2003300220042005600030076003500110051000000000066005200640035

private theorem blackTable7 : ∀ r : Fin (2 ^ (8 + 1)), true = true → ∀ a z : Bool, true = true →
    digit blackRows7 (stripStep (8 + 1) a z r.val) ≤ 10 ∧
    digit blackEdges7 (edgeIndex 8 (r.val / 2) (stripStep (8 + 1) a z r.val / 2)) ≤ 10 ∧
    (if r.val % 2 ^ 7 = 127 then 7 else 0) + digit blackRows7 r.val +
        digit blackEdges7 (edgeIndex 8 (r.val % 2 ^ 8) (stripStep (8 + 1) a z r.val % 2 ^ 8)) ≤
      r.val % 2 + digit blackRows7 (stripStep (8 + 1) a z r.val) +
        digit blackEdges7 (edgeIndex 8 (r.val / 2) (stripStep (8 + 1) a z r.val / 2)) := by
  decide +kernel

/-- Black runs of seven cells: `7 Z(1^7) ≤ B` up to boundary terms. -/
theorem black_seven_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    7 * countWord 7 127 x p S K N ≤ pooled x p S K N + 10 * K + 10 * N := by
  have h := patch_sum_bound 8 10 10
    (fun r _ => if r % 2 ^ 7 = 127 then 7 else 0) (fun r _ => r % 2)
    (fun _ => true) (digit blackRows7) (fun r s => digit blackEdges7 (edgeIndex 8 r s))
    blackTable7 x p S K N (fun _ _ _ _ => rfl)
  rwa [patchSum_word 8 7 127 7 (by decide), patchSum_black] at h

/-! ### One price for every length -/

/-- White runs of `2 r + 1` cells, for every `r ≥ 2`: `14 K N ≤ (r + 29) B + 7 r Z(0^(2 r + 1))` up to
boundary terms. -/
theorem white_run_price (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat) :
    14 * (K * N) ≤ (r + 29) * pooled x p S K N + 7 * r * countWord (2 * r + 1) 0 x p S K N +
      31 * r * K + (7 * r ^ 3 + 31 * r) * N := by
  have base := five_white_price x p S K N
  have five := black_five_price x p S K N
  have seven := black_seven_price x p S K N
  have step := white_run_law 5 1 (Nat.le_refl 1) x p S K N
  simp only [show 2 ^ 5 - 1 = 31 from rfl, show 5 + 2 * 1 = 7 from rfl] at step
  have cases3 : r = 2 ∨ r = 3 ∨ ∃ n, r = n + 4 := by
    rcases Nat.lt_or_ge r 4 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨r - 4, by omega⟩)
  rcases cases3 with rfl | rfl | ⟨n, rfl⟩
  · simp only [show 2 * 2 + 1 = 5 from rfl]; omega
  · simp only [show 2 * 3 + 1 = 7 from rfl]; omega
  · have law := white_run_law 7 (n + 1) (by omega) x p S K N
    simp only [show 2 ^ 7 - 1 = 127 from rfl, show 7 + 2 * (n + 1) = 2 * (n + 4) + 1 by omega] at law
    have long := Nat.mul_le_mul_left (n + 2) seven
    generalize countWord (2 * (n + 4) + 1) 0 x p S K N = z at *
    generalize pooled x p S K N = b at *
    have h14 : 14 * (K * N) ≤ 31 * b + 14 * countWord 7 0 x p S K N + 53 * K + 88 * N := by omega
    grind

/-- Without `2 r + 1` adjacent white cells, for `r ≥ 2`, the limiting black density is at least
`14 / (r + 29)`. -/
theorem bulk_lower_no_long_white_run (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 2 * r) N (2 * r + 1)) :
    14 * (K * N) ≤ (r + 29) * pooled x p S K N + 31 * r * K + (7 * r ^ 3 + 31 * r) * N := by
  have none : NoWordOn (2 * r + 1) 0 x p S K N := by
    intro n hn i hi h0
    obtain ⟨j, hj, black⟩ := hno (S + n) (p + i) (by omega) (by omega) (by omega) (by omega)
    rw [(encRowAt_eq_iff (Nat.two_pow_pos _) x _ _).mp h0 j hj, Nat.zero_testBit] at black
    cases black
  have h := white_run_price r hr x p S K N
  rwa [countWord_eq_zero_of_noWordOn none, Nat.mul_zero, Nat.add_zero] at h

/-- West of two adjacent columns of a common period `P ≥ 3`, the left one black at least once, the
limiting black density is at least `14 / (P + 28)`. -/
theorem paired_columns_floor (x : Int → Bool) (P : Nat) (hP : 3 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 2 * P - 2 ≤ c) :
    14 * (K * N) ≤ (P + 28) * pooled x p S K N + 31 * (P - 1) * K +
      (7 * (P - 1) ^ 3 + 31 * (P - 1)) * N := by
  obtain ⟨r, rfl⟩ : ∃ r, P = r + 1 := ⟨P - 1, by omega⟩
  have h := bulk_lower_no_long_white_run r (by omega) x p S K N fun t i _ _ _ hi => by
    obtain ⟨j, hj, black⟩ :=
      paired_columns_no_white_run x (r + 1) (by omega) c h0 h1 hnz t i (by omega)
    exact ⟨j, by omega, black⟩
  rwa [Nat.add_sub_cancel, show r + 1 + 28 = r + 29 by omega]

end Rule30WhiteRunPrices

end Rule30Submission
