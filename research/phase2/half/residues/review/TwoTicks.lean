module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
claudeM5, review of R490 to R503. How often must the true row be known?

A claimed step from the row `x` to the row `u` is `Legal` when every white cell of `x` is updated by
Rule 30 and no two adjacent black cells of `x` both stay black. Which black cells stay black is
otherwise free: in Rule 30 it is the western end of each run.

* Two ticks (gptM5's theorem, R497, in a quantitative form). `two_tick_pairing`: if `x`, `u` and
  the true row two ticks after `x` are joined by legal steps, every extra black cell is paid for by
  a missing one a slot further west. `two_tick_deficit`: so for every increasing weight the true
  middle row has the largest weighted sum, by at least the number of missing cells.
  `two_tick_certified`: equal sums force the true row.
* Three ticks (new). `three_tick_ambiguity`: for every finite list of weights of polynomial growth
  there is a finite row with a false legal history of three ticks that starts and ends right and
  has the right weighted sums at every tick.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30TwoTicks

open Rule30Jen Rule30Realization Rule30PeriodTwoLadder

/-- White cells are updated by Rule 30, and no two adjacent black cells both stay black. -/
def Legal (x u : Int → Bool) : Prop :=
  (∀ i, x i = false → u i = evol x 1 i) ∧
    ∀ i, ¬(x i = true ∧ x (i + 1) = true ∧ u i = true ∧ u (i + 1) = true)

/-- `1` when the claimed cell is black and the real one is white. -/
def extra (claim real : Bool) : Nat := (claim && !real).toNat

/-- Extra black cells of the claimed middle row `u` at `i` and of the last row at `i + 1`. -/
def extras (x u : Int → Bool) (i : Int) : Nat :=
  extra (u i) (evol x 1 i) + extra (evol x 2 (i + 1)) (evol u 1 (i + 1))

/-- Missing black cells of the claimed middle row `u` at `i` and of the last row at `i + 1`. -/
def missing (x u : Int → Bool) (i : Int) : Nat :=
  extra (evol x 1 i) (u i) + extra (evol u 1 (i + 1)) (evol x 2 (i + 1))

private def Apart (a b c d : Bool) : Prop := ¬(a = true ∧ b = true ∧ c = true ∧ d = true)

private instance (a b c d : Bool) : Decidable (Apart a b c d) := by unfold Apart; infer_instance

private theorem table : ∀ a b c d e f r s t u : Bool,
    let B := rule c b a
    let C := rule d c b
    let D := rule e d c
    let z := rule C B f
    let w := rule D C B
    (b = false → s = B) → (c = false → t = C) →
    Apart c b t s → Apart d c u t →
    (s = false → z = rule t s r) → Apart t s w z →
    extra t C + extra z (rule t s r) ≤ extra D u + extra (rule u t s) w := by
  decide +kernel

/-- Each extra black cell is paid for by a missing one, one slot further west. -/
theorem two_tick_pairing {x u : Int → Bool} (h : Legal x u) (k : Legal u (evol x 2)) (i : Int) :
    extras x u i ≤ missing x u (i - 1) := by
  have e1 : i - 1 + 1 = i := by omega
  have e2 : i + 1 - 1 = i := by omega
  have e3 : i + 1 + 1 = i + 2 := by omega
  have e4 : i - 1 - 1 = i - 2 := by omega
  have e5 : i + 2 - 1 = i + 1 := by omega
  have a1 := h.1 (i + 1)
  have a2 := h.1 i
  have a3 := h.2 i
  have a4 := h.2 (i - 1)
  have a5 := k.1 (i + 1)
  have a6 := k.2 i
  simp only [evol, e1, e2, e3, e4, e5] at a1 a2 a3 a4 a5 a6
  simp only [extras, missing, evol, e1, e2, e3, e4, e5]
  exact table (x (i + 2)) (x (i + 1)) (x i) (x (i - 1)) (x (i - 2))
    (rule (x (i + 1)) (x (i + 2)) (x (i + 2 + 1))) (u (i + 2)) (u (i + 1)) (u i) (u (i - 1))
    a1 a2 a3 a4 a5 a6

/-- The weighted sum of the row `y` over the `n` cells from `b` to the west, with weight `f j` at
the cell `b - j`. -/
def west (f : Nat → Nat) (n : Nat) (b : Int) (y : Int → Bool) : Nat :=
  sumBelow (fun j => f j * (y (b - j)).toNat) n

private theorem charge (f p q : Nat → Nat) (h0 : 1 ≤ f 0) (hf : ∀ j, f j < f (j + 1))
    (h : ∀ j, p j ≤ q (j + 1)) : ∀ n,
    sumBelow (fun j => f j * p j) n + sumBelow q (n + 1) ≤ sumBelow (fun j => f j * q j) (n + 1)
  | 0 => by simp only [sumBelow]; have := Nat.mul_le_mul_right (q 0) h0; omega
  | n + 1 => by
    have ih := charge f p q h0 hf h n
    have h1 := Nat.mul_le_mul_left (f n) (h n)
    have h2 := Nat.mul_le_mul_right (q (n + 1)) (hf n)
    rw [Nat.succ_mul] at h2
    simp only [sumBelow] at ih ⊢; omega

private theorem extra_split (a b : Bool) (c : Nat) :
    c * a.toNat + c * extra b a = c * b.toNat + c * extra a b := by
  cases a <;> cases b <;> simp [extra]

private theorem west_split (f : Nat → Nat) (b : Int) (y z : Int → Bool) (n : Nat) :
    west f n b y + sumBelow (fun j => f j * extra (z (b - j)) (y (b - j))) n =
      west f n b z + sumBelow (fun j => f j * extra (y (b - j)) (z (b - j))) n := by
  unfold west
  rw [← sumBelow_add_distrib, ← sumBelow_add_distrib]
  exact sumBelow_congr n fun j _ => extra_split _ _ _

/-- For every increasing weight, the true middle row has the largest weighted sum less the
weighted sum of its child, by at least the number of missing black cells. The claimed row must agree with the
true one at the western end of the window. -/
theorem two_tick_deficit {x u : Int → Bool} (h : Legal x u) (k : Legal u (evol x 2))
    (f : Nat → Nat) (h0 : 1 ≤ f 0) (hf : ∀ j, f j < f (j + 1)) (b : Int) (n : Nat)
    (hw : ∀ i, i ≤ b - n + 2 → u i = evol x 1 i) :
    west f n b u + west f n (b + 1) (evol x 2) + sumBelow (fun j => missing x u (b - j)) n ≤
      west f n b (evol x 1) + west f n (b + 1) (evol u 1) := by
  have key := charge f (fun j => extras x u (b - j)) (fun j => missing x u (b - j)) h0 hf
    (fun j => by
      have := two_tick_pairing h k (b - j)
      rwa [show b - (j : Int) - 1 = b - ((j + 1 : Nat) : Int) by omega] at this) n
  have hend : missing x u (b - n) = 0 := by
    have e1 := hw (b - n) (by omega)
    have e2 := hw (b - n + 1) (by omega)
    have e3 := hw (b - n + 1 + 1) (by omega)
    have e4 := hw (b - n + 1 - 1) (by omega)
    have : evol u 1 (b - n + 1) = evol x 2 (b - n + 1) := by
      show rule (u (b - n + 1 - 1)) (u (b - n + 1)) (u (b - n + 1 + 1)) = _
      rw [e4, e2, e3]; rfl
    unfold missing
    rw [e1, this]
    cases evol x 1 (b - n) <;> cases evol x 2 (b - n + 1) <;> rfl
  rw [sumBelow, sumBelow, hend] at key
  have s1 := west_split f b u (evol x 1) n
  have s2 := west_split f (b + 1) (evol x 2) (evol u 1) n
  have t1 : sumBelow (fun j => f j * extras x u (b - j)) n =
      sumBelow (fun j => f j * extra (u (b - j)) (evol x 1 (b - j))) n +
        sumBelow (fun j => f j * extra (evol x 2 (b + 1 - j)) (evol u 1 (b + 1 - j))) n := by
    rw [← sumBelow_add_distrib]
    refine sumBelow_congr n fun j _ => ?_
    rw [extras, Nat.mul_add, show b - (j : Int) + 1 = b + 1 - j by omega]
  have t2 : sumBelow (fun j => f j * missing x u (b - j)) n =
      sumBelow (fun j => f j * extra (evol x 1 (b - j)) (u (b - j))) n +
        sumBelow (fun j => f j * extra (evol u 1 (b + 1 - j)) (evol x 2 (b + 1 - j))) n := by
    rw [← sumBelow_add_distrib]
    refine sumBelow_congr n fun j _ => ?_
    rw [missing, Nat.mul_add, show b - (j : Int) + 1 = b + 1 - j by omega]
  omega

private theorem sum_zero (f : Nat → Nat) : ∀ n, sumBelow f n = 0 → ∀ j, j < n → f j = 0
  | 0, _, j, hj => by omega
  | n + 1, h, j, hj => by
    rw [sumBelow] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact sum_zero f n (by omega) j hj
    · omega

/-- Two true rows two ticks apart, legal steps between them, and one weighted sum over both steps
that agrees with Rule 30: the middle row is the true one. -/
theorem two_tick_certified {x u : Int → Bool} (h : Legal x u) (k : Legal u (evol x 2))
    (f : Nat → Nat) (h0 : 1 ≤ f 0) (hf : ∀ j, f j < f (j + 1)) (b : Int) (n : Nat)
    (hw : ∀ i, i ≤ b - n + 2 → u i = evol x 1 i)
    (hs : west f n b u + west f n (b + 1) (evol x 2) =
      west f n b (evol x 1) + west f n (b + 1) (evol u 1)) :
    ∀ i, i ≤ b → u i = evol x 1 i := by
  intro i hi
  by_cases hin : i ≤ b - n + 2
  · exact hw i hin
  have hz := sum_zero (fun j => missing x u (b - j)) n (by have := two_tick_deficit h k f h0 hf b n hw; omega)
  have m1 := hz (b - i).toNat (by omega)
  have m2 := hz (b - (i - 1)).toNat (by omega)
  simp only [show b - ((b - i).toNat : Int) = i by omega,
    show b - ((b - (i - 1)).toNat : Int) = i - 1 by omega] at m1 m2
  have hp := two_tick_pairing h k i
  unfold extras at hp
  unfold missing at m1
  have a1 : extra (evol x 1 i) (u i) = 0 := by omega
  have a2 : extra (u i) (evol x 1 i) = 0 := by omega
  revert a1 a2
  cases u i <;> cases evol x 1 i <;> simp [extra]

/-! ### Three ticks

Rows are written in blocks of 16 cells, each given by a 16-bit number whose bit `r` is the cell `r`
places east of the start of the block. -/

/-- The row whose cells `16 n + r` with `r < 16` are the bits of `M n`. -/
def row (M : Nat → Nat) (i : Int) : Bool :=
  decide (0 ≤ i) && (M (i.toNat / 16)).testBit (i.toNat % 16)

/-- One step of Rule 30 inside a block with white cells at both ends. -/
def nx (m : Nat) : Nat := (m <<< 1) ^^^ (m ||| m >>> 1)

private theorem row_at (M : Nat → Nat) (n r : Nat) (hr : r < 16) :
    row M (16 * n + r : Nat) = (M n).testBit r := by
  unfold row
  rw [Int.toNat_natCast, show (16 * n + r) / 16 = n by omega, show (16 * n + r) % 16 = r by omega,
    decide_eq_true (by omega), Bool.true_and]

private theorem row_neg (M : Nat → Nat) {i : Int} (h : i < 0) : row M i = false := by
  unfold row; rw [decide_eq_false (by omega)]; rfl

/-- White at both ends of a block. -/
def Inner (m : Nat) : Prop := m.testBit 0 = false ∧ m < 2 ^ 15

private instance (m : Nat) : Decidable (Inner m) := by unfold Inner; infer_instance

private theorem step_row (M : Nat → Nat) (hM : ∀ n, Inner (M n)) :
    evol (row M) 1 = row fun n => nx (M n) := by
  funext i
  show rule (row M (i - 1)) (row M i) (row M (i + 1)) = _
  by_cases hi : i < 0
  · rw [row_neg M (by omega : i - 1 < 0), row_neg M hi, row_neg _ hi]
    by_cases h1 : i + 1 < 0
    · rw [row_neg M h1]; rfl
    · rw [show i + 1 = ((16 * 0 + 0 : Nat) : Int) by omega, row_at M 0 0 (by omega), (hM 0).1]; rfl
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r : Nat, r < 16 ∧ i = ((16 * n + r : Nat) : Int) :=
    ⟨i.toNat / 16, i.toNat % 16, by omega, by omega⟩
  have hw : row M (((16 * n + r : Nat) : Int) - 1) = (M n <<< 1).testBit r := by
    rw [Nat.testBit_shiftLeft]
    by_cases h0 : r = 0
    · subst h0
      by_cases hn : n = 0
      · subst hn; rw [row_neg M (by omega)]; rfl
      · rw [show ((16 * n + 0 : Nat) : Int) - 1 = ((16 * (n - 1) + 15 : Nat) : Int) by omega,
          row_at M _ 15 (by omega), Nat.testBit_lt_two_pow (hM _).2]; rfl
    · rw [show ((16 * n + r : Nat) : Int) - 1 = ((16 * n + (r - 1) : Nat) : Int) by omega,
        row_at M _ _ (by omega), decide_eq_true (by omega : 1 ≤ r), Bool.true_and]
  have he : row M (((16 * n + r : Nat) : Int) + 1) = (M n >>> 1).testBit r := by
    rw [Nat.testBit_shiftRight]
    by_cases h15 : r = 15
    · subst h15
      rw [show ((16 * n + 15 : Nat) : Int) + 1 = ((16 * (n + 1) + 0 : Nat) : Int) by omega,
        row_at M _ 0 (by omega), (hM _).1, Nat.testBit_lt_two_pow]
      exact Nat.lt_of_lt_of_le (hM n).2 (by decide)
    · rw [show ((16 * n + r : Nat) : Int) + 1 = ((16 * n + (r + 1) : Nat) : Int) by omega,
        row_at M _ _ (by omega), Nat.add_comm]
  rw [hw, he, row_at M n r hr, row_at _ n r hr, nx, Nat.testBit_xor, Nat.testBit_or]
  rfl

/-- The three kinds of block: white, `11` then `0` then `1`, and `1111`. -/
def start : Nat → Nat
  | 1 => 0b101100000
  | 2 => 0b111100000
  | _ => 0

/-- The first claimed row: the easternmost black cell of each block, at `r = 8`, gets the wrong child. -/
def first (l : Nat) : Nat := nx (start l) ^^^ (if l = 1 ∨ l = 2 then 2 ^ 8 else 0)

private theorem masks : ∀ l < 3, Inner (start l) ∧ Inner (nx (start l)) ∧ Inner (nx (nx (start l))) ∧
    Inner (first l) ∧ Inner (nx (first l)) := by decide

/-- `Legal` for two rows written in blocks. -/
def LegalBlock (a b : Nat) : Prop :=
  (∀ r < 16, a.testBit r = false → b.testBit r = (nx a).testBit r) ∧
    ∀ r < 15, ¬(a.testBit r = true ∧ a.testBit (r + 1) = true ∧ b.testBit r = true ∧ b.testBit (r + 1) = true)

private instance (a b : Nat) : Decidable (LegalBlock a b) := by unfold LegalBlock; infer_instance

private theorem legal_row (A B : Nat → Nat) (hA : ∀ n, Inner (A n)) (h : ∀ n, LegalBlock (A n) (B n)) :
    Legal (row A) (row B) := by
  constructor
  · intro i hi
    rw [step_row A hA]
    by_cases h0 : i < 0
    · rw [row_neg B h0, row_neg _ h0]
    obtain ⟨n, r, hr, rfl⟩ : ∃ n r : Nat, r < 16 ∧ i = ((16 * n + r : Nat) : Int) :=
      ⟨i.toNat / 16, i.toNat % 16, by omega, by omega⟩
    rw [row_at _ n r hr] at hi ⊢
    rw [row_at _ n r hr]
    exact (h n).1 r hr hi
  · intro i hi
    by_cases h0 : i < 0
    · rw [row_neg A h0] at hi; exact absurd hi.1 (by decide)
    obtain ⟨n, r, hr, rfl⟩ : ∃ n r : Nat, r < 16 ∧ i = ((16 * n + r : Nat) : Int) :=
      ⟨i.toNat / 16, i.toNat % 16, by omega, by omega⟩
    by_cases h15 : r = 15
    · subst h15
      rw [row_at A n 15 hr, Nat.testBit_lt_two_pow (hA n).2] at hi
      exact absurd hi.1 (by decide)
    · rw [show ((16 * n + r : Nat) : Int) + 1 = ((16 * n + (r + 1) : Nat) : Int) by omega,
        row_at A n r hr, row_at B n r hr, row_at A n _ (by omega), row_at B n _ (by omega)] at hi
      exact (h n).2 r (by omega) hi

private theorem legal_blocks : ∀ l < 3, LegalBlock (start l) (first l) ∧
    LegalBlock (first l) (nx (first l)) ∧ LegalBlock (nx (first l)) (nx (nx (nx (start l)))) := by decide

/-- The weighted sum of a row over the cells `0, …, m - 1`. -/
def total (w : Nat → Nat) (m : Nat) (y : Int → Bool) : Nat :=
  sumBelow (fun j => w j * (y (j : Nat)).toNat) m

private theorem total_blocks (w : Nat → Nat) (M : Nat → Nat) : ∀ N, total w (16 * N) (row M) =
    sumBelow (fun n => sumBelow (fun r => w (16 * n + r) * ((M n).testBit r).toNat) 16) N
  | 0 => rfl
  | N + 1 => by
    have ih := total_blocks w M N
    unfold total at ih ⊢
    rw [show 16 * (N + 1) = 16 * N + 16 by omega, sumBelow_append, ih, sumBelow]
    congr 1
    exact sumBelow_congr 16 fun r hr => by rw [row_at M N r hr]

/-- Two rows whose blocks differ by one sign times `G` and the other sign times `H`. -/
private theorem total_eq (w G H : Nat → Nat) (N : Nat) (l : Nat → Nat) (hl : ∀ n, l n < 3) (A B : Nat → Nat)
    (hAB : ∀ n k, k < 3 → sumBelow (fun r => w (16 * n + r) * ((A k).testBit r).toNat) 16 +
        ((decide (k = 1)).toNat * G n + (decide (k = 2)).toNat * H n) =
      sumBelow (fun r => w (16 * n + r) * ((B k).testBit r).toNat) 16 +
        ((decide (k = 2)).toNat * G n + (decide (k = 1)).toNat * H n))
    (hG : sumBelow (fun n => (decide (l n = 1)).toNat * G n) N =
      sumBelow (fun n => (decide (l n = 2)).toNat * G n) N)
    (hH : sumBelow (fun n => (decide (l n = 1)).toNat * H n) N =
      sumBelow (fun n => (decide (l n = 2)).toNat * H n) N) :
    total w (16 * N) (row fun n => A (l n)) = total w (16 * N) (row fun n => B (l n)) := by
  rw [total_blocks, total_blocks]
  have h := sumBelow_congr N fun n _ => hAB n (l n) (hl n)
  rw [sumBelow_add_distrib, sumBelow_add_distrib, sumBelow_add_distrib, sumBelow_add_distrib] at h
  omega

/-! ### Choosing the blocks -/

private def pick (g : Nat → Nat) (N a : Nat) : Nat := sumBelow (fun n => (a.testBit n).toNat * g n) N

/-- All the sums in one number, in base `M`. -/
private def code (g : Nat → Nat → Nat) (N M a : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => code g N M a i * M + pick (g i) N a

private theorem sum_le (f : Nat → Nat) (B : Nat) : ∀ n, (∀ j, j < n → f j ≤ B) → sumBelow f n ≤ n * B
  | 0, _ => by simp [sumBelow]
  | n + 1, h => by
    have := sum_le f B n fun j hj => h j (by omega)
    have := h n (by omega)
    rw [sumBelow, Nat.succ_mul]; omega

private theorem code_lt (g : Nat → Nat → Nat) (N M a : Nat) : ∀ K, (∀ i < K, pick (g i) N a < M) →
    code g N M a K < M ^ K
  | 0, _ => by simp [code]
  | K + 1, h => by
    have h1 := code_lt g N M a K fun i hi => h i (by omega)
    have h2 := h K (by omega)
    have h3 := Nat.mul_le_mul_right M h1
    rw [code, Nat.pow_succ]
    rw [Nat.succ_mul] at h3; omega

private theorem code_eq (g : Nat → Nat → Nat) (N M a b : Nat) : ∀ K, (∀ i < K, pick (g i) N a < M) →
    (∀ i < K, pick (g i) N b < M) → code g N M a K = code g N M b K → ∀ i < K, pick (g i) N a = pick (g i) N b
  | 0, _, _, _, i, hi => by omega
  | K + 1, ha, hb, h, i, hi => by
    have h1 := ha K (by omega)
    have h2 := hb K (by omega)
    rw [code, code] at h
    have e1 : pick (g K) N a = pick (g K) N b := by
      have := congrArg (· % M) h
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · refine code_eq g N M a b K (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) ?_ i hi
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by omega)
    · exact e1

/-- Among `N` places, with fewer than `2 ^ N` possible lists of sums, two disjoint choices of places, not
both empty, have the same sums. -/
private theorem balanced (g : Nat → Nat → Nat) (K N B : Nat) (hg : ∀ i < K, ∀ n < N, g i n ≤ B)
    (h : (N * B + 1) ^ K < 2 ^ N) : ∃ l : Nat → Nat, (∀ n, l n < 3) ∧ (∃ n, l n ≠ 0) ∧
      (∀ n, N ≤ n → l n = 0) ∧ ∀ i < K, sumBelow (fun n => (decide (l n = 1)).toNat * g i n) N =
        sumBelow (fun n => (decide (l n = 2)).toNat * g i n) N := by
  have hp : ∀ a, ∀ i < K, pick (g i) N a < N * B + 1 := fun a i hi =>
    Nat.lt_succ_of_le (sum_le _ B N fun n hn =>
      Nat.le_trans (Nat.mul_le_mul_right _ (Bool.toNat_le _)) (by rw [Nat.one_mul]; exact hg i hi n hn))
  obtain ⟨a, b, ha, hb, hab, hc⟩ : ∃ a b, a < 2 ^ N ∧ b < 2 ^ N ∧ a ≠ b ∧
      code g N (N * B + 1) a K = code g N (N * B + 1) b K := by
    apply Classical.byContradiction
    intro hno
    have := Rule30LeftUnbounded.pigeonhole ((N * B + 1) ^ K) (2 ^ N) (fun a => code g N (N * B + 1) a K)
      (fun a _ => code_lt g N _ a K (hp a))
      (fun a b ha hb e => Classical.byContradiction fun ne => hno ⟨a, b, ha, hb, ne, e⟩)
    omega
  have hs := code_eq g N _ a b K (hp a) (hp b) hc
  refine ⟨fun n => if a.testBit n = b.testBit n then 0 else if a.testBit n then 1 else 2, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    by_cases e : a.testBit n = b.testBit n
    · rw [ite_eq_left e]; omega
    · rw [ite_eq_right e]; split <;> omega
  · apply Classical.byContradiction
    intro hno
    refine hab (Nat.eq_of_testBit_eq fun n => Classical.byContradiction fun ne => hno ⟨n, ?_⟩)
    dsimp only; rw [ite_eq_right ne]; split <;> omega
  · intro n hn
    have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    dsimp only
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha h2), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb h2)]
    rfl
  · intro i hi
    have e := hs i hi
    unfold pick at e
    have split : ∀ c d : Nat, sumBelow (fun n => (c.testBit n).toNat * g i n) N =
        sumBelow (fun n => (c.testBit n && d.testBit n).toNat * g i n) N +
          sumBelow (fun n => (c.testBit n && !d.testBit n).toNat * g i n) N := by
      intro c d
      rw [← sumBelow_add_distrib]
      refine sumBelow_congr N fun n _ => ?_
      cases c.testBit n <;> cases d.testBit n <;> simp
    rw [split a b, split b a] at e
    have e1 : sumBelow (fun n => (a.testBit n && b.testBit n).toNat * g i n) N =
        sumBelow (fun n => (b.testBit n && a.testBit n).toNat * g i n) N :=
      sumBelow_congr N fun n _ => by rw [Bool.and_comm]
    have e2 := sumBelow_congr N (f := fun n => (decide ((if a.testBit n = b.testBit n then 0 else
        if a.testBit n then 1 else 2) = 1)).toNat * g i n)
      (g := fun n => (a.testBit n && !b.testBit n).toNat * g i n) fun n _ => by
        cases a.testBit n <;> cases b.testBit n <;> simp
    have e3 := sumBelow_congr N (f := fun n => (decide ((if a.testBit n = b.testBit n then 0 else
        if a.testBit n then 1 else 2) = 2)).toNat * g i n)
      (g := fun n => (b.testBit n && !a.testBit n).toNat * g i n) fun n _ => by
        cases a.testBit n <;> cases b.testBit n <;> simp
    rw [e2, e3]; omega

/-! ### The false history -/

private theorem evol_succ (x : Int → Bool) (t : Nat) : evol x (t + 1) = evol (evol x t) 1 := rfl

/-- A true step is legal. -/
theorem legal_evol (x : Int → Bool) : Legal x (evol x 1) := by
  refine ⟨fun _ _ => rfl, fun i h => ?_⟩
  have h4 := h.2.2.2
  change rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) = true at h4
  rw [show i + 1 - 1 = i by omega, h.1, h.2.1] at h4
  exact absurd h4 (by cases x (i + 1 + 1) <;> decide)

/-- Any `k` weights bounded by `B` on `16 N` cells, with `(N B + 1) ^ (4 k) < 2 ^ N`, miss some false
history: `x`, `u`, `evol u 1`, `evol x 3` are joined by legal steps, the two rows between are wrong, and at every
tick the weighted sums are those of the true child of the row before, and those of the true history. -/
theorem three_tick_window (k N B : Nat) (w : Nat → Nat → Nat) (hw : ∀ i < k, ∀ j < 16 * N, w i j ≤ B)
    (h : (N * B + 1) ^ (4 * k) < 2 ^ N) : ∃ x u : Int → Bool,
    (∀ i : Int, i < 0 ∨ 16 * N ≤ i → x i = false ∧ u i = false) ∧
    Legal x u ∧ Legal u (evol u 1) ∧ Legal (evol u 1) (evol x 3) ∧ u ≠ evol x 1 ∧ evol u 1 ≠ evol x 2 ∧
    ∀ i < k, total (w i) (16 * N) u = total (w i) (16 * N) (evol x 1) ∧
      total (w i) (16 * N) (evol u 1) = total (w i) (16 * N) (evol x 2) ∧
      total (w i) (16 * N) (evol x 3) = total (w i) (16 * N) (evol u 2) := by
  obtain ⟨l, hl, ⟨n0, hn0⟩, hout, hsum⟩ := balanced (fun i n => w (i / 4) (16 * n + (7 + i % 4))) (4 * k) N B
    (fun i hi n hn => hw _ (by omega) _ (by omega)) h
  have m := fun n => masks (l n) (hl n)
  have lb := fun n => legal_blocks (l n) (hl n)
  have x1 : evol (row fun n => start (l n)) 1 = row fun n => nx (start (l n)) := step_row _ fun n => (m n).1
  have x2 : evol (row fun n => start (l n)) 2 = row fun n => nx (nx (start (l n))) := by
    rw [evol_succ, x1]; exact step_row _ fun n => (m n).2.1
  have x3 : evol (row fun n => start (l n)) 3 = row fun n => nx (nx (nx (start (l n)))) := by
    rw [evol_succ, x2]; exact step_row _ fun n => (m n).2.2.1
  have u1 : evol (row fun n => first (l n)) 1 = row fun n => nx (first (l n)) :=
    step_row _ fun n => (m n).2.2.2.1
  have u2 : evol (row fun n => first (l n)) 2 = row fun n => nx (nx (first (l n))) := by
    rw [evol_succ, u1]; exact step_row _ fun n => (m n).2.2.2.2
  refine ⟨row fun n => start (l n), row fun n => first (l n), ?_, ?_, legal_evol _, ?_, ?_, ?_, ?_⟩
  · rintro i (hi | hi)
    · exact ⟨row_neg _ hi, row_neg _ hi⟩
    · have e : l (i.toNat / 16) = 0 := hout _ (by omega)
      simp only [row, e]
      constructor <;> simp [start, first, nx]
  · exact legal_row _ _ (fun n => (m n).1) fun n => (lb n).1
  · rw [u1, x3]; exact legal_row _ _ (fun n => (m n).2.2.2.2) fun n => (lb n).2.2
  · rw [x1]; intro e
    have := congrFun e ((16 * n0 + 8 : Nat) : Int)
    rw [row_at _ n0 8 (by omega), row_at _ n0 8 (by omega)] at this
    have hd : ∀ j < 3, j ≠ 0 → (first j).testBit 8 ≠ (nx (start j)).testBit 8 := by decide
    exact hd _ (hl n0) hn0 this
  · rw [u1, x2]; intro e
    have := congrFun e ((16 * n0 + 7 : Nat) : Int)
    rw [row_at _ n0 7 (by omega), row_at _ n0 7 (by omega)] at this
    have hd : ∀ j < 3, j ≠ 0 → (nx (first j)).testBit 7 ≠ (nx (nx (start j))).testBit 7 := by decide
    exact hd _ (hl n0) hn0 this
  · intro i hi
    have s0 := hsum (4 * i) (by omega)
    have s1 := hsum (4 * i + 1) (by omega)
    have s2 := hsum (4 * i + 2) (by omega)
    have s3 := hsum (4 * i + 3) (by omega)
    simp only [show 4 * i / 4 = i by omega, show 4 * i % 4 = 0 by omega, show (4 * i + 1) / 4 = i by omega,
      show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 2) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega,
      show (4 * i + 3) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega] at s0 s1 s2 s3
    rw [x1, u1, x2, x3, u2]
    refine ⟨total_eq (w i) (fun n => w i (16 * n + 8)) (fun _ => 0) N l hl first (fun j => nx (start j)) ?_ s1 rfl,
      total_eq (w i) (fun n => w i (16 * n + 7)) (fun n => w i (16 * n + 9)) N l hl (fun j => nx (first j))
        (fun j => nx (nx (start j))) ?_ s0 s2,
      total_eq (w i) (fun n => w i (16 * n + 8)) (fun n => w i (16 * n + 10)) N l hl
        (fun j => nx (nx (nx (start j)))) (fun j => nx (nx (first j))) ?_ s1 s3⟩ <;>
    · intro n j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [sumBelow, start, first, nx, Nat.testBit] <;> omega

private theorem exp_bound (a b : Nat) : ∃ t, a * t + b < 2 ^ t := by
  refine ⟨3 * (a + b + 1), ?_⟩
  generalize hs : a + b + 1 = s
  have h1 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  have h2 : (s + 1) * ((s + 1) * (s + 1)) ≤ 2 ^ (3 * s) := by
    rw [show 3 * s = s + (s + s) by omega, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
  have h3 : a * (3 * s) + b ≤ 3 * (s * s) := by
    have e : (a + b) * (3 * s) = a * (3 * s) + b * (3 * s) := Nat.add_mul _ _ _
    have e1 : b * 1 ≤ b * (3 * s) := Nat.mul_le_mul_left b (by omega)
    have e2 : (a + b) * (3 * s) ≤ s * (3 * s) := Nat.mul_le_mul_right _ (by omega)
    have e3 : s * (3 * s) = 3 * (s * s) := Nat.mul_left_comm _ _ _
    omega
  have h4 : (s + 1) * ((s + 1) * (s + 1)) = s * (s * s) + 3 * (s * s) + 3 * s + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  omega

/-- No finite list of weights of polynomial growth can certify a history of three ticks: some finite row
has a false one, with true ends, legal steps, and the true weighted sums at every tick. -/
theorem three_tick_ambiguity (k C D : Nat) (w : Nat → Nat → Nat)
    (hw : ∀ i < k, ∀ j, w i j ≤ C * (j + 1) ^ D) : ∃ (m : Nat) (x u : Int → Bool),
    (∀ i : Int, i < 0 ∨ m ≤ i → x i = false ∧ u i = false) ∧
    Legal x u ∧ Legal u (evol u 1) ∧ Legal (evol u 1) (evol x 3) ∧ u ≠ evol x 1 ∧ evol u 1 ≠ evol x 2 ∧
    ∀ i < k, total (w i) m u = total (w i) m (evol x 1) ∧
      total (w i) m (evol u 1) = total (w i) m (evol x 2) ∧
      total (w i) m (evol x 3) = total (w i) m (evol u 2) := by
  obtain ⟨t, ht⟩ := exp_bound (4 * k * (1 + D)) (4 * k * (C + 4 * D + 1))
  have hN := three_tick_window k (2 ^ t) (C * (16 * 2 ^ t) ^ D) w (fun i hi j hj =>
    Nat.le_trans (hw i hi j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) ?_
  · obtain ⟨x, u, h⟩ := hN
    refine ⟨16 * 2 ^ t, x, u, fun i hi => h.1 i ?_, h.2⟩
    simpa using hi
  have h1 : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : (16 * 2 ^ t) ^ D = 2 ^ ((4 + t) * D) := by
    rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_add, ← Nat.pow_mul]
  have h3 : 2 ^ t * (C * (16 * 2 ^ t) ^ D) + 1 ≤ 2 ^ (t + (C + (4 + t) * D) + 1) := by
    have h4 : 2 ^ t * (C * (16 * 2 ^ t) ^ D) ≤ 2 ^ (t + (C + (4 + t) * D)) := by
      rw [h2, Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    have h5 := Nat.two_pow_pos (t + (C + (4 + t) * D))
    rw [Nat.pow_succ]; omega
  refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h3 (4 * k)) ?_
  rw [← Nat.pow_mul]
  refine Nat.pow_lt_pow_right (by omega) (Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) ht)
  have e1 : (4 + t) * D = 4 * D + t * D := Nat.add_mul _ _ _
  have e2 : 4 * k * (1 + D) * t = 4 * k * (t + t * D) := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_comm D t]
  rw [e1, e2, ← Nat.mul_add, Nat.mul_comm]
  congr 1; omega

end Rule30TwoTicks
end Ruliology.CellularAutomata
