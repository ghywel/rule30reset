import DamagePyramid

/-!
# The size of signed damage over two successive rows

Read both rows in the same frame, moving its right edge one site east per tick.
If the leftmost mismatch has depth K, the signed difference can be very small
compared with 2^K. Its magnitude and the next magnitude cannot *both* be
at most 2^(K−1).

For K = j+1, split both readings just below j. The omitted tails each
contribute less than 2^j to their respective differences. The two remaining
digits now and four remaining digits after a tick are enough for the bound.
-/

namespace DamagePyramid
open Ruliology.CellularAutomata

private def pair (x y : Bool) : Int := bit x - 2 * bit y

/-- The child block starting at j. The six arguments read from east to west
at depths j−2 through j+3, padded with white beyond the right edge. -/
private def nextFour (p q r s c u : Bool) : Int :=
  pair (Rule30Jen.rule r q p) (Rule30Jen.rule s r q) +
    4 * pair (Rule30Jen.rule c s r) (Rule30Jen.rule u c s)

/-- The copies disagree at s and agree at c and u. Cancellation in the
two-digit block requires the same oriented mismatch at r. In that case
the four child digits cannot cancel to within a unit. -/
private theorem local_bound : ∀ p q r s P Q R S c u : Bool, s ≠ S →
    2 ≤ (pair R S - pair r s).natAbs ∨
    2 ≤ (nextFour P Q R S c u - nextFour p q r s c u).natAbs := by
  decide

private theorem read_two (a : Nat → Bool) (j : Nat) :
    read a (j + 2) = read a j + (-2)^j * pair (a j) (a (j + 1)) := by
  rw [read, read, Int.pow_succ, pair]
  grind

private theorem read_children (a : Nat → Bool) (j : Nat) :
    read (child a) (j + 4) = read (child a) j + (-2)^j *
      nextFour (prev (prev a) j) (prev a j) (a j) (a (j+1)) (a (j+2)) (a (j+3)) := by
  rw [show j + 4 = j + 2 + 2 from rfl, read_two, read_two, pow_two_more,
    child_one, child_two, child_two a (j+1), nextFour]
  unfold child
  grind

/-- A block of magnitude at least two dominates every possible tail. -/
private theorem dominates (a b : Nat → Bool) (n j : Nat) (x y : Int)
    (ha : read a n = read a j + (-2)^j * x)
    (hb : read b n = read b j + (-2)^j * y)
    (h : 2 ≤ (y - x).natAbs) :
    2^j < (read b n - read a n).natAbs := by
  have eq : read b n - read a n = read b j - read a j + (-2)^j * (y - x) := by
    rw [Int.mul_sub]
    omega
  rw [eq]
  have hd := diff_lt a b j
  have hp := two_pow_pos j
  have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
  have hmul : 2 * 2^j ≤ (2 : Int)^j * (y - x) ∨ (2 : Int)^j * (y - x) ≤ -(2 * 2^j) := by
    rcases show 2 ≤ y - x ∨ y - x ≤ -2 by omega with h₁ | h₁
    · have := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt hp)
      omega
    · have := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt hp)
      omega
  rcases neg_two_pow j with ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [hs]
    omega
  · rw [hs, Int.neg_mul]
    omega

/-- Cut both readings at a common depth above all disagreements. -/
private theorem cut {a b : Nat → Bool} {K n : Nat}
    (hK : K < n) (he : ∀ i, K < i → a i = b i) :
    read b n - read a n = read b (K+1) - read a (K+1) := by
  have h := read_agree_split a b K he (n - K - 1)
  rw [show K + 1 + (n - K - 1) = n by omega] at h
  exact h.trans (read_agree_split a b K he 0).symm

/-- The complementary upper bound needs only the current row. -/
theorem one_row_bound {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    (read b n - read a n).natAbs < 2^(K+1) := by
  rw [cut hK hf.1]
  have := diff_lt a b (K+1)
  have hc : ((2^(K+1) : Nat) : Int) = 2^(K+1) := Int.natCast_pow 2 (K+1)
  omega

/-- The depth scale of the current front is less than twice the larger
of this tick's and the next tick's absolute signed damage. -/
theorem two_row_bound {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    2^K < 2 * max (read b n - read a n).natAbs
      (read (child b) (n+2) - read (child a) (n+2)).natAbs := by
  cases K with
  | zero =>
    have := Int.natAbs_pos.mpr (sign_top hK hf).2
    rw [Nat.pow_zero]
    omega
  | succ j =>
    rw [cut hK hf.1, cut (n := n+2) (by omega) (child_agree hf.1), Nat.pow_succ]
    change 2^j * 2 < 2 * max (read b (j+2) - read a (j+2)).natAbs
      (read (child b) (j+4) - read (child a) (j+4)).natAbs
    have h := local_bound (prev (prev a) j) (prev a j) (a j) (a (j+1))
      (prev (prev b) j) (prev b j) (b j) (b (j+1)) (b (j+2)) (b (j+3)) hf.2
    rcases h with h | h
    · have := dominates a b (j+2) j _ _ (read_two a j) (read_two b j) h
      omega
    · rw [← hf.1 (j+2) (by omega), ← hf.1 (j+3) (by omega)] at h
      have hb := read_children b j
      rw [← hf.1 (j+2) (by omega), ← hf.1 (j+3) (by omega)] at hb
      have := dominates (child a) (child b) (j+4) j _ _ (read_children a j) hb h
      omega

end DamagePyramid
