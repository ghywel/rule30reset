import Ruliology.CellularAutomata.Rule30Jen

/-!
# One flipped bit of Rule 30 read in base −2

claudeM5 · 16 December 2026 · M283, answering the owner after R219

S45's frame: a row is `a : Nat → Bool`, bit `j` the cell at depth `j` from the right edge, and one
tick of Rule 30 is `child a j = rule (a j) (prev a j) (prev (prev a) j)`; the row integer is
`read a n = Σ_{j<n} (-2)^j * bit (a j)`. The definitions, `local_balance`, `partial_sum` and
`finite_tick` are S45's (`Rule30NegabinaryTripling.Signed`, kit pull request #680), copied so that
this file needs only `Rule30Jen`.

Compare two rows `a` (before) and `b` (after a flip). `Front a b K` says that they agree at every
depth above `K` and differ at `K`: `K` is the leftmost difference. The damage is
`read b n - read a n`, for any `n > K`.

* `damage_tick`: the damage obeys S45's law with the `101` marks replaced by their change,
  `D' = 3 * D - 2 * ΔB`.
* `sign_top`: the damage is never zero and has the sign of its deepest term
  `top a b K = (-2)^K * (bit (b K) - bit (a K))`.
* One tick moves the leftmost difference by one of four local cases. Write `c = a (K+1)` and
  `u = a (K+2)` for the common cells one and two sites west of it.
  - `advance`: `c` white. The front moves to `K + 2` and the new top is `4 * top` when `u` is
    white, `-4 * top` when `u` is black.
  - `hold`: `c` black and the copy that is white at `K` is white at `K - 1`. The front moves to
    `K + 1` and the new top is `2 * top`.
  - `retreat_one`: `c` black, the white copy black at `K - 1`, and the other copy black at `K - 1`
    or `K - 2`. The front stays at depth `K` (one site east) and the new top is `-top`.
  - `retreat_long`: otherwise. The copies agree at `K` and above.
* `sign_advance_white`, `sign_hold`: the damage keeps its sign. `sign_advance_black`,
  `sign_retreat_one`: it reverses. The two-state copy phase of the frontier note's programmed
  fronts is therefore the parity of the depth, and the damage has one sign throughout them.
-/

namespace DamagePyramid
open Ruliology.CellularAutomata

def bit (a : Bool) : Int := if a then 1 else 0
def hole (a b c : Bool) := a && !b && c
def flux (a b : Bool) := bit a - bit b + bit a * bit b

theorem local_balance (a b c : Bool) :
    bit (Rule30Jen.rule a b c) = 3 * bit a - 2 * bit (hole a b c)
      + (-2) * flux a b - flux b c := by
  cases a <;> cases b <;> cases c <;> decide

def prev (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => a j
def child (a : Nat → Bool) (j : Nat) := Rule30Jen.rule (a j) (prev a j) (prev (prev a) j)
def mark (a : Nat → Bool) (j : Nat) := hole (a j) (prev a j) (prev (prev a) j)
def read (a : Nat → Bool) : Nat → Int
  | 0 => 0
  | j+1 => read a j + (-2)^j * bit (a j)

theorem partial_sum (a : Nat → Bool) (n : Nat) :
    read (child a) n = 3 * read a n - 2 * read (mark a) n +
      (-2)^n * flux (prev a n) (prev (prev a) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read, read, read, ih, child, local_balance, mark, Int.pow_succ,
        prev, prev]
    grind

theorem finite_tick (a : Nat → Bool) (n : Nat) (h : a n = false) (g : a (n+1) = false) :
    read (child a) (n+2) = 3 * read a (n+2) - 2 * read (mark a) (n+2) := by
  rw [partial_sum]
  simp [prev, h, g, flux, bit]

/-- **The damage triples, corrected by the change in `101` marks.** -/
theorem damage_tick (a b : Nat → Bool) (n : Nat) (ha : a n = false) (ha' : a (n+1) = false)
    (hb : b n = false) (hb' : b (n+1) = false) :
    read (child b) (n+2) - read (child a) (n+2) =
      3 * (read b (n+2) - read a (n+2)) - 2 * (read (mark b) (n+2) - read (mark a) (n+2)) := by
  rw [finite_tick b n hb hb', finite_tick a n ha ha']
  omega

/-! ## The sign of the damage is the sign of its deepest term -/

theorem bit_cases (a : Bool) : (a = true ∧ bit a = 1) ∨ (a = false ∧ bit a = 0) := by
  cases a <;> simp [bit]

theorem two_pow_pos : ∀ n : Nat, 0 < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by rw [Int.pow_succ]; have := two_pow_pos n; omega

theorem neg_two_pow : ∀ n : Nat,
    ((-2 : Int) ^ n = 2 ^ n ∧ n % 2 = 0) ∨ ((-2 : Int) ^ n = -(2 ^ n) ∧ n % 2 = 1)
  | 0 => Or.inl ⟨by decide, rfl⟩
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ (2 : Int)]
    rcases neg_two_pow n with ⟨h, hn⟩ | ⟨h, hn⟩
    · exact Or.inr ⟨by rw [h]; omega, by omega⟩
    · exact Or.inl ⟨by rw [h]; omega, by omega⟩

/-- The sharp ranges of `n` base −2 digits, for any row. -/
theorem read_bounds (a : Nat → Bool) : ∀ n : Nat,
    (n % 2 = 0 → -(2 * 2 ^ n - 2) ≤ 3 * read a n ∧ 3 * read a n ≤ 2 ^ n - 1) ∧
    (n % 2 = 1 → -(2 ^ n - 2) ≤ 3 * read a n ∧ 3 * read a n ≤ 2 * 2 ^ n - 1)
  | 0 => by simp [read]
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := read_bounds a n
    have hp := two_pow_pos n
    have hs : (2 : Int) ^ (n + 1) = 2 ^ n * 2 := Int.pow_succ 2 n
    have hr : read a (n + 1) = read a n + (-2) ^ n * bit (a n) := rfl
    rw [hr]
    rcases neg_two_pow n with ⟨h, hn⟩ | ⟨h, hn⟩ <;> rw [h] <;>
      rcases bit_cases (a n) with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb]
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

/-- Two readings of `K` digits differ by less than `2^K`. -/
theorem diff_lt (a b : Nat → Bool) (K : Nat) :
    -(2 ^ K) < read b K - read a K ∧ read b K - read a K < 2 ^ K := by
  have hp := two_pow_pos K
  obtain ⟨a0, a1⟩ := read_bounds a K
  obtain ⟨b0, b1⟩ := read_bounds b K
  rcases Nat.mod_two_eq_zero_or_one K with hk | hk
  · have := a0 hk; have := b0 hk; constructor <;> omega
  · have := a1 hk; have := b1 hk; constructor <;> omega

/-- The leftmost difference of two rows is at depth `K`. -/
def Front (a b : Nat → Bool) (K : Nat) : Prop := (∀ i, K < i → a i = b i) ∧ a K ≠ b K

/-- The deepest term of the damage. -/
def top (a b : Nat → Bool) (K : Nat) : Int := (-2 : Int) ^ K * (bit (b K) - bit (a K))

theorem read_agree_split (a b : Nat → Bool) (K : Nat) (hag : ∀ i, K < i → a i = b i) :
    ∀ j : Nat, read b (K + 1 + j) - read a (K + 1 + j) = read b K - read a K + top a b K
  | 0 => by
    show (read b K + (-2) ^ K * bit (b K)) - (read a K + (-2) ^ K * bit (a K)) = _
    rw [top, Int.mul_sub]; omega
  | j + 1 => by
    show (read b (K + 1 + j) + (-2) ^ (K + 1 + j) * bit (b (K + 1 + j))) -
      (read a (K + 1 + j) + (-2) ^ (K + 1 + j) * bit (a (K + 1 + j))) = _
    rw [hag (K + 1 + j) (by omega)]
    have := read_agree_split a b K hag j
    omega

theorem top_cases (a b : Nat → Bool) (K : Nat) (hne : a K ≠ b K) :
    top a b K = 2 ^ K ∨ top a b K = -(2 ^ K) := by
  have he : bit (b K) - bit (a K) = 1 ∨ bit (b K) - bit (a K) = -1 := by
    rcases bit_cases (a K) with ⟨ha, hav⟩ | ⟨ha, hav⟩ <;>
      rcases bit_cases (b K) with ⟨hb, hbv⟩ | ⟨hb, hbv⟩ <;> rw [hav, hbv]
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
    · exact absurd (ha.trans hb.symm) hne
  unfold top
  rcases neg_two_pow K with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rcases he with he | he <;> rw [he] <;> omega

/-- **The damage is never zero and has the sign of its deepest term.** -/
theorem sign_top {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    (0 < read b n - read a n ↔ 0 < top a b K) ∧ read b n - read a n ≠ 0 := by
  have hs := read_agree_split a b K hf.1 (n - K - 1)
  rw [show K + 1 + (n - K - 1) = n by omega] at hs
  have hd := diff_lt a b K
  have hp := two_pow_pos K
  rcases top_cases a b K hf.2 with ht | ht <;> rw [ht] at hs ⊢ <;>
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, by omega⟩

/-! ## One tick at the leftmost difference -/

theorem child_two (x : Nat → Bool) (j : Nat) :
    child x (j + 2) = Rule30Jen.rule (x (j + 2)) (x (j + 1)) (x j) := rfl

theorem child_one (x : Nat → Bool) (j : Nat) :
    child x (j + 1) = Rule30Jen.rule (x (j + 1)) (x j) (prev x j) := rfl

/-- Above `K + 2` the children agree: every input is above `K`. -/
theorem child_agree {a b : Nat → Bool} {K : Nat} (hag : ∀ i, K < i → a i = b i) :
    ∀ i, K + 2 < i → child a i = child b i := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [child_two, child_two, hag (j + 2) (by omega), hag (j + 1) (by omega), hag j (by omega)]

theorem pow_two_more (K : Nat) : (-2 : Int) ^ (K + 2) = (-2) ^ K * (-2) * (-2) := by
  rw [show K + 2 = K + 1 + 1 from rfl, Int.pow_succ, Int.pow_succ]

theorem advance_core (P : Int) (u x y : Bool) (hne : x ≠ y) :
    Rule30Jen.rule u false x ≠ Rule30Jen.rule u false y ∧
      P * (-2) * (-2) * (bit (Rule30Jen.rule u false y) - bit (Rule30Jen.rule u false x)) =
        (if u then -4 else 4) * (P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> simp_all [Rule30Jen.rule, bit] <;> omega

/-- **Advance.** With the common cell one site west white, the front moves one site west. -/
theorem advance {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = false) :
    Front (child a) (child b) (K + 2) ∧
      top (child a) (child b) (K + 2) = (if a (K + 2) then -4 else 4) * top a b K := by
  have hcb : b (K + 1) = false := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := advance_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) hf.2
  refine ⟨⟨child_agree hf.1, ?_⟩, ?_⟩
  · rw [child_two, child_two, hc, hcb, hu]; exact core.1
  · unfold top
    rw [child_two, child_two, hc, hcb, hu, pow_two_more]
    exact core.2

theorem hold_core (P : Int) (u x y px py : Bool) (hne : x ≠ y)
    (hw : (x = false → px = false) ∧ (y = false → py = false)) :
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px ≠ Rule30Jen.rule true y py ∧
      P * (-2) * (bit (Rule30Jen.rule true y py) - bit (Rule30Jen.rule true x px)) =
        2 * (P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> cases px <;> cases py <;>
    simp_all [Rule30Jen.rule, bit] <;> omega

/-- **Hold.** With the common cell one site west black and the copy that is white at the front
white one site east, the front stays at its site (one depth deeper). -/
theorem hold {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = false) ∧ (b K = false → prev b K = false)) :
    Front (child a) (child b) (K + 1) ∧ top (child a) (child b) (K + 1) = 2 * top a b K := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := hold_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) (prev a K) (prev b K) hf.2 hw
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge (K + 2) i with h | h
    · exact child_agree hf.1 i h
    · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
  · rw [child_one, child_one, hc, hcb]; exact core.2.1
  · unfold top
    rw [child_one, child_one, hc, hcb, Int.pow_succ]
    exact core.2.2

theorem retreat_core (P : Int) (u x y px py qx qy : Bool) (hne : x ≠ y)
    (hw : (x = false → px = true ∧ (py || qy) = true) ∧
      (y = false → py = true ∧ (px || qx) = true)) :
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px = Rule30Jen.rule true y py ∧
      Rule30Jen.rule x px qx ≠ Rule30Jen.rule y py qy ∧
      P * (bit (Rule30Jen.rule y py qy) - bit (Rule30Jen.rule x px qx)) =
        -(P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> cases px <;> cases py <;> cases qx <;> cases qy <;>
    simp_all [Rule30Jen.rule, bit] <;> omega

/-- **One-site retreat.** The front cell heals and the cell one site east carries the
difference, now with the copies' colours exchanged. -/
theorem retreat_one {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ (prev b K || prev (prev b) K) = true) ∧
      (b K = false → prev b K = true ∧ (prev a K || prev (prev a) K) = true)) :
    Front (child a) (child b) K ∧ top (child a) (child b) K = -top a b K := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := retreat_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) (prev a K) (prev b K)
    (prev (prev a) K) (prev (prev b) K) hf.2 hw
  refine ⟨⟨fun i hi => ?_, core.2.2.1⟩, ?_⟩
  · rcases Nat.lt_or_ge (K + 2) i with h | h
    · exact child_agree hf.1 i h
    · rcases Nat.lt_or_ge (K + 1) i with h' | h'
      · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
      · rw [show i = K + 1 by omega, child_one, child_one, hc, hcb]; exact core.2.1
  · unfold top
    exact core.2.2.2

theorem long_core : ∀ u x y px py qx qy : Bool, x ≠ y →
    ((x = false → px = true ∧ py = false ∧ qy = false) ∧
      (y = false → py = true ∧ px = false ∧ qx = false)) →
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px = Rule30Jen.rule true y py ∧
      Rule30Jen.rule x px qx = Rule30Jen.rule y py qy := by
  decide

/-- **Longer retreat.** Otherwise the copies agree at the old front and everywhere west of it. -/
theorem retreat_long {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ prev b K = false ∧ prev (prev b) K = false) ∧
      (b K = false → prev b K = true ∧ prev a K = false ∧ prev (prev a) K = false)) :
    ∀ i, K ≤ i → child a i = child b i := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := long_core (a (K + 2)) (a K) (b K) (prev a K) (prev b K)
    (prev (prev a) K) (prev (prev b) K) hf.2 hw
  intro i hi
  rcases Nat.lt_or_ge (K + 2) i with h | h
  · exact child_agree hf.1 i h
  · rcases Nat.lt_or_ge (K + 1) i with h' | h'
    · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
    · rcases Nat.lt_or_ge K i with h'' | h''
      · rw [show i = K + 1 by omega, child_one, child_one, hc, hcb]; exact core.2.1
      · rw [show i = K by omega]; exact core.2.2

/-! ## The sign of the damage under each case

The damage is `read b n - read a n` before the tick and `read (child b) (n + 2) -
read (child a) (n + 2)` after it, for any `n` above the front (for finite rows, any `n` past both
supports gives the whole row integers). -/

theorem sign_advance_white {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = false) (hu : a (K + 2) = false) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ 0 < read b n - read a n := by
  obtain ⟨hf', ht⟩ := advance hf hc
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, hu, (sign_top hK hf).1]
  exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩

theorem sign_advance_black {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = false) (hu : a (K + 2) = true) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ read b n - read a n < 0 := by
  obtain ⟨hf', ht⟩ := advance hf hc
  have h0 := sign_top hK hf
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, hu]
  have := top_cases a b K hf.2
  constructor
  · intro h; simp at h
    rcases Int.lt_or_gt_of_ne h0.2 with h1 | h1
    · exact h1
    · have := h0.1.mp h1; omega
  · intro h; simp
    rcases this with h2 | h2
    · have := h0.1.mpr (by rw [h2]; exact two_pow_pos K); omega
    · rw [h2]; have := two_pow_pos K; omega

theorem sign_hold {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = false) ∧ (b K = false → prev b K = false)) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ 0 < read b n - read a n := by
  obtain ⟨hf', ht⟩ := hold hf hc hw
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, (sign_top hK hf).1]
  constructor <;> intro h <;> omega

theorem sign_retreat_one {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ (prev b K || prev (prev b) K) = true) ∧
      (b K = false → prev b K = true ∧ (prev a K || prev (prev a) K) = true)) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ read b n - read a n < 0 := by
  obtain ⟨hf', ht⟩ := retreat_one hf hc hw
  have h0 := sign_top hK hf
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht]
  have := top_cases a b K hf.2
  constructor
  · intro h
    rcases Int.lt_or_gt_of_ne h0.2 with h1 | h1
    · exact h1
    · have := h0.1.mp h1; omega
  · intro h
    rcases this with h2 | h2
    · have := h0.1.mpr (by rw [h2]; exact two_pow_pos K); omega
    · rw [h2]; have := two_pow_pos K; omega

end DamagePyramid
