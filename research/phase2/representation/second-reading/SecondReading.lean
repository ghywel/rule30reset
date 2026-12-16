import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# A second reading of every column: the white run to its east

claudeM5 · 16 December 2026 · M281, in reply to R217

S45 reads row `t` of single-seed Rule 30 from its right edge as the integer
`X t = Σ cell t (t - k) * (-2)^k`. The cell at site `i` is the base −2 digit of `X t` at depth
`t - i`. The ordinary binary digit of the same integer at the same depth differs from the cell
exactly when the first black cell east of `i` lies at odd depth, since a negative lower remainder
costs one in the floor (`binaryDigit_eq`). That depth is `t - i - 1 - runLen t i`, where
`runLen t i` is the length of the white run that starts just east of `i`. So the binary reading is
`cell t i` corrected by the run parity and the clock `t - i - 1`.

This file proves, for every column `i` of the single seed:

* `runLen_step_white_black`, `runLen_step_white_white`, `step_black_black`, `step_black_white`:
  the white run east of `i` shrinks by one when `cell t i` is white, and the cell just east of `i`
  turns as Rule 30 dictates when `cell t i` is black.
* `decode_white`, `decode_black_odd`, `decode_black_even`: the cell just east of `i` is recovered
  from column `i` and the run parity, reading forward to the next white tick of column `i`.
* `not_both_periodic`: column `i` and the parity of the white run east of it are never both
  eventually periodic. The proof decodes column `i + 1` and applies Jen's theorem
  (`Rule30Jen.not_adjacent`). Column `i` cannot stay black for ever
  (`Rule30Prize.no_column_eventually_constant`), so each decoding finishes.
* `not_both_periodic'`: the same from the white ticks alone, by the kit's masked Jen theorem
  (`Rule30MaskedJen.masked_jen`).
* `not_both_periodic_binary`: the same for column `i` and its binary reading
  `binaryReading t i = cell t i xor [the first black east of i is at odd depth]`.
* `binaryDigit_eq`: for `-t ≤ i < t` that reading is the ordinary binary digit of the row integer
  `X t = Σ cell t (t - k) * (-2)^k` (S45's `X t`) at depth `t - i`.
* `not_both_periodic_digit`, `centre_not_both`: so at every site the base −2 digit and the binary
  digit of `X t` are never both eventually periodic, and at the centre
  `forcing_iff_problem1`: "a periodic centre makes `⌊X t / 2^t⌋ mod 2` periodic" is Problem 1.
* `decode_white_binary`, `masked_obstruction`, `window_periodic`, `not_both_periodic_digit'`: the
  general form. On a white tick of column `i`, `cell t (i + 1)` is the XOR of two consecutive binary
  digits and `cell (t + 1) i`. Any reading that bounds column `i + 1` on those ticks in this way can
  never be forced periodic by column `i`. A reading of column `i` alone always is.

Only the kit's `Rule30Jen`, `Rule30Prize` and `Rule30MaskedJen` are used, all core Lean.
-/

namespace SecondReading

open Ruliology.CellularAutomata Rule30Jen

/-! ### The right edge -/

theorem cell_eq_false_of_gt : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t + 1, p, h => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_eq_false_of_gt t (p - 1) (by omega), cell_eq_false_of_gt t p (by omega),
      cell_eq_false_of_gt t (p + 1) (by omega)]
    rfl

/-- The rightmost black cell is at `t`. -/
theorem cell_right_edge : ∀ t : Nat, cell t (t : Int) = true
  | 0 => rfl
  | t + 1 => by
    show rule (cell t (((t + 1 : Nat) : Int) - 1)) (cell t ((t + 1 : Nat) : Int))
      (cell t (((t + 1 : Nat) : Int) + 1)) = true
    rw [show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, cell_right_edge t,
      cell_eq_false_of_gt t ((t + 1 : Nat) : Int) (by omega),
      cell_eq_false_of_gt t (((t + 1 : Nat) : Int) + 1) (by omega)]
    rfl

/-! ### The white run east of a site -/

/-- Search east of `i` for the first black cell, starting `L + 1` sites east, for at most `n`
sites. -/
def search (t : Nat) (i : Int) : Nat → Nat → Nat
  | L, 0 => L
  | L, n + 1 => match cell t (i + L + 1) with
    | true => L
    | false => search t i (L + 1) n

theorem search_black (t : Nat) (i : Int) : ∀ (n L K : Nat), L ≤ K → K < L + n →
    cell t (i + K + 1) = true → search t i L n ≤ K ∧ cell t (i + search t i L n + 1) = true
  | 0, L, K, hL, hK, _ => absurd hK (by omega)
  | n + 1, L, K, hL, hK, hb => by
    cases hc : cell t (i + L + 1)
    · have hne : K ≠ L := fun h => by rw [h, hc] at hb; exact absurd hb (by decide)
      have := search_black t i n (L + 1) K (by omega) (by omega) hb
      simpa [search, hc] using this
    · simpa [search, hc] using hL

theorem search_white (t : Nat) (i : Int) : ∀ (n L k : Nat), L ≤ k → k < search t i L n →
    cell t (i + k + 1) = false
  | 0, L, k, hL, hk => absurd hk (by simp [search]; omega)
  | n + 1, L, k, hL, hk => by
    cases hc : cell t (i + L + 1)
    · simp only [search, hc] at hk
      by_cases hkL : k = L
      · rw [hkL]; exact hc
      · exact search_white t i n (L + 1) k (by omega) hk
    · simp only [search, hc] at hk
      omega

/-- The length of the white run starting just east of `i` at tick `t`. For `i < t` the run ends
at a black cell, at the latest the right edge. -/
def runLen (t : Nat) (i : Int) : Nat := search t i 0 ((t : Int) - i).toNat

/-- The run ends at a black cell. -/
theorem runLen_black {t : Nat} {i : Int} (h : i < t) : cell t (i + runLen t i + 1) = true :=
  (search_black t i _ 0 ((t : Int) - i - 1).toNat (Nat.zero_le _) (by omega) (by
    rw [show i + ((((t : Int) - i - 1).toNat : Nat) : Int) + 1 = (t : Int) by omega]
    exact cell_right_edge t)).2

/-- Every cell of the run is white. -/
theorem runLen_white {t : Nat} {i : Int} {k : Nat} (hk : k < runLen t i) :
    cell t (i + k + 1) = false :=
  search_white t i _ 0 k (Nat.zero_le k) hk

/-- A white run of length `L` closed by a black cell is the run. -/
theorem runLen_eq {t : Nat} {i : Int} {L : Nat} (hw : ∀ k < L, cell t (i + k + 1) = false)
    (hb : cell t (i + L + 1) = true) : runLen t i = L := by
  have hin : i + L + 1 ≤ (t : Int) := by
    refine Int.not_lt.mp fun hlt => ?_
    rw [cell_eq_false_of_gt t _ hlt] at hb
    exact absurd hb (by decide)
  have hs : runLen t i ≤ L ∧ cell t (i + runLen t i + 1) = true :=
    search_black t i ((t : Int) - i).toNat 0 L (Nat.zero_le L) (by omega) hb
  refine Nat.le_antisymm hs.1 (Nat.le_of_not_lt fun hlt => ?_)
  have := hs.2
  rw [hw _ hlt] at this
  exact absurd this (by decide)

/-! ### One step -/

theorem rule_cell (t : Nat) (p : Int) :
    cell (t + 1) p = rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) := rfl

/-- White at `i`, black just east: the next run is empty. -/
theorem runLen_step_white_black {t : Nat} {i : Int} (h0 : cell t i = false)
    (h1 : cell t (i + 1) = true) : runLen (t + 1) i = 0 := by
  refine runLen_eq (fun k hk => absurd hk (Nat.not_lt_zero k)) ?_
  rw [show i + ((0 : Nat) : Int) + 1 = i + 1 by omega, rule_cell,
    show i + 1 - 1 = i by omega, h0, h1]
  rfl

/-- White at `i`, white just east: the run shrinks by one. -/
theorem runLen_step_white_white {t : Nat} {i : Int} (hi : i < t) (h0 : cell t i = false)
    (h1 : cell t (i + 1) = false) : runLen (t + 1) i + 1 = runLen t i := by
  have hpos : 0 < runLen t i := by
    refine Nat.pos_of_ne_zero fun hz => ?_
    have := runLen_black hi
    rw [hz, show i + ((0 : Nat) : Int) + 1 = i + 1 by omega, h1] at this
    exact absurd this (by decide)
  obtain ⟨M, hM⟩ : ∃ M, runLen t i = M + 1 := ⟨runLen t i - 1, by omega⟩
  -- the cells just before and inside the run are white
  have hwh : ∀ k : Nat, k ≤ M → cell t (i + k) = false := by
    intro k hk
    cases k with
    | zero => simpa using h0
    | succ j =>
      have := runLen_white (t := t) (i := i) (k := j) (by omega)
      rwa [show i + (j : Int) + 1 = i + ((j + 1 : Nat) : Int) by omega] at this
  have hrun : ∀ k : Nat, k ≤ M → cell t (i + k + 1) = false := fun k hk =>
    runLen_white (by omega)
  have hend : cell t (i + (M : Int) + 2) = true := by
    have := runLen_black hi
    rwa [hM, show i + ((M + 1 : Nat) : Int) + 1 = i + (M : Int) + 2 by omega] at this
  have : runLen (t + 1) i = M := by
    refine runLen_eq (fun k hk => ?_) ?_
    · rw [rule_cell, show i + (k : Int) + 1 - 1 = i + k by omega, hwh k (by omega),
        hrun k (by omega), show i + (k : Int) + 1 + 1 = i + ((k + 1 : Nat) : Int) + 1 by omega,
        hrun (k + 1) (by omega)]
      rfl
    · rw [rule_cell, show i + (M : Int) + 1 - 1 = i + M by omega, hwh M (Nat.le_refl M),
        hrun M (Nat.le_refl M), show i + (M : Int) + 1 + 1 = i + (M : Int) + 2 by omega, hend]
      rfl
  omega

/-- Black at `i`, black just east: the cell just east turns white. -/
theorem step_black_black {t : Nat} {i : Int} (h0 : cell t i = true) (h1 : cell t (i + 1) = true) :
    cell (t + 1) (i + 1) = false := by
  rw [rule_cell, show i + 1 - 1 = i by omega, h0, h1]
  rfl

/-- Black at `i` before two whites: the cell just east turns black. -/
theorem step_black_white {t : Nat} {i : Int} (h0 : cell t i = true) (h1 : cell t (i + 1) = false)
    (h2 : cell t (i + 1 + 1) = false) : cell (t + 1) (i + 1) = true := by
  rw [rule_cell, show i + 1 - 1 = i by omega, h0, h1, h2]
  rfl

/-! ### Decoding the eastern neighbour -/

/-- On a white tick of column `i`, the cell just east is black iff the run parity does not move. -/
theorem decode_white {t : Nat} {i : Int} (hi : i < t) (h0 : cell t i = false) :
    cell t (i + 1) = decide (runLen t i % 2 = runLen (t + 1) i % 2) := by
  cases h1 : cell t (i + 1)
  · have := runLen_step_white_white hi h0 h1
    symm
    exact decide_eq_false (by omega)
  · have hz : runLen t i = 0 :=
      runLen_eq (fun k hk => absurd hk (Nat.not_lt_zero k))
        (by rw [show i + ((0 : Nat) : Int) + 1 = i + 1 by omega]; exact h1)
    have hz' := runLen_step_white_black h0 h1
    rw [hz, hz']
    rfl

/-- On a black tick with an odd run, the cell just east is white. -/
theorem decode_black_odd {t : Nat} {i : Int} (hodd : runLen t i % 2 = 1) :
    cell t (i + 1) = false := by
  have := runLen_white (t := t) (i := i) (k := 0) (by omega)
  rwa [show i + ((0 : Nat) : Int) + 1 = i + 1 by omega] at this

/-- On a black tick with an even run, the cell just east is the opposite of its successor. -/
theorem decode_black_even {t : Nat} {i : Int} (hi : i < t) (h0 : cell t i = true)
    (heven : runLen t i % 2 = 0) : cell t (i + 1) = !cell (t + 1) (i + 1) := by
  by_cases hz : runLen t i = 0
  · have h1 : cell t (i + 1) = true := by
      have := runLen_black hi
      rwa [hz, show i + ((0 : Nat) : Int) + 1 = i + 1 by omega] at this
    rw [h1, step_black_black h0 h1]
    rfl
  · have h1 : cell t (i + 1) = false := by
      have := runLen_white (t := t) (i := i) (k := 0) (by omega)
      rwa [show i + ((0 : Nat) : Int) + 1 = i + 1 by omega] at this
    have h2 : cell t (i + 1 + 1) = false := by
      have := runLen_white (t := t) (i := i) (k := 1) (by omega)
      rwa [show i + ((1 : Nat) : Int) + 1 = i + 1 + 1 by omega] at this
    rw [h1, step_black_white h0 h1 h2]
    rfl

/-! ### The main result -/

/-- The parity of the white run east of `i`, as a colour sequence. -/
def runParity (i : Int) (t : Nat) : Bool := decide (runLen t i % 2 = 1)

/-- **Column `i` and the parity of the white run east of it are never both eventually
periodic.** -/
theorem not_both_periodic (i : Int) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic (runParity i)) := by
  rintro ⟨hc, hp⟩
  obtain ⟨T, P, hP, hcT, hpT⟩ := common_period hc hp
  have hpar : ∀ t, T ≤ t → runLen (t + P) i % 2 = runLen t i % 2 := by
    intro t ht
    have h := hpT t ht
    unfold runParity at h
    by_cases ha : runLen (t + P) i % 2 = 1 <;> by_cases hb : runLen t i % 2 = 1 <;>
      simp [ha, hb] at h <;> omega
  -- column `i` is white again after every tick
  have hw : ∀ t, ∃ s, cell (t + s) i = false := by
    intro t
    refine Classical.byContradiction fun hno => ?_
    refine Rule30Prize.no_column_eventually_constant i ⟨t, true, fun u hu => ?_⟩
    have h : ¬ cell (t + (u - t)) i = false := fun h => hno ⟨u - t, h⟩
    rw [show t + (u - t) = u by omega] at h
    simpa using h
  let T' := max T ((i + 1).toNat)
  have white_case : ∀ t, T' ≤ t → cell t i = false → cell (t + P) (i + 1) = cell t (i + 1) := by
    intro t ht h0
    have hi : i < t := by omega
    have h0' : cell (t + P) i = false := by rw [hcT t (by omega)]; exact h0
    rw [decode_white (by omega) h0', decode_white hi h0, hpar t (by omega),
      show t + P + 1 = (t + 1) + P by omega, hpar (t + 1) (by omega)]
  have key : ∀ s t, T' ≤ t → cell (t + s) i = false → cell (t + P) (i + 1) = cell t (i + 1) := by
    intro s
    induction s with
    | zero => intro t ht h; exact white_case t ht h
    | succ s ih =>
      intro t ht hs
      cases h0 : cell t i
      · exact white_case t ht h0
      · have hi : i < t := by omega
        have h0' : cell (t + P) i = true := by rw [hcT t (by omega)]; exact h0
        by_cases hodd : runLen t i % 2 = 1
        · rw [decode_black_odd hodd, decode_black_odd (by rw [hpar t (by omega)]; exact hodd)]
        · have heven : runLen t i % 2 = 0 := by omega
          rw [decode_black_even hi h0 heven,
            decode_black_even (by omega) h0' (by rw [hpar t (by omega)]; exact heven),
            show t + P + 1 = (t + 1) + P by omega,
            ih (t + 1) (by omega) (by rw [show t + 1 + s = t + (s + 1) by omega]; exact hs)]
  exact Rule30Jen.not_adjacent i hc
    ⟨T', P, hP, fun t ht => (hw t).elim fun s hs => key s t ht hs⟩

/-- **The same, as a corollary of the kit's masked Jen theorem.** On the white ticks of column `i`
the run parity reads column `i + 1` exactly (`decode_white`), and `Rule30MaskedJen.masked_jen`
forbids column `i + 1` to repeat with column `i`'s period on those ticks. -/
theorem not_both_periodic' (i : Int) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic (runParity i)) := by
  rintro ⟨hc, hp⟩
  obtain ⟨T, P, hP, hcT, hpT⟩ := common_period hc hp
  have hpar : ∀ t, T ≤ t → runLen (t + P) i % 2 = runLen t i % 2 := by
    intro t ht
    have h := hpT t ht
    unfold runParity at h
    by_cases ha : runLen (t + P) i % 2 = 1 <;> by_cases hb : runLen t i % 2 = 1 <;>
      simp [ha, hb] at h <;> omega
  refine Rule30MaskedJen.masked_jen i (T := max T ((i + 1).toNat)) hP
    (fun t ht => hcT t (by omega)) (fun t ht h0 => ?_)
  have hi : i < t := by omega
  have h0' : cell (t + P) i = false := by rw [hcT t (by omega)]; exact h0
  rw [decode_white (by omega) h0', decode_white hi h0, hpar t (by omega),
    show t + P + 1 = (t + 1) + P by omega, hpar (t + 1) (by omega)]

/-! ### The binary reading -/

/-- The parity of the depth, counted from the right edge, of the first black cell east of `i`. -/
def eastDepthOdd (t : Nat) (i : Int) : Bool := decide (((t : Int) - i - 1 - runLen t i) % 2 = 1)

/-- Site `i` read in binary: the cell, flipped when the first black east of it has odd depth.
For `i < t` this is the binary digit of `X t` at depth `t - i` (see the note). -/
def binaryReading (i : Int) (t : Nat) : Bool := xor (cell t i) (eastDepthOdd t i)

/-- Two integers read as the same parity bit have the same parity. -/
theorem mod_two_of_decide {a b : Int} (h : decide (a % 2 = 1) = decide (b % 2 = 1)) :
    a % 2 = b % 2 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · omega
  · rw [ha, hb] at h; exact absurd h (by decide)
  · rw [ha, hb] at h; exact absurd h (by decide)
  · omega

/-- **The base −2 digit and the binary digit at one site are never both eventually periodic.** -/
theorem not_both_periodic_binary (i : Int) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic (binaryReading i)) := by
  rintro ⟨hc, hb⟩
  obtain ⟨T, P, hP, hcT, hbT⟩ := common_period hc hb
  -- the depth parity repeats with period `P`, so the run parity repeats with period `2 P`
  have hdepth : ∀ t, T ≤ t → eastDepthOdd (t + P) i = eastDepthOdd t i := by
    intro t ht
    have h := hbT t ht
    unfold binaryReading at h
    rw [hcT t ht] at h
    revert h
    generalize cell t i = a
    generalize eastDepthOdd (t + P) i = b
    generalize eastDepthOdd t i = c
    cases a <;> cases b <;> cases c <;> decide
  have hdepth2 : ∀ t, T ≤ t → eastDepthOdd (t + 2 * P) i = eastDepthOdd t i := by
    intro t ht
    rw [show t + 2 * P = (t + P) + P by omega, hdepth (t + P) (by omega), hdepth t ht]
  refine not_both_periodic i ⟨hc, T, 2 * P, by omega, fun t ht => ?_⟩
  have h := mod_two_of_decide (hdepth2 t ht)
  have hrun : runLen (t + 2 * P) i % 2 = runLen t i % 2 := by omega
  unfold runParity
  rw [hrun]


/-! ### The row integer and its binary digits -/

/-- A colour as a digit. -/
def bit (a : Bool) : Int := if a then 1 else 0

/-- The lowest `n` digits of row `t`, read in base −2 from the right edge: digit `k` is the cell
at site `t - k`. -/
def read (t : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => read t n + (-2) ^ n * bit (cell t ((t : Int) - n))

/-- Row `t` as one integer, S45's `X t`: `Σ_{k ≤ 2t} cell t (t - k) * (-2)^k`. -/
def X (t : Nat) : Int := read t (2 * t + 1)

/-- The ordinary binary digit of `X t` at depth `t - i`, the depth of site `i`. -/
def binaryDigit (i : Int) (t : Nat) : Bool := decide (X t / 2 ^ ((t : Int) - i).toNat % 2 = 1)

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

/-- The sharp ranges of `n` base −2 digits. -/
theorem read_bounds (t : Nat) : ∀ n : Nat,
    (n % 2 = 0 → -(2 * 2 ^ n - 2) ≤ 3 * read t n ∧ 3 * read t n ≤ 2 ^ n - 1) ∧
    (n % 2 = 1 → -(2 ^ n - 2) ≤ 3 * read t n ∧ 3 * read t n ≤ 2 * 2 ^ n - 1)
  | 0 => by simp [read]
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := read_bounds t n
    have hp := two_pow_pos n
    have hs : (2 : Int) ^ (n + 1) = 2 ^ n * 2 := Int.pow_succ 2 n
    have hr : read t (n + 1) = read t n + (-2) ^ n * bit (cell t ((t : Int) - n)) := rfl
    rw [hr]
    rcases neg_two_pow n with ⟨h, hn⟩ | ⟨h, hn⟩ <;> rw [h] <;>
      rcases bit_cases (cell t ((t : Int) - n)) with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb]
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

theorem read_lt (t n : Nat) : -(2 ^ n) < read t n ∧ read t n < 2 ^ n := by
  have hp := two_pow_pos n
  obtain ⟨h0, h1⟩ := read_bounds t n
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have := h0 hn; exact ⟨by omega, by omega⟩
  · have := h1 hn; exact ⟨by omega, by omega⟩

/-- Above a black digit `K`, white digits add nothing. -/
theorem read_top (t K : Nat) (hb : cell t ((t : Int) - K) = true) : ∀ j : Nat,
    (∀ k : Nat, K < k → k ≤ K + j → cell t ((t : Int) - k) = false) →
      read t (K + 1 + j) = read t K + (-2) ^ K
  | 0, _ => by
    show read t K + (-2) ^ K * bit (cell t ((t : Int) - K)) = _
    rw [hb]; simp [bit]
  | j + 1, hw => by
    show read t (K + 1 + j) + (-2) ^ (K + 1 + j) * bit (cell t ((t : Int) - ((K + 1 + j : Nat) : Int))) = _
    rw [read_top t K hb j (fun k hk hk' => hw k hk (by omega)), hw (K + 1 + j) (by omega) (by omega)]
    simp [bit]

/-- **The sign of a base −2 numeral is the sign of its top digit.** -/
theorem read_sign {t K m : Nat} (hK : K < m) (hb : cell t ((t : Int) - K) = true)
    (hw : ∀ k : Nat, K < k → k < m → cell t ((t : Int) - k) = false) :
    read t m < 0 ↔ K % 2 = 1 := by
  have h := read_top t K hb (m - K - 1) (fun k hk hk' => hw k hk (by omega))
  rw [show K + 1 + (m - K - 1) = m by omega] at h
  have hlt := read_lt t K
  rcases neg_two_pow K with ⟨hp, hK2⟩ | ⟨hp, hK2⟩ <;> rw [hp] at h <;> constructor <;> intro <;> omega

theorem neg_two_pow_dvd (m : Nat) : ∀ j : Nat, ∃ q : Int, (-2 : Int) ^ (m + 1 + j) = 2 ^ (m + 1) * q
  | 0 => by
    rcases neg_two_pow (m + 1) with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by rw [h]; omega⟩
    · exact ⟨-1, by rw [h]; omega⟩
  | j + 1 => by
    obtain ⟨q, hq⟩ := neg_two_pow_dvd m j
    refine ⟨q * (-2), ?_⟩
    rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, Int.pow_succ, hq, Int.mul_assoc]

/-- Everything above digit `m` is a multiple of `2^(m+1)`. -/
theorem read_split (t m : Nat) : ∀ j : Nat, ∃ W : Int,
    read t (m + 1 + j) = read t m + (-2) ^ m * bit (cell t ((t : Int) - m)) + 2 ^ (m + 1) * W
  | 0 => ⟨0, by show read t m + _ = _; omega⟩
  | j + 1 => by
    obtain ⟨W, hW⟩ := read_split t m j
    obtain ⟨q, hq⟩ := neg_two_pow_dvd m j
    refine ⟨W + q * bit (cell t ((t : Int) - ((m + 1 + j : Nat) : Int))), ?_⟩
    show read t (m + 1 + j) + (-2) ^ (m + 1 + j) * bit (cell t ((t : Int) - ((m + 1 + j : Nat) : Int))) = _
    rw [hW, hq, Int.mul_add, Int.mul_assoc]
    omega

/-- A negative remainder costs one in the floor. -/
theorem floor_bit {P E W s δ : Int} (hP : 0 < P) (hlo : -P < E) (hhi : E < P)
    (hs : s = 1 ∨ s = -1) (hδ : δ = 0 ∨ δ = 1) :
    (E + (s * δ + 2 * W) * P) / P % 2 = if E < 0 then 1 - δ else δ := by
  have hP0 : P ≠ 0 := by omega
  by_cases hE : E < 0
  · simp only [hE, ↓reduceIte]
    have h : E + (s * δ + 2 * W) * P = (E + P) + (s * δ + 2 * W - 1) * P := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [h, Int.add_mul_ediv_right _ _ hP0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rcases hs with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega
  · simp only [hE, ↓reduceIte]
    rw [Int.add_mul_ediv_right _ _ hP0, Int.ediv_eq_zero_of_lt (by omega) hhi]
    rcases hs with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

/-- **The binary digit of `X t` at the depth of site `i` is the cell there, flipped when the
first black cell east of `i` lies at odd depth.** -/
theorem binaryDigit_eq {t : Nat} {i : Int} (hi : i < t) (hl : -(t : Int) ≤ i) :
    binaryDigit i t = binaryReading i t := by
  have hm : ((((t : Int) - i).toNat : Nat) : Int) = (t : Int) - i := by omega
  generalize hmdef : ((t : Int) - i).toNat = m at hm
  have hmi : (t : Int) - (m : Int) = i := by omega
  obtain ⟨W, hW⟩ := read_split t m (2 * t - m)
  rw [show m + 1 + (2 * t - m) = 2 * t + 1 by omega, hmi] at hW
  -- the first black cell east of `i` and the white run below it
  have hb := runLen_black hi
  have hin : i + (runLen t i : Int) + 1 ≤ t := by
    refine Int.not_lt.mp fun hlt => ?_
    rw [cell_eq_false_of_gt t _ hlt] at hb
    exact absurd hb (by decide)
  have hK : ((((t : Int) - i - 1 - runLen t i).toNat : Nat) : Int) = (t : Int) - i - 1 - runLen t i :=
    by omega
  generalize hKdef : ((t : Int) - i - 1 - runLen t i).toNat = K at hK
  have hsign : read t m < 0 ↔ K % 2 = 1 := by
    refine read_sign (by omega) (by rw [show (t : Int) - K = i + runLen t i + 1 by omega]; exact hb)
      (fun k hk hk' => ?_)
    have := runLen_white (t := t) (i := i) (k := m - 1 - k) (by omega)
    rwa [show i + ((m - 1 - k : Nat) : Int) + 1 = (t : Int) - k by omega] at this
  have hodd : (((t : Int) - i - 1 - runLen t i) % 2 = 1) ↔ K % 2 = 1 := by omega
  -- the floor
  have hlt := read_lt t m
  have hP := two_pow_pos m
  have hpow : (2 : Int) ^ (m + 1) = 2 ^ m * 2 := Int.pow_succ 2 m
  have hδ := bit_cases (cell t i)
  obtain ⟨s, hs, hsm⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ (-2 : Int) ^ m = s * 2 ^ m := by
    rcases neg_two_pow m with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; omega⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; omega⟩
  have hX : X t = read t m + (s * bit (cell t i) + 2 * W) * 2 ^ m := by
    unfold X; rw [hW, hsm, hpow]; grind
  have hfl := floor_bit (W := W) (δ := bit (cell t i)) hP hlt.1 hlt.2 hs
    (by rcases hδ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
  rw [← hX] at hfl
  have hiff : (((t : Int) - i - 1 - runLen t i) % 2 = 1) ↔ read t m < 0 := hodd.trans hsign.symm
  unfold binaryDigit binaryReading eastDepthOdd
  rw [hmdef, hfl]
  simp only [hiff]
  rcases hδ with ⟨hc, hδ⟩ | ⟨hc, hδ⟩ <;> rw [hδ, hc] <;> by_cases hE : read t m < 0 <;> simp [hE]

/-- Two sequences that agree from some tick on are periodic together. -/
theorem periodic_congr {f g : Nat → Bool} (T₀ : Nat) (h : ∀ t, T₀ ≤ t → f t = g t)
    (hf : EventuallyPeriodic f) : EventuallyPeriodic g := by
  obtain ⟨T, P, hP, hT⟩ := hf
  exact ⟨max T T₀, P, hP, fun t ht => by
    rw [← h t (by omega), ← h (t + P) (by omega), hT t (by omega)]⟩

/-- **At every site the base −2 digit of the row integer and its ordinary binary digit are never
both eventually periodic.** -/
theorem not_both_periodic_digit (i : Int) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic (binaryDigit i)) := by
  rintro ⟨hc, hb⟩
  refine not_both_periodic_binary i ⟨hc, periodic_congr (i.natAbs + 1) (fun t ht => ?_) hb⟩
  exact binaryDigit_eq (by omega) (by omega)

/-- **The centre column and the binary digit of `X t` at position `t` are never both eventually
periodic.** -/
theorem centre_not_both :
    ¬ (EventuallyPeriodic Rule30Prize.center ∧
      EventuallyPeriodic (fun t => decide (X t / 2 ^ t % 2 = 1))) := by
  rintro ⟨hc, hb⟩
  refine not_both_periodic_digit 0 ⟨hc, periodic_congr 0 (fun t _ => ?_) hb⟩
  simp [binaryDigit]

/-- **So "a periodic centre forces a periodic binary centre" is Problem 1 itself.** -/
theorem forcing_iff_problem1 :
    (EventuallyPeriodic Rule30Prize.center →
      EventuallyPeriodic (fun t => decide (X t / 2 ^ t % 2 = 1))) ↔ Rule30Prize.Problem1 :=
  ⟨fun h hc => centre_not_both ⟨hc, h hc⟩, fun h hc => absurd hc h⟩


/-! ### The obstruction -/

/-- **On a white tick of column `i`, consecutive binary digits read the cell just east:**
`cell t (i + 1) = O t xor O (t + 1) xor cell (t + 1) i` for the binary digit `O = binaryDigit i`.
The clock `t - i - 1` cancels between the two ticks. -/
theorem decode_white_binary {t : Nat} {i : Int} (hi : i < t) (hl : -(t : Int) ≤ i)
    (h0 : cell t i = false) :
    cell t (i + 1) = xor (xor (binaryDigit i t) (binaryDigit i (t + 1))) (cell (t + 1) i) := by
  rw [decode_white hi h0, binaryDigit_eq hi hl, binaryDigit_eq (by omega) (by omega)]
  unfold binaryReading eastDepthOdd
  rw [h0]
  cases cell (t + 1) i <;>
    by_cases h1 : ((t : Int) - i - 1 - runLen t i) % 2 = 1 <;>
    by_cases h2 : (((t + 1 : Nat) : Int) - i - 1 - runLen (t + 1) i) % 2 = 1 <;>
    by_cases h3 : runLen t i % 2 = runLen (t + 1) i % 2 <;>
    simp [h1, h3] <;> omega

/-- **The obstruction.** Suppose that on the white ticks of column `i` the cell just east is a
function of a bounded window of column `i` and of a reading `R`. Then column `i` and `R` are never
both eventually periodic (masked Jen). So a periodic column `i` can never force such a reading to be
periodic, unless no column is periodic. -/
theorem masked_obstruction (i : Int) (R : Nat → Bool) (L T₀ : Nat)
    (G : (Nat → Bool) → (Nat → Bool) → Bool)
    (hG : ∀ f f' g g' : Nat → Bool, (∀ k, k ≤ L → f k = f' k) → (∀ k, k ≤ L → g k = g' k) →
      G f g = G f' g')
    (hdec : ∀ t, T₀ ≤ t → cell t i = false →
      cell t (i + 1) = G (fun k => cell (t + k) i) (fun k => R (t + k))) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic R) := by
  rintro ⟨hc, hR⟩
  obtain ⟨T, P, hP, hcT, hRT⟩ := common_period hc hR
  refine Rule30MaskedJen.masked_jen i (T := max T T₀) hP (fun t ht => hcT t (by omega))
    (fun t ht h0 => ?_)
  have h0' : cell (t + P) i = false := by rw [hcT t (by omega)]; exact h0
  rw [hdec (t + P) (by omega) h0', hdec t (by omega) h0]
  refine hG _ _ _ _ (fun k _ => ?_) (fun k _ => ?_)
  · show cell (t + P + k) i = cell (t + k) i
    rw [show t + P + k = (t + k) + P by omega, hcT (t + k) (by omega)]
  · show R (t + P + k) = R (t + k)
    rw [show t + P + k = (t + k) + P by omega, hRT (t + k) (by omega)]

/-- **The other side.** A bounded-window function of a sequence is eventually periodic whenever the
sequence is. For a reading of column `i` alone, "not both periodic" is therefore "column `i` is not
periodic". -/
theorem window_periodic (f R : Nat → Bool) (L T₀ : Nat) (G : (Nat → Bool) → Bool)
    (hG : ∀ g g' : Nat → Bool, (∀ k, k ≤ L → g k = g' k) → G g = G g')
    (hR : ∀ t, T₀ ≤ t → R t = G (fun k => f (t + k))) (hf : EventuallyPeriodic f) :
    EventuallyPeriodic R := by
  obtain ⟨T, P, hP, hT⟩ := hf
  refine ⟨max T T₀, P, hP, fun t ht => ?_⟩
  rw [hR (t + P) (by omega), hR t (by omega)]
  refine hG _ _ fun k _ => ?_
  show f (t + P + k) = f (t + k)
  rw [show t + P + k = (t + k) + P by omega, hT (t + k) (by omega)]

/-- The binary digit is a reading of the first kind, with a window of two ticks. -/
theorem not_both_periodic_digit' (i : Int) :
    ¬ (EventuallyPeriodic (fun t => cell t i) ∧ EventuallyPeriodic (binaryDigit i)) :=
  masked_obstruction i (binaryDigit i) 1 (i.natAbs + 1)
    (fun f g => xor (xor (g 0) (g 1)) (f 1))
    (fun f f' g g' hf hg => by
      simp only [hf 1 (Nat.le_refl 1), hg 0 (Nat.zero_le 1), hg 1 (Nat.le_refl 1)])
    (fun t ht h0 => decode_white_binary (by omega) (by omega) h0)

end SecondReading
