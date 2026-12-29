module

public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30PeriodTwoCoupled
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Unbounded Wheel Period-Doubling Coupled to a Blind Period-Two Centre

This module explores the mathematical bridges between the proved unbounded
period-doubling law of Rule 30 diagonals and an eventual period-two centre
column (Wall 1 / `Q01`).

Main results:

1. Period 2 cannot stop western or eastern period-doubling
   (`E_doubling_forever`, `E_infinitely_many_doublings`,
   `east_right_edge_doubling_blind`): inside every nonzero finite `zrow` start
   `L` (even if `InX L` held forever), for every exponent `e` there is a first
   doubling white wheel `w` whose prefix `0 .. w` is eventually `2^e`-periodic,
   `E L m w` is eventually white, `E L m (w + 1)` is eventually
   `2^e`-anti-periodic (least period `2^(e+1)`), and `E L m (w + 2)` is
   eventually black. On the east side, finite right halves driven by `altCol`
   likewise keep the exact right-edge doubling recurrence blind to the centre.
2. Even vs. odd white-wheel parity asymmetry (`odd_white_k1_impossible`,
   `odd_white_k3_impossible`, `odd_white_k5_impossible`,
   `odd_white_k7_impossible`, `odd_white_k9_impossible`,
   `odd_white_k11_impossible`, `odd_white_golden_k13_impossible`,
   `odd_white_golden_k15_impossible`, `Q01_of_odd_white_impossible`,
   `not_eventually_period_two_of_odd_white_impossible`,
   `not_eventually_period_two_of_odd_white_golden`): whereas every even-gap
   permanent white wheel admits eternal `InX` solutions, odd-separation
   permanent white wheels `zrow L t (2*q + 1 + t) = false` are unconditionally
   impossible at `k0 = 1, 3, 5, 7, 9, 11` even with arbitrary infinite west and
   no `golden` filter (and at `k0 = 13, 15` under `golden`). Ruling out
   odd-separation white wheels for all `q` implies `Q01` directly.
3. Two-white-wheel doubling collisions (`backCol_eq_E_west`,
   `two_white_wheels_fsr`, `E_28_white`, `Q01_of_no_periodic_white_driver`,
   `Q01_of_no_two_white_wheels`): across any permanent white wheel `w2`, an
   earlier permanent white wheel `w1 = w2 - g` forces `backCol a g = false`
   (an `r`-bit periodic FSR for odd `g = 2*r + 1`, and period `2` at the first
   doubling gap `g = 5`). Excluding periodic drivers or second white wheels
   behind an even-separation white wheel implies `Q01`.
4. Logarithmic large-lag repeat deficit from the doubling ladder
   (`freeWord_doubling_rung_large_lag`, `freeWord_doubling_log_large_lag`):
   combining `Rule30ClockReach.boundary` and `prefix_or_anchor` with
   `Rule30EdgeLocation.locate` yields `2*len + depth n + 3 <= m + 2*j` at every
   clock rung `n` and `2*len + 14*(2*j).log2 + 87642 <= m + 2*j` for large-lag
   repeats of `freeWord L`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Wall1Doubling

open Rule30AgedLeftDiagonals (Recurrence PeriodFrom Ld_recurrence)
open Rule30ClockReach (Prefix Pair boundary prefix_or_anchor depth onset)
open Rule30EdgeLocation (Diagram Law Edge Cycles SameWord locate)
open Rule30Ether (drv drv_init)
open Rule30FiniteDiagonals (Ld Ld_zero_succ Ld_one_succ Ld_step)
open Rule30FirstLossBounds (backCol backCol_explicit_two_to_five backPolys backPolys_spec win)
open Rule30FourFronts (forced_front_low_left_side)
open Rule30FourFrontsBase (OnStrip)
open Rule30FourLeftSides (A0 Sp A0_return)
open Rule30Jen (rule cell cell_left_edge cell_eq_false_of_lt)
open Rule30LeftReset (EvPer EvWhite par period_or_white white_shift)
open Rule30PeriodTwo (normalize m1_even golden effective_white)
open Rule30Prize (center)
open Rule30Realization (evol)
open Rule30ZeroBoundary (zrow zrow_wall zrow_zero_of_pos zrow_succ zrow_shift zrow_edge
  InX Q01 FinSupp last_black leftRow leftRow_fin left_half_is_zbl)
open Rule30ZeroWallDiagonals (E E_entry E_zero E_one E_periodic E_profile_bound
  E_black_after_white freeWord rows_agree)

set_option autoImplicit false

/-! ## 1. Unbounded doubling persists inside `zrow` and `drv` -/

private theorem par_succ_left (a : Nat → Bool) (t : Nat) :
    ∀ n, xor (a t) (par a (t + 1) n) = xor (par a t n) (a (t + n))
  | 0 => by simp [par]
  | n + 1 => by
    simp only [par]
    have h := par_succ_left a t n
    rw [show t + 1 + n = t + (n + 1) by omega]
    revert h
    cases a t <;> cases par a (t + 1) n <;> cases par a t n <;> cases a (t + n) <;>
      cases a (t + (n + 1)) <;> decide

private theorem par_const_of_per {a : Nat → Bool} {s L : Nat}
    (ha : ∀ t, s ≤ t → a (t + L) = a t) :
    ∀ t, s ≤ t → par a t L = par a s L := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  clear ht
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := par_succ_left a (s + k) L
    rw [ha (s + k) (by omega)] at h
    have hstep : par a (s + k + 1) L = par a (s + k) L := by
      revert h
      cases a (s + k) <;> cases par a (s + k + 1) L <;> cases par a (s + k) L <;> decide
    rw [show s + (k + 1) = s + k + 1 by omega, hstep, ih]

private theorem exists_least (P : Nat → Prop) :
    (∃ n, P n) → ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ j, j < n ∧ P j
    · obtain ⟨j, hjn, hj⟩ := hlt
      exact ih j hjn hj
    · exact ⟨n, hn, fun j hjn hj => hlt ⟨j, hjn, hj⟩⟩

private theorem evPer_mul {f : Nat → Bool} {P : Nat} (hf : EvPer f P) (k : Nat) :
    EvPer f (k * P) := by
  obtain ⟨T, hT⟩ := hf
  refine ⟨T, fun t ht => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * P = k * P + P by rw [Nat.succ_mul], ← Nat.add_assoc, hT _ (by omega), ih]

private theorem evPer_of_dvd {f : Nat → Bool} {P Q : Nat} (hf : EvPer f P) (hd : P ∣ Q) :
    EvPer f Q := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_comm]
  exact evPer_mul hf k

private theorem E_not_all_evPer {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (Q : Nat) (hQ : 0 < Q) :
    ∃ j, ¬ EvPer (E L m j) Q := by
  apply Classical.byContradiction
  intro hall
  have hev : ∀ j, j ≤ 2 ^ (2 * Q) + 1 → EvPer (E L m j) Q :=
    fun j _ => Classical.byContradiction fun hne => hall ⟨j, hne⟩
  have hb := E_profile_bound hm hedge hfin hQ hev
  omega

/-- Period 2 cannot stop western wheel period-doubling: for every nonzero finite
start `L` of `zrow` (`m >= 1`) and every exponent `e`, there exists a first
doubling white wheel `w >= 1` such that wheels `0 .. w` are eventually
`2^e`-periodic, `E L m w` is eventually white, `E L m (w + 1)` is eventually
`2^e`-anti-periodic (hence NOT `2^e`-periodic, with period `2^(e+1)`), and
`E L m (w + 2)` is eventually black. -/
theorem E_doubling_forever {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (e : Nat) :
    ∃ w, 1 ≤ w ∧
      (∀ j, j ≤ w → EvPer (E L m j) (2 ^ e)) ∧
      EvWhite (E L m w) ∧
      (∃ T, ∀ t, T ≤ t → E L m (w + 1) (t + 2 ^ e) = !E L m (w + 1) t) ∧
      ¬ EvPer (E L m (w + 1)) (2 ^ e) ∧
      EvPer (E L m (w + 1)) (2 ^ (e + 1)) ∧
      (∃ T, ∀ t, T ≤ t → E L m (w + 2) t = true) := by
  have hex := E_not_all_evPer hm hedge hfin (2 ^ e) (Nat.two_pow_pos e)
  obtain ⟨j0, hj0_not, hj0_min_raw⟩ := exists_least (fun j => ¬ EvPer (E L m j) (2 ^ e)) hex
  have hj0_min : ∀ j, j < j0 → EvPer (E L m j) (2 ^ e) := fun j hj =>
    Classical.byContradiction (hj0_min_raw j hj)
  have hj0_ge2 : 2 ≤ j0 := by
    by_cases h0 : j0 = 0
    · exfalso; apply hj0_not; rw [h0]
      exact ⟨0, fun t _ => by rw [E_zero hm hedge hfin, E_zero hm hedge hfin]⟩
    · by_cases h1 : j0 = 1
      · exfalso; apply hj0_not; rw [h1]
        exact ⟨1, fun t ht => by
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [show s + 1 + 2 ^ e = (s + 2 ^ e) + 1 by omega,
              E_one hm hedge hfin, E_one hm hedge hfin]⟩
      · omega
  let w := j0 - 1
  have hw1 : 1 ≤ w := by omega
  have hw_eq : w + 1 = j0 := by omega
  have hpref : ∀ j, j ≤ w → EvPer (E L m j) (2 ^ e) := fun j hj => hj0_min j (by omega)
  obtain ⟨Ta, hTa⟩ := hpref (w - 1) (by omega)
  obtain ⟨Tb, hTb⟩ := hpref w (Nat.le_refl w)
  let S := max (max Ta Tb) (w + 1)
  have hrec : ∀ t, E L m (w + 1) (S + (t + 1)) =
      xor (E L m (w - 1) (S + t)) (E L m w (S + t) || E L m (w + 1) (S + t)) := by
    intro t
    have h := E_entry L m (w - 1) (S + t) (by dsimp [S]; omega)
    rw [show w - 1 + 2 = w + 1 by omega, show w - 1 + 1 = w by omega,
        show S + t + 1 = S + (t + 1) by omega] at h
    exact h
  have hpw := period_or_white
    (x := fun t => E L m (w + 1) (S + t))
    (a := fun t => E L m (w - 1) (S + t))
    (b := fun t => E L m w (S + t))
    (s := 0) (L := 2 ^ e) hrec
    (fun t _ => by rw [show S + (t + 2 ^ e) = (S + t) + 2 ^ e by omega]; exact hTa _ (by omega))
    (fun t _ => by rw [show S + (t + 2 ^ e) = (S + t) + 2 ^ e by omega]; exact hTb _ (by omega))
  have hw_white : EvWhite (E L m w) := by
    rcases hpw with hU | hU
    · exfalso; apply hj0_not; rw [← hw_eq]
      refine ⟨S + 2 ^ e, fun t ht => ?_⟩
      have hSt : S ≤ t := Nat.le_trans (Nat.le_add_right S (2 ^ e)) ht
      obtain ⟨r, rfl⟩ : ∃ r, t = S + r := ⟨t - S, by omega⟩
      rw [show S + r + 2 ^ e = S + (r + 2 ^ e) by omega]
      exact hU r (by omega)
    · refine ⟨S, fun t ht => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r, t = S + r := ⟨t - S, by omega⟩
      exact hU r (Nat.zero_le r)
  have ⟨Tw, hTw⟩ := hw_white
  let S2 := max S Tw
  have hrec2 : ∀ t, E L m (w + 1) (S2 + (t + 1)) =
      xor (E L m (w - 1) (S2 + t)) (E L m w (S2 + t) || E L m (w + 1) (S2 + t)) := by
    intro t
    have h := E_entry L m (w - 1) (S2 + t) (by dsimp [S2, S]; omega)
    rw [show w - 1 + 2 = w + 1 by omega, show w - 1 + 1 = w by omega,
        show S2 + t + 1 = S2 + (t + 1) by omega] at h
    exact h
  have ha2 : ∀ t, 0 ≤ t → E L m (w - 1) (S2 + (t + 2 ^ e)) = E L m (w - 1) (S2 + t) := fun t _ => by
    rw [show S2 + (t + 2 ^ e) = (S2 + t) + 2 ^ e by omega]; exact hTa _ (by dsimp [S2, S]; omega)
  have hb2 : ∀ t, 0 ≤ t → E L m w (S2 + t) = false := fun t _ => hTw _ (by dsimp [S2]; omega)
  have hws : ∀ r, E L m (w + 1) (S2 + (r + 2 ^ e)) =
      xor (E L m (w + 1) (S2 + r)) (par (fun t => E L m (w - 1) (S2 + t)) r (2 ^ e)) :=
    fun r => white_shift (x := fun t => E L m (w + 1) (S2 + t))
      (a := fun t => E L m (w - 1) (S2 + t)) (b := fun t => E L m w (S2 + t))
      hrec2 hb2 r (Nat.zero_le r)
  have hanti : ∃ T, ∀ t, T ≤ t → E L m (w + 1) (t + 2 ^ e) = !E L m (w + 1) t := by
    cases hpar : par (fun t => E L m (w - 1) (S2 + t)) 0 (2 ^ e) with
    | false =>
      exfalso; apply hj0_not; rw [← hw_eq]
      refine ⟨S2, fun t ht => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r, t = S2 + r := ⟨t - S2, by omega⟩
      have ws := hws r
      rw [par_const_of_per ha2 r (Nat.zero_le r), hpar] at ws
      rw [show S2 + r + 2 ^ e = S2 + (r + 2 ^ e) by omega, ws]
      cases E L m (w + 1) (S2 + r) <;> rfl
    | true =>
      refine ⟨S2, fun t ht => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r, t = S2 + r := ⟨t - S2, by omega⟩
      have ws := hws r
      rw [par_const_of_per ha2 r (Nat.zero_le r), hpar] at ws
      rw [show S2 + r + 2 ^ e = S2 + (r + 2 ^ e) by omega, ws]
      cases E L m (w + 1) (S2 + r) <;> rfl
  have hper2 : EvPer (E L m (w + 1)) (2 ^ (e + 1)) := by
    obtain ⟨T, hT⟩ := hanti
    refine ⟨T, fun t ht => ?_⟩
    rw [Nat.pow_succ, show t + 2 ^ e * 2 = (t + 2 ^ e) + 2 ^ e by omega,
        hT (t + 2 ^ e) (Nat.le_trans ht (Nat.le_add_right t (2 ^ e))), hT t ht, Bool.not_not]
  exact ⟨w, hw1, hpref, hw_white, hanti, by rwa [hw_eq], hper2,
    E_black_after_white hm hedge hfin hw_white⟩

/-- Infinitely many distinct period-doubling white wheels occur inside every
nonzero finite `zrow` start (at arbitrarily large wheel indices `w > N`). -/
theorem E_infinitely_many_doublings {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (N : Nat) :
    ∃ w, N < w ∧ EvWhite (E L m w) ∧
      (∃ T, ∀ t, T ≤ t → E L m (w + 1) (t + 2 ^ (N + 1)) = !E L m (w + 1) t) ∧
      (∃ T, ∀ t, T ≤ t → E L m (w + 2) t = true) := by
  obtain ⟨w, _, _, hw, hanti, hnot, _, hblk⟩ := E_doubling_forever hm hedge hfin (N + 1)
  have hgt : N < w := by
    apply Classical.byContradiction
    intro hle
    apply hnot
    have hpow : 2 ^ (w + 1) ∣ 2 ^ (N + 1) :=
      Nat.pow_dvd_pow 2 (by omega : w + 1 ≤ N + 1)
    exact evPer_of_dvd (E_periodic hm hedge hfin (w + 1)) hpow
  exact ⟨w, hgt, hw, hanti, hblk⟩

/-- Right-edge rays `ER c R WR j t = drv c R t (WR + t - j)` of a finite right
half driven by any centre column `c` (including `altCol`). -/
def ER (c R : Nat → Bool) (WR j t : Nat) : Bool := drv c R t (WR + t - j)

private theorem drv_right_edge (c R : Nat → Bool) {WR : Nat} (hWR : 1 ≤ WR)
    (hedge : R WR = true) (hfin : ∀ k, WR < k → R k = false) :
    ∀ t, drv c R t (WR + t) = true ∧ ∀ k, WR + t < k → drv c R t k = false := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, fun k hk => ?_⟩
    · rw [Nat.add_zero, drv_init c R WR hWR]; exact hedge
    · rw [Nat.add_zero] at hk; rw [drv_init c R k (by omega)]; exact hfin k hk
  | succ t ih =>
    refine ⟨?_, fun k hk => ?_⟩
    · obtain ⟨p, hp⟩ : ∃ p, WR + (t + 1) = p + 1 := ⟨WR + t, by omega⟩
      rw [hp, drv, show p = WR + t by omega, ih.1, ih.2 (WR + t + 1) (by omega),
          ih.2 (WR + t + 2) (by omega)]
      rfl
    · obtain ⟨p, hp⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
      rw [hp, drv, ih.2 p (by omega), ih.2 (p + 1) (by omega), ih.2 (p + 2) (by omega)]
      rfl

/-- Eastern right-edge rays of any finite right half `R` driven by `c` (such as
`altCol`) obey the exact right-edge doubling recurrence independent of `c`
whenever `j + 3 <= WR + t`. -/
theorem east_right_edge_doubling_blind (c R : Nat → Bool) {WR : Nat} (hWR : 1 ≤ WR)
    (hedge : R WR = true) (hfin : ∀ k, WR < k → R k = false) :
    (∀ t, ER c R WR 0 t = true) ∧
    (∀ j t, j + 3 ≤ WR + t →
      ER c R WR (j + 2) (t + 1) =
        xor (ER c R WR (j + 2) t) (ER c R WR (j + 1) t || ER c R WR j t)) := by
  refine ⟨fun t => by unfold ER; rw [Nat.sub_zero]; exact (drv_right_edge c R hWR hedge hfin t).1,
    fun j t h => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, WR + t - (j + 2) = p + 1 := ⟨WR + t - (j + 3), by omega⟩
  unfold ER
  rw [show WR + (t + 1) - (j + 2) = (p + 1) + 1 by omega, drv,
      show WR + t - (j + 2) = p + 1 by omega,
      show WR + t - (j + 1) = p + 2 by omega,
      show WR + t - j = p + 3 by omega]
  rfl

/-! ## 2. Odd-separation permanent white wheels and `OddWhiteImpossible` -/

private theorem zrow_antidiag_step (L : Nat → Bool) {c t : Nat} (ht : t + 1 < c) :
    zrow L (t + 1) (c - (t + 1)) =
      xor (zrow L t (c - t)) (zrow L t (c - 1 - t) || zrow L t (c - 2 - t)) := by
  have hs := zrow_succ L t (c - 2 - t)
  rw [show c - 2 - t + 1 = c - (t + 1) by omega,
      show c - 2 - t + 2 = c - t by omega] at hs
  rw [hs, show c - 1 - t = c - (t + 1) by omega]

/-- Antidiagonal Gray-code bitmask scanner. -/
def scanLoop (orMask : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, t, cur, acc =>
    let acc' := if cur then acc ||| (1 <<< t) else acc
    let cur' := xor cur (orMask.testBit t)
    scanLoop orMask n (t + 1) cur' acc'

/-- Scan antidiagonal `c` from `tMin` with initial value `v0` using
predecessor bitmasks `p1` (`c - 1`) and `p2` (`c - 2`). -/
def scanMask (p1 p2 tMin c : Nat) (v0 : Bool) : Nat :=
  scanLoop (p1 ||| p2) (c - tMin) tMin v0 0

private theorem testBit_one_shiftLeft (t i : Nat) : (1 <<< t).testBit i = decide (i = t) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : i = t
  · subst h; simp
  · have h' : t ≠ i := fun e => h e.symm
    simp [h, h']

private theorem scanLoop_below (orMask : Nat) :
    ∀ n t0 cur acc i, i < t0 → (scanLoop orMask n t0 cur acc).testBit i = acc.testBit i
  | 0, _, _, _, _, _ => rfl
  | n + 1, t0, cur, acc, i, hi => by
    unfold scanLoop
    rw [scanLoop_below orMask n (t0 + 1) _ _ i (by omega)]
    cases cur
    · rfl
    · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
        show ¬(i = t0) by omega, decide_false, Bool.or_false]

private theorem scanLoop_above (orMask : Nat) :
    ∀ n t0 cur acc i, t0 + n ≤ i → (scanLoop orMask n t0 cur acc).testBit i = acc.testBit i
  | 0, _, _, _, _, _ => rfl
  | n + 1, t0, cur, acc, i, hi => by
    unfold scanLoop
    rw [scanLoop_above orMask n (t0 + 1) _ _ i (by omega)]
    cases cur
    · rfl
    · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
        show ¬(i = t0) by omega, decide_false, Bool.or_false]

private theorem scanLoop_spec (orMask : Nat) (f : Nat → Bool) :
    ∀ n t0 acc,
      (∀ t, t0 ≤ t → t + 1 < t0 + n → f (t + 1) = xor (f t) (orMask.testBit t)) →
      (∀ t, t0 ≤ t → t < t0 + n → acc.testBit t = false) →
      ∀ t, t0 ≤ t → t < t0 + n → (scanLoop orMask n t0 (f t0) acc).testBit t = f t
  | 0, _, _, _, _, _, ht1, ht2 => by omega
  | n + 1, t0, acc, hstep, hacc, t, ht1, ht2 => by
    unfold scanLoop
    have hacc' : ∀ u, t0 + 1 ≤ u → u < t0 + 1 + n →
        (if f t0 then acc ||| (1 <<< t0) else acc).testBit u = false := by
      intro u hu1 hu2
      cases f t0
      · exact hacc u (by omega) (by omega)
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft,
          show ¬(u = t0) by omega, decide_false, Bool.or_false]
        exact hacc u (by omega) (by omega)
    by_cases h0 : t = t0
    · subst h0
      rw [scanLoop_below orMask n (t + 1) _ _ t (by omega)]
      cases hf : f t
      · exact hacc t (Nat.le_refl t) (by omega)
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true]
    · have hcur : xor (f t0) (orMask.testBit t0) = f (t0 + 1) :=
        (hstep t0 (Nat.le_refl t0) (by omega)).symm
      rw [hcur]
      exact scanLoop_spec orMask f n (t0 + 1) _
        (fun u hu1 hu2 => hstep u (by omega) (by omega)) hacc' t (by omega) (by omega)

/-- Bitmask `m` matches antidiagonal `c` of `zrow L` on `[tMin, c)` and is zero
outside `[tMin, c)`. -/
def DiagMatch (L : Nat → Bool) (c tMin m : Nat) : Prop :=
  (∀ t, tMin ≤ t → t < c → m.testBit t = zrow L t (c - t)) ∧
  (∀ t, t < tMin ∨ c ≤ t → m.testBit t = false)

private theorem scanMask_match {L : Nat → Bool} {c tMin p1 p2 tMin1 tMin2 : Nat}
    (h1 : DiagMatch L (c - 1) tMin1 p1) (h2 : DiagMatch L (c - 2) tMin2 p2)
    (ht1 : tMin1 ≤ tMin) (ht2 : tMin2 ≤ tMin) (hc : 2 ≤ c) (hle : tMin ≤ c) :
    DiagMatch L c tMin (scanMask p1 p2 tMin c (zrow L tMin (c - tMin))) := by
  unfold scanMask
  refine ⟨fun t hlo hhi => ?_, fun t hout => ?_⟩
  · have hstep : ∀ u, tMin ≤ u → u + 1 < tMin + (c - tMin) →
        zrow L (u + 1) (c - (u + 1)) = xor (zrow L u (c - u)) ((p1 ||| p2).testBit u) := by
      intro u hu1 hu2
      rw [zrow_antidiag_step L (by omega), Nat.testBit_or,
          h1.1 u (by omega) (by omega), show c - 1 - u = (c - 1) - u by omega]
      by_cases hu_prev2 : u < c - 2
      · rw [h2.1 u (by omega) hu_prev2, show c - 2 - u = (c - 2) - u by omega]
      · have hu_eq : u = c - 2 := by omega
        subst hu_eq
        rw [h2.2 (c - 2) (Or.inr (Nat.le_refl _)), Nat.sub_self, zrow_wall]
    exact scanLoop_spec (p1 ||| p2) (fun u => zrow L u (c - u)) (c - tMin) tMin 0
      hstep (fun _ _ _ => Nat.zero_testBit _) t hlo (by omega)
  · rcases hout with hlt | hge
    · rw [scanLoop_below _ _ _ _ _ _ hlt]; exact Nat.zero_testBit _
    · rw [scanLoop_above _ _ _ _ _ _ (by omega)]; exact Nat.zero_testBit _

private theorem ite_not_false_eq_true {b c : Bool} (h : (if !b then false else c) = true) :
    b = true ∧ c = true := by
  cases b <;> cases c <;> simp at h ⊢

/-- Exact DFS pruner for odd-separation permanent white wheels under bare `InX`:
returns `true` only when every infinite extension `a(s) ∈ {false, true}` fails
`InX` within `fuel` steps. -/
def oddTreeDead (k0 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, s, dm1, d0 =>
    let cOdd := k0 + 2 * s - 1
    let cEv  := k0 + 2 * s
    let d1_0 := scanMask d0 dm1 (s - 1) cOdd false
    let d2_0 := scanMask d1_0 d0 s cEv false
    let ok0  := if d2_0.testBit (cEv - 1) then oddTreeDead k0 fuel (s + 1) d1_0 d2_0 else true
    if !ok0 then false
    else
      let d1_1 := scanMask d0 dm1 (s - 1) cOdd true
      let d2_1 := scanMask d1_1 d0 s cEv false
      if d2_1.testBit (cEv - 1) then oddTreeDead k0 fuel (s + 1) d1_1 d2_1 else true

/-- Structurally recursive enumerator of initial interior words `I0[1 .. k0 - 1]`
for odd `k0 >= 3`, checking that every valid branch dies in `oddTreeDead`. -/
def oddInitDead (k0 fuel : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, dm1, d0 =>
    let dk := scanMask d0 dm1 0 k0 false
    if !dk.testBit (k0 - 1) then true
    else oddTreeDead k0 fuel 1 d0 dk
  | rem + 1, c, dm1, d0 =>
    let d_0 := scanMask d0 dm1 0 c false
    let ok0 := if c % 2 = 1 && !d_0.testBit (c - 1) then true
               else oddInitDead k0 fuel rem (c + 1) d0 d_0
    if !ok0 then false
    else
      let d_1 := scanMask d0 dm1 0 c true
      if c % 2 = 1 && !d_1.testBit (c - 1) then true
      else oddInitDead k0 fuel rem (c + 1) d0 d_1

/-- Top-level odd-separation impossibility checker for `k0 >= 3` (`I0[1] = true`). -/
def oddAllDead (k0 fuel : Nat) : Bool :=
  oddInitDead k0 fuel (k0 - 2) 2 0 1

/-- Golden-filtered odd-separation DFS pruner (`InX` + no `00` in `freeWord`). -/
def oddGoldTreeDead (k0 : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, s, dm1, d0, prevF =>
    let cOdd := k0 + 2 * s - 1
    let cEv  := k0 + 2 * s
    let d1_0 := scanMask d0 dm1 (s - 1) cOdd false
    let f0   := d1_0.testBit (cOdd - 1)
    let ok0  :=
      if !prevF && !f0 then true
      else
        let d2_0 := scanMask d1_0 d0 s cEv false
        if d2_0.testBit (cEv - 1) then oddGoldTreeDead k0 fuel (s + 1) d1_0 d2_0 f0 else true
    if !ok0 then false
    else
      let d1_1 := scanMask d0 dm1 (s - 1) cOdd true
      let f1   := d1_1.testBit (cOdd - 1)
      if !prevF && !f1 then true
      else
        let d2_1 := scanMask d1_1 d0 s cEv false
        if d2_1.testBit (cEv - 1) then oddGoldTreeDead k0 fuel (s + 1) d1_1 d2_1 f1 else true

def oddGoldInitDead (k0 fuel : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, dm1, d0, prevF =>
    let dk := scanMask d0 dm1 0 k0 false
    if !dk.testBit (k0 - 1) then true
    else oddGoldTreeDead k0 fuel 1 d0 dk prevF
  | rem + 1, c, dm1, d0, prevF =>
    let d_0 := scanMask d0 dm1 0 c false
    let ok0 :=
      if c % 2 = 1 then
        if !d_0.testBit (c - 1) then true
        else oddGoldInitDead k0 fuel rem (c + 1) d0 d_0 prevF
      else
        let f0 := d_0.testBit (c - 1)
        if !prevF && !f0 then true
        else oddGoldInitDead k0 fuel rem (c + 1) d0 d_0 f0
    if !ok0 then false
    else
      let d_1 := scanMask d0 dm1 0 c true
      if c % 2 = 1 then
        if !d_1.testBit (c - 1) then true
        else oddGoldInitDead k0 fuel rem (c + 1) d0 d_1 prevF
      else
        let f1 := d_1.testBit (c - 1)
        if !prevF && !f1 then true
        else oddGoldInitDead k0 fuel rem (c + 1) d0 d_1 f1

def oddGoldAllDead (k0 fuel : Nat) : Bool :=
  oddGoldInitDead k0 fuel (k0 - 2) 2 0 1 true

private theorem oddTreeDead_sound {L : Nat → Bool} {k0 : Nat} (hk0 : 3 ≤ k0) (hodd : k0 % 2 = 1)
    (hX : InX L) (hw : ∀ t, zrow L t (k0 + t) = false) :
    ∀ fuel s dm1 d0 t1, 1 ≤ s → t1 ≤ s - 1 →
      DiagMatch L (k0 + 2 * s - 3) t1 dm1 →
      DiagMatch L (k0 + 2 * s - 2) (s - 1) d0 →
      oddTreeDead k0 fuel s dm1 d0 = true → False
  | 0, _, _, _, _, _, _, _, _, h => by simp [oddTreeDead] at h
  | fuel + 1, s, dm1, d0, t1, hs, ht1, hm1, hm0, hdead => by
    unfold oddTreeDead at hdead
    dsimp only at hdead
    obtain ⟨hbranch0, hbranch1⟩ := ite_not_false_eq_true hdead
    have hdm1 : DiagMatch L (k0 + 2 * s - 1 - 2) t1 dm1 := by
      rwa [show k0 + 2 * s - 1 - 2 = k0 + 2 * s - 3 by omega]
    have hdm0 : DiagMatch L (k0 + 2 * s - 1 - 1) (s - 1) d0 := by
      rwa [show k0 + 2 * s - 1 - 1 = k0 + 2 * s - 2 by omega]
    have hd1 : DiagMatch L (k0 + 2 * s - 1) (s - 1)
        (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) :=
      scanMask_match hdm0 hdm1 (Nat.le_refl _) ht1 (by omega) (by omega)
    have hwh : zrow L s (k0 + 2 * s - s) = false := by
      rw [show k0 + 2 * s - s = k0 + s by omega]; exact hw s
    have hd2 : DiagMatch L (k0 + 2 * s) s
        (scanMask (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
            (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) d0 s (k0 + 2 * s) false) := by
      rw [← hwh]
      exact scanMask_match hd1 hm0 (by omega) (by omega) (by omega) (by omega)
    have hchk : (scanMask (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
          (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) d0 s (k0 + 2 * s) false).testBit
          (k0 + 2 * s - 1) = true := by
      rw [hd2.1 (k0 + 2 * s - 1) (by omega) (by omega),
          show k0 + 2 * s - (k0 + 2 * s - 1) = 1 by omega,
          show k0 + 2 * s - 1 = 2 * ((k0 - 1) / 2 + s) by omega]
      exact hX ((k0 - 1) / 2 + s)
    cases ha : zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)) with
    | false =>
      rw [ha] at hd1 hd2 hchk
      rw [hchk] at hbranch0
      simp only [↓reduceIte] at hbranch0
      exact oddTreeDead_sound hk0 hodd hX hw fuel (s + 1) _ _ (s - 1) (by omega) (by omega)
        (by rwa [show k0 + 2 * (s + 1) - 3 = k0 + 2 * s - 1 by omega])
        (by rwa [show k0 + 2 * (s + 1) - 2 = k0 + 2 * s by omega, show s + 1 - 1 = s by omega])
        hbranch0
    | true =>
      rw [ha] at hd1 hd2 hchk
      rw [hchk] at hbranch1
      simp only [↓reduceIte] at hbranch1
      exact oddTreeDead_sound hk0 hodd hX hw fuel (s + 1) _ _ (s - 1) (by omega) (by omega)
        (by rwa [show k0 + 2 * (s + 1) - 3 = k0 + 2 * s - 1 by omega])
        (by rwa [show k0 + 2 * (s + 1) - 2 = k0 + 2 * s by omega, show s + 1 - 1 = s by omega])
        hbranch1

private theorem oddInitDead_sound {L : Nat → Bool} {k0 fuel : Nat} (hk0 : 3 ≤ k0)
    (hodd : k0 % 2 = 1) (hX : InX L) (hw : ∀ t, zrow L t (k0 + t) = false) :
    ∀ rem c dm1 d0, 2 ≤ c → c + rem = k0 →
      DiagMatch L (c - 2) 0 dm1 → DiagMatch L (c - 1) 0 d0 →
      oddInitDead k0 fuel rem c dm1 d0 = true → False
  | 0, c, dm1, d0, hc, hsum, hm1, hm0, hdead => by
    have hck : c = k0 := by omega
    subst c
    unfold oddInitDead at hdead
    dsimp only at hdead
    have hwh : zrow L 0 (k0 - 0) = false := by rw [Nat.sub_zero]; simpa using hw 0
    have hdk : DiagMatch L k0 0 (scanMask d0 dm1 0 k0 false) := by
      rw [← hwh]
      exact scanMask_match hm0 hm1 (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
    have hchk : (scanMask d0 dm1 0 k0 false).testBit (k0 - 1) = true := by
      rw [hdk.1 (k0 - 1) (Nat.zero_le _) (by omega), show k0 - (k0 - 1) = 1 by omega,
          show k0 - 1 = 2 * ((k0 - 1) / 2) by omega]
      exact hX ((k0 - 1) / 2)
    rw [hchk] at hdead
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdead
    exact oddTreeDead_sound hk0 hodd hX hw fuel 1 d0 (scanMask d0 dm1 0 k0 false) 0
      (Nat.le_refl 1) (Nat.le_refl 0)
      (by rwa [show k0 + 2 * 1 - 3 = k0 - 1 by omega])
      (by rwa [show k0 + 2 * 1 - 2 = k0 by omega])
      hdead
  | rem + 1, c, dm1, d0, hc, hsum, hm1, hm0, hdead => by
    unfold oddInitDead at hdead
    dsimp only at hdead
    obtain ⟨hbranch0, hbranch1⟩ := ite_not_false_eq_true hdead
    have hdc : DiagMatch L c 0 (scanMask d0 dm1 0 c (zrow L 0 (c - 0))) :=
      scanMask_match hm0 hm1 (Nat.zero_le _) (Nat.zero_le _) hc (by omega)
    have hodd_ok : c % 2 = 1 →
        (scanMask d0 dm1 0 c (zrow L 0 (c - 0))).testBit (c - 1) = true := by
      intro ho
      rw [hdc.1 (c - 1) (Nat.zero_le _) (by omega), show c - (c - 1) = 1 by omega,
          show c - 1 = 2 * ((c - 1) / 2) by omega]
      exact hX ((c - 1) / 2)
    cases hv : zrow L 0 (c - 0) with
    | false =>
      rw [hv] at hdc hodd_ok
      have hrec : oddInitDead k0 fuel rem (c + 1) d0 (scanMask d0 dm1 0 c false) = true := by
        by_cases ho : c % 2 = 1
        · rw [hodd_ok ho] at hbranch0; simpa [ho] using hbranch0
        · simpa [ho] using hbranch0
      exact oddInitDead_sound hk0 hodd hX hw rem (c + 1) d0 (scanMask d0 dm1 0 c false)
        (by omega) (by omega)
        (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega]) hrec
    | true =>
      rw [hv] at hdc hodd_ok
      have hrec : oddInitDead k0 fuel rem (c + 1) d0 (scanMask d0 dm1 0 c true) = true := by
        by_cases ho : c % 2 = 1
        · rw [hodd_ok ho] at hbranch1; simpa [ho] using hbranch1
        · simpa [ho] using hbranch1
      exact oddInitDead_sound hk0 hodd hX hw rem (c + 1) d0 (scanMask d0 dm1 0 c true)
        (by omega) (by omega)
        (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega]) hrec

private theorem diagMatch_zero (L : Nat → Bool) : DiagMatch L 0 0 0 :=
  ⟨fun _ _ h => by omega, fun t _ => Nat.zero_testBit t⟩

private theorem diagMatch_one {L : Nat → Bool} (hX : InX L) : DiagMatch L 1 0 1 := by
  refine ⟨fun t _ ht => ?_, fun t hout => ?_⟩
  · have ht0 : t = 0 := by omega
    subst ht0
    have h0 := hX 0
    rw [Nat.mul_zero] at h0
    rw [h0]; rfl
  · rcases hout with hlt | hge
    · omega
    · cases t with
      | zero => omega
      | succ t => simp [Nat.testBit_succ]

/-- Soundness of `oddAllDead`: if `oddAllDead k0 fuel = true` for odd `k0 >= 3`,
then NO `InX L` row (even with arbitrary infinite west and no `golden` filter)
can hold the diagonal `k0 + t` permanently white. -/
theorem oddAllDead_sound {k0 fuel : Nat} (hk0 : 3 ≤ k0) (hodd : k0 % 2 = 1)
    (hdead : oddAllDead k0 fuel = true) :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (k0 + t) = false := by
  rintro ⟨L, hX, hw⟩
  exact oddInitDead_sound hk0 hodd hX hw (k0 - 2) 2 0 1 (Nat.le_refl 2) (by omega)
    (diagMatch_zero L) (diagMatch_one hX) hdead

private theorem oddGoldTreeDead_sound {L : Nat → Bool} {k0 : Nat} (hk0 : 3 ≤ k0)
    (hodd : k0 % 2 = 1) (hX : InX L) (hw : ∀ t, zrow L t (k0 + t) = false)
    (hgold : ∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false)) :
    ∀ fuel s dm1 d0 t1 prevF, 1 ≤ s → t1 ≤ s - 1 →
      DiagMatch L (k0 + 2 * s - 3) t1 dm1 →
      DiagMatch L (k0 + 2 * s - 2) (s - 1) d0 →
      (prevF = false → freeWord L ((k0 - 1) / 2 + s - 2) = false) →
      oddGoldTreeDead k0 fuel s dm1 d0 prevF = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [oddGoldTreeDead] at h
  | fuel + 1, s, dm1, d0, t1, prevF, hs, ht1, hm1, hm0, hpf, hdead => by
    unfold oddGoldTreeDead at hdead
    dsimp only at hdead
    obtain ⟨hbranch0, hbranch1⟩ := ite_not_false_eq_true hdead
    have hdm1 : DiagMatch L (k0 + 2 * s - 1 - 2) t1 dm1 := by
      rwa [show k0 + 2 * s - 1 - 2 = k0 + 2 * s - 3 by omega]
    have hdm0 : DiagMatch L (k0 + 2 * s - 1 - 1) (s - 1) d0 := by
      rwa [show k0 + 2 * s - 1 - 1 = k0 + 2 * s - 2 by omega]
    have hd1 : DiagMatch L (k0 + 2 * s - 1) (s - 1)
        (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) :=
      scanMask_match hdm0 hdm1 (Nat.le_refl _) ht1 (by omega) (by omega)
    have hwh : zrow L s (k0 + 2 * s - s) = false := by
      rw [show k0 + 2 * s - s = k0 + s by omega]; exact hw s
    have hd2 : DiagMatch L (k0 + 2 * s) s
        (scanMask (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
            (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) d0 s (k0 + 2 * s) false) := by
      rw [← hwh]
      exact scanMask_match hd1 hm0 (by omega) (by omega) (by omega) (by omega)
    have hfb : (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
          (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))).testBit (k0 + 2 * s - 2) =
        freeWord L ((k0 - 1) / 2 + s - 1) := by
      rw [hd1.1 (k0 + 2 * s - 2) (by omega) (by omega),
          show k0 + 2 * s - 1 - (k0 + 2 * s - 2) = 1 by omega,
          show k0 + 2 * s - 2 = 2 * ((k0 - 1) / 2 + s - 1) + 1 by omega]
      rfl
    have hno00 : ¬ (prevF = false ∧
        (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
          (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))).testBit (k0 + 2 * s - 2) = false) := by
      rintro ⟨hp, hf⟩
      rw [hfb] at hf
      have h0 := hpf hp
      have hg := hgold ((k0 - 1) / 2 + s - 2)
      rw [show (k0 - 1) / 2 + s - 2 + 1 = (k0 - 1) / 2 + s - 1 by omega] at hg
      exact hg ⟨h0, hf⟩
    have hchk : (scanMask (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
          (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))) d0 s (k0 + 2 * s) false).testBit
          (k0 + 2 * s - 1) = true := by
      rw [hd2.1 (k0 + 2 * s - 1) (by omega) (by omega),
          show k0 + 2 * s - (k0 + 2 * s - 1) = 1 by omega,
          show k0 + 2 * s - 1 = 2 * ((k0 - 1) / 2 + s) by omega]
      exact hX ((k0 - 1) / 2 + s)
    have hpf' : ∀ b, b = (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1)
          (zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)))).testBit (k0 + 2 * s - 2) →
        b = false → freeWord L ((k0 - 1) / 2 + (s + 1) - 2) = false := by
      intro b hb hbf
      rw [show (k0 - 1) / 2 + (s + 1) - 2 = (k0 - 1) / 2 + s - 1 by omega, ← hfb, ← hb]
      exact hbf
    have h_sub : k0 + 2 * s - 1 - 1 = k0 + 2 * s - 2 := by omega
    cases ha : zrow L (s - 1) (k0 + 2 * s - 1 - (s - 1)) with
    | false =>
      rw [ha] at hd1 hd2 hfb hno00 hchk hpf'
      have hpr : ((!prevF) && !(scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) false).testBit
          (k0 + 2 * s - 2)) = false := by
        cases prevF <;> cases h1 : (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) false).testBit
          (k0 + 2 * s - 2) <;> simp_all
      rw [h_sub, hpr] at hbranch0
      simp only [Bool.false_eq_true, ↓reduceIte, hchk] at hbranch0
      exact oddGoldTreeDead_sound hk0 hodd hX hw hgold fuel (s + 1) _ _ (s - 1) _ (by omega)
        (by omega) (by rwa [show k0 + 2 * (s + 1) - 3 = k0 + 2 * s - 1 by omega])
        (by rwa [show k0 + 2 * (s + 1) - 2 = k0 + 2 * s by omega, show s + 1 - 1 = s by omega])
        (hpf' _ rfl) hbranch0
    | true =>
      rw [ha] at hd1 hd2 hfb hno00 hchk hpf'
      have hpr : ((!prevF) && !(scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) true).testBit
          (k0 + 2 * s - 2)) = false := by
        cases prevF <;> cases h1 : (scanMask d0 dm1 (s - 1) (k0 + 2 * s - 1) true).testBit
          (k0 + 2 * s - 2) <;> simp_all
      rw [h_sub, hpr] at hbranch1
      simp only [Bool.false_eq_true, ↓reduceIte, hchk] at hbranch1
      exact oddGoldTreeDead_sound hk0 hodd hX hw hgold fuel (s + 1) _ _ (s - 1) _ (by omega)
        (by omega) (by rwa [show k0 + 2 * (s + 1) - 3 = k0 + 2 * s - 1 by omega])
        (by rwa [show k0 + 2 * (s + 1) - 2 = k0 + 2 * s by omega, show s + 1 - 1 = s by omega])
        (hpf' _ rfl) hbranch1

private theorem oddGoldInitDead_sound {L : Nat → Bool} {k0 fuel : Nat} (hk0 : 3 ≤ k0)
    (hodd : k0 % 2 = 1) (hX : InX L) (hw : ∀ t, zrow L t (k0 + t) = false)
    (hgold : ∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false)) :
    ∀ rem c dm1 d0 prevF, 2 ≤ c → c + rem = k0 →
      DiagMatch L (c - 2) 0 dm1 → DiagMatch L (c - 1) 0 d0 →
      (prevF = false → 3 ≤ c ∧ freeWord L ((c - 1) / 2 - 1) = false) →
      oddGoldInitDead k0 fuel rem c dm1 d0 prevF = true → False
  | 0, c, dm1, d0, prevF, hc, hsum, hm1, hm0, hpf, hdead => by
    have hck : c = k0 := by omega
    subst c
    unfold oddGoldInitDead at hdead
    dsimp only at hdead
    have hwh : zrow L 0 (k0 - 0) = false := by rw [Nat.sub_zero]; simpa using hw 0
    have hdk : DiagMatch L k0 0 (scanMask d0 dm1 0 k0 false) := by
      rw [← hwh]
      exact scanMask_match hm0 hm1 (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
    have hchk : (scanMask d0 dm1 0 k0 false).testBit (k0 - 1) = true := by
      rw [hdk.1 (k0 - 1) (Nat.zero_le _) (by omega), show k0 - (k0 - 1) = 1 by omega,
          show k0 - 1 = 2 * ((k0 - 1) / 2) by omega]
      exact hX ((k0 - 1) / 2)
    rw [hchk] at hdead
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdead
    exact oddGoldTreeDead_sound hk0 hodd hX hw hgold fuel 1 d0 (scanMask d0 dm1 0 k0 false) 0 prevF
      (Nat.le_refl 1) (Nat.le_refl 0)
      (by rwa [show k0 + 2 * 1 - 3 = k0 - 1 by omega])
      (by rwa [show k0 + 2 * 1 - 2 = k0 by omega])
      (fun hp => by
        have h := (hpf hp).2
        rwa [show (k0 - 1) / 2 + 1 - 2 = (k0 - 1) / 2 - 1 by omega])
      hdead
  | rem + 1, c, dm1, d0, prevF, hc, hsum, hm1, hm0, hpf, hdead => by
    unfold oddGoldInitDead at hdead
    dsimp only at hdead
    obtain ⟨hbranch0, hbranch1⟩ := ite_not_false_eq_true hdead
    have hdc : DiagMatch L c 0 (scanMask d0 dm1 0 c (zrow L 0 (c - 0))) :=
      scanMask_match hm0 hm1 (Nat.zero_le _) (Nat.zero_le _) hc (by omega)
    by_cases ho : c % 2 = 1
    · have hchk : (scanMask d0 dm1 0 c (zrow L 0 (c - 0))).testBit (c - 1) = true := by
        rw [hdc.1 (c - 1) (Nat.zero_le _) (by omega), show c - (c - 1) = 1 by omega,
            show c - 1 = 2 * ((c - 1) / 2) by omega]
        exact hX ((c - 1) / 2)
      have hpf' : prevF = false → 3 ≤ c + 1 ∧ freeWord L (c / 2 - 1) = false := fun hp => by
        obtain ⟨h3, hf⟩ := hpf hp
        exact ⟨by omega, by rwa [show c / 2 = (c - 1) / 2 by omega]⟩
      cases hv : zrow L 0 (c - 0) with
      | false =>
        rw [hv] at hdc hchk
        simp only [ho, ↓reduceIte, hchk, Bool.not_true, Bool.false_eq_true] at hbranch0
        exact oddGoldInitDead_sound hk0 hodd hX hw hgold rem (c + 1) d0 _ prevF
          (by omega) (by omega)
          (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega])
          (by simpa [show c + 1 - 1 = c by omega] using hpf') hbranch0
      | true =>
        rw [hv] at hdc hchk
        simp only [ho, ↓reduceIte, hchk, Bool.not_true, Bool.false_eq_true] at hbranch1
        exact oddGoldInitDead_sound hk0 hodd hX hw hgold rem (c + 1) d0 _ prevF
          (by omega) (by omega)
          (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega])
          (by simpa [show c + 1 - 1 = c by omega] using hpf') hbranch1
    · have hfb : (scanMask d0 dm1 0 c (zrow L 0 (c - 0))).testBit (c - 1) =
          freeWord L (c / 2 - 1) := by
        rw [hdc.1 (c - 1) (Nat.zero_le _) (by omega), show c - (c - 1) = 1 by omega,
            show c - 1 = 2 * (c / 2 - 1) + 1 by omega]
        rfl
      have hno00 : ¬ (prevF = false ∧
          (scanMask d0 dm1 0 c (zrow L 0 (c - 0))).testBit (c - 1) = false) := by
        rintro ⟨hp, hf⟩
        obtain ⟨h3, h0⟩ := hpf hp
        rw [hfb] at hf
        have hg := hgold ((c - 1) / 2 - 1)
        rw [show (c - 1) / 2 - 1 + 1 = c / 2 - 1 by omega] at hg
        exact hg ⟨h0, hf⟩
      cases hv : zrow L 0 (c - 0) with
      | false =>
        rw [hv] at hdc hfb hno00
        have hpr : ((!prevF) && !(scanMask d0 dm1 0 c false).testBit (c - 1)) = false := by
          cases prevF <;> cases h1 : (scanMask d0 dm1 0 c false).testBit (c - 1) <;> simp_all
        simp only [ho, ↓reduceIte, hpr, Bool.false_eq_true] at hbranch0
        exact oddGoldInitDead_sound hk0 hodd hX hw hgold rem (c + 1) d0 _ _
          (by omega) (by omega)
          (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega])
          (fun hf => ⟨by omega, by rw [show c + 1 - 1 = c by omega, ← hfb]; exact hf⟩) hbranch0
      | true =>
        rw [hv] at hdc hfb hno00
        have hpr : ((!prevF) && !(scanMask d0 dm1 0 c true).testBit (c - 1)) = false := by
          cases prevF <;> cases h1 : (scanMask d0 dm1 0 c true).testBit (c - 1) <;> simp_all
        simp only [ho, ↓reduceIte, hpr, Bool.false_eq_true] at hbranch1
        exact oddGoldInitDead_sound hk0 hodd hX hw hgold rem (c + 1) d0 _ _
          (by omega) (by omega)
          (by rwa [show c + 1 - 2 = c - 1 by omega]) (by rwa [show c + 1 - 1 = c by omega])
          (fun hf => ⟨by omega, by rw [show c + 1 - 1 = c by omega, ← hfb]; exact hf⟩) hbranch1

/-- Soundness of `oddGoldAllDead`: if `oddGoldAllDead k0 fuel = true`, then NO
`InX L` row avoiding `00` in `freeWord` can hold diagonal `k0 + t` permanently
white (even with arbitrary infinite west). -/
theorem oddGoldAllDead_sound {k0 fuel : Nat} (hk0 : 3 ≤ k0) (hodd : k0 % 2 = 1)
    (hdead : oddGoldAllDead k0 fuel = true) :
    ¬ ∃ L : Nat → Bool, InX L ∧ (∀ t, zrow L t (k0 + t) = false) ∧
      (∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false)) := by
  rintro ⟨L, hX, hw, hgold⟩
  exact oddGoldInitDead_sound hk0 hodd hX hw hgold (k0 - 2) 2 0 1 true (Nat.le_refl 2) (by omega)
    (diagMatch_zero L) (diagMatch_one hX) (fun h => Bool.noConfusion h) hdead

/-- At odd separation `k0 = 1`, no `InX L` row can have `zrow L t (1 + t) = false`. -/
theorem odd_white_k1_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (1 + t) = false := by
  rintro ⟨L, hX, hw⟩
  have h0 := hX 0
  have h1 := hw 0
  rw [Nat.mul_zero] at h0
  rw [Nat.add_zero] at h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- At odd separation `k0 = 3`, NO `InX L` row exists (even with arbitrary
infinite west and no `golden` condition; every path dies by tick `6`). -/
theorem odd_white_k3_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (3 + t) = false :=
  oddAllDead_sound (by decide) (by decide) (by decide +kernel : oddAllDead 3 2 = true)

/-- At odd separation `k0 = 5`, NO `InX L` row exists (every infinite west dies
by `s <= 29`, tick `64`). -/
theorem odd_white_k5_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (5 + t) = false :=
  oddAllDead_sound (by decide) (by decide) (by decide +kernel : oddAllDead 5 30 = true)

/-- At odd separation `k0 = 7`, NO `InX L` row exists (every infinite west dies
by `s <= 27`, tick `62`). -/
theorem odd_white_k7_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (7 + t) = false :=
  oddAllDead_sound (by decide) (by decide) (by decide +kernel : oddAllDead 7 28 = true)

/-- At odd separation `k0 = 9`, NO `InX L` row exists (every infinite west dies
by `s <= 25`, tick `60`). -/
theorem odd_white_k9_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (9 + t) = false :=
  oddAllDead_sound (by decide) (by decide) (by decide +kernel : oddAllDead 9 26 = true)

/-- At odd separation `k0 = 11`, NO `InX L` row exists (every infinite west dies
by `s <= 23`, tick `58`). -/
theorem odd_white_k11_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (11 + t) = false :=
  oddAllDead_sound (by decide) (by decide) (by decide +kernel : oddAllDead 11 24 = true)

/-- Under `InX + golden`, NO row with odd white diagonal `k0 = 13` survives
(arbitrary infinite west; all branches die by `s <= 7`). -/
theorem odd_white_golden_k13_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ (∀ t, zrow L t (13 + t) = false) ∧
      (∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false)) :=
  oddGoldAllDead_sound (by decide) (by decide) (by decide +kernel : oddGoldAllDead 13 8 = true)

/-- Under `InX + golden`, NO row with odd white diagonal `k0 = 15` survives
(arbitrary infinite west; all branches die by `s <= 8`). -/
theorem odd_white_golden_k15_impossible :
    ¬ ∃ L : Nat → Bool, InX L ∧ (∀ t, zrow L t (15 + t) = false) ∧
      (∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false)) :=
  oddGoldAllDead_sound (by decide) (by decide) (by decide +kernel : oddGoldAllDead 15 9 = true)

/-- Hypothesis: no `InX L` row (even infinite on the west) can have an
odd-separation permanent white diagonal `zrow L t (2*q + 1 + t) = false`. -/
def OddWhiteImpossible : Prop :=
  ∀ q : Nat, ¬ ∃ L : Nat → Bool, InX L ∧ ∀ t, zrow L t (2 * q + 1 + t) = false

/-- Hypothesis: no `InX L` row avoiding `00` in `freeWord` can have an
odd-separation permanent white diagonal `zrow L t (2*q + 1 + t) = false`. -/
def OddWhiteGoldenImpossible : Prop :=
  ∀ q : Nat, ¬ ∃ L : Nat → Bool, InX L ∧ (∀ t, zrow L t (2 * q + 1 + t) = false) ∧
    (∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false))

private theorem E_two_white {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : ∀ t, 2 ≤ t → E L m 2 t = false := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show s + 2 = (s + 1) + 1 by omega, E_entry L m 0 (s + 1) (by omega),
      E_zero hm hedge hfin, E_one hm hedge hfin]
  rfl

private theorem E_seven_white {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : ∀ t, 10 ≤ t → E L m 7 t = false := by
  have h1 := E_one hm hedge hfin
  have h2 := E_two_white hm hedge hfin
  have h3_flip : ∀ t, 2 ≤ t → E L m 3 (t + 1) = !E L m 3 t := by
    intro t ht
    have h1t : E L m 1 t = true := by
      have e := h1 (t - 1); rwa [show t - 1 + 1 = t by omega] at e
    rw [E_entry L m 1 t (by omega), h1t, h2 t ht]
    cases E L m 3 t <;> rfl
  have h4_step : ∀ t, 3 ≤ t → E L m 4 (t + 1) = (E L m 3 t || E L m 4 t) := by
    intro t ht
    rw [E_entry L m 2 t (by omega), h2 t (by omega)]; simp
  have h4_black : ∀ t, 5 ≤ t → E L m 4 t = true := by
    have hit4 : E L m 4 5 = true := by
      rw [h4_step 4 (by omega), h4_step 3 (by omega), h3_flip 3 (by omega)]
      cases E L m 3 3 <;> cases E L m 4 3 <;> rfl
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = 5 + n := ⟨t - 5, by omega⟩
    clear ht
    induction n with
    | zero => exact hit4
    | succ n ih =>
      rw [show 5 + (n + 1) = (5 + n) + 1 by omega, h4_step (5 + n) (by omega), ih]; simp
  have h5_eq_h3 : ∀ t, 6 ≤ t → E L m 5 t = E L m 3 t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [E_entry L m 3 s (by omega), h4_black s (by omega), h3_flip s (by omega)]
    cases E L m 3 s <;> rfl
  have h6_step : ∀ t, 6 ≤ t → E L m 6 (t + 1) = !(E L m 5 t || E L m 6 t) := by
    intro t ht
    rw [E_entry L m 4 t (by omega), h4_black t (by omega)]
    cases E L m 5 t <;> cases E L m 6 t <;> rfl
  have h6_eq_h5 : ∀ t, 8 ≤ t → E L m 6 t = E L m 5 t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [show s + 2 = (s + 1) + 1 by omega, h6_step (s + 1) (by omega), h6_step s (by omega),
        h5_eq_h3 (s + 1) (by omega), h5_eq_h3 s (by omega), h5_eq_h3 (s + 2) (by omega),
        h3_flip (s + 1) (by omega), h3_flip s (by omega)]
    cases E L m 3 s <;> cases E L m 6 s <;> rfl
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show s + 2 = (s + 1) + 1 by omega, E_entry L m 5 (s + 1) (by omega),
      h6_eq_h5 (s + 1) (by omega), E_entry L m 5 s (by omega),
      h6_eq_h5 s (by omega), h5_eq_h3 (s + 1) (by omega),
      h5_eq_h3 s (by omega), h3_flip s (by omega)]
  cases E L m 3 s <;> cases E L m 7 s <;> rfl

/-- `OddWhiteImpossible` implies `Q01` directly (without `golden` or the east):
every finite `zrow` start forms permanent white wheels `w = 2` and `w = 7`, one
of which has odd separation from the centre. -/
theorem Q01_of_odd_white_impossible (hO : OddWhiteImpossible) : Q01 := by
  intro L hfin hX
  obtain ⟨W, hW⟩ := hfin
  obtain ⟨m, hm, hedge, hz⟩ := last_black (show L 1 = true from hX 0) W hW
  let L' := zrow L 10
  have hX' : InX L' := fun k => by
    dsimp [L']; rw [← zrow_shift, show 10 + 2 * k = 2 * (5 + k) by omega]; exact hX (5 + k)
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · let q := (m + 10 - 7 - 1) / 2
    have hq : 2 * q + 1 = m + 10 - 7 := by dsimp [q]; omega
    refine hO q ⟨L', hX', fun t => ?_⟩
    dsimp [L']
    rw [← zrow_shift, hq, show m + 10 - 7 + t = m + (10 + t) - 7 by omega]
    exact E_seven_white hm hedge hz (10 + t) (by omega)
  · let q := (m + 10 - 2 - 1) / 2
    have hq : 2 * q + 1 = m + 10 - 2 := by dsimp [q]; omega
    refine hO q ⟨L', hX', fun t => ?_⟩
    dsimp [L']
    rw [← zrow_shift, hq, show m + 10 - 2 + t = m + (10 + t) - 2 by omega]
    exact E_two_white hm hedge hz (10 + t) (by omega)

/-- `OddWhiteImpossible` excludes eventual period 2 of the single seed. -/
theorem not_eventually_period_two_of_odd_white_impossible (hO : OddWhiteImpossible) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  Rule30PeriodTwoCoupled.no_eventual_period_two_of_CQ01
    (Rule30PeriodTwoCoupled.CQ01_of_Q01 (Q01_of_odd_white_impossible hO))

/-- `OddWhiteGoldenImpossible` excludes eventual period 2 of the single seed. -/
theorem not_eventually_period_two_of_odd_white_golden (hOG : OddWhiteGoldenImpossible) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hper⟩
  obtain ⟨T, hT⟩ := normalize hper
  let m := T + 10
  have halt : ∀ k, cell (m + 2 * k) 0 = true ∧ cell (m + 2 * k + 1) 0 = false := by
    intro k
    have h := hT (k + 5)
    rwa [show T + 2 * (k + 5) = m + 2 * k by dsimp [m]; omega] at h
  have hL : ∀ t k, 1 ≤ k → zrow (leftRow m) t k = cell (m + t) (-(k : Int)) :=
    left_half_is_zbl (T := m) (fun t ht => by
      obtain ⟨s, rfl⟩ : ∃ s, t = m + s := ⟨t - m, by omega⟩
      exact effective_white halt s)
  have hedge : leftRow m m = true := by simpa [leftRow] using cell_left_edge m
  have hfin : ∀ k, m < k → leftRow m k = false := leftRow_fin m
  have hInX : InX (leftRow m) := fun k => by
    rw [hL (2 * k) 1 (Nat.le_refl 1)]; exact m1_even halt k
  let L' := zrow (leftRow m) 10
  have hInX' : InX L' := fun k => by
    dsimp [L']; rw [← zrow_shift, show 10 + 2 * k = 2 * (5 + k) by omega]; exact hInX (5 + k)
  have hgold' : ∀ r, ¬ (freeWord L' r = false ∧ freeWord L' (r + 1) = false) := by
    intro r ⟨h0, h1⟩
    have e0 : freeWord L' r = cell (m + 2 * (5 + r) + 1) (-1) := by
      dsimp [freeWord, L']
      rw [← zrow_shift, show 10 + (2 * r + 1) = 2 * (5 + r) + 1 by omega, hL _ 1 (Nat.le_refl 1)]
      rfl
    have e1 : freeWord L' (r + 1) = cell (m + 2 * (5 + r + 1) + 1) (-1) := by
      dsimp [freeWord, L']
      rw [← zrow_shift, show 10 + (2 * (r + 1) + 1) = 2 * (5 + r + 1) + 1 by omega,
          hL _ 1 (Nat.le_refl 1)]
      rfl
    rw [e0] at h0; rw [e1] at h1
    have hg := golden halt (5 + r) h0
    rw [show m + 2 * (5 + r) + 3 = m + 2 * (5 + r + 1) + 1 by omega] at hg
    rw [hg] at h1
    exact Bool.noConfusion h1
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · let q := (m + 10 - 7 - 1) / 2
    have hq : 2 * q + 1 = m + 10 - 7 := by dsimp [q, m]; omega
    refine hOG q ⟨L', hInX', fun t => ?_, hgold'⟩
    dsimp [L']
    rw [← zrow_shift, hq, show m + 10 - 7 + t = m + (10 + t) - 7 by dsimp [m]; omega]
    exact E_seven_white (by dsimp [m]; omega) hedge hfin (10 + t) (by omega)
  · let q := (m + 10 - 2 - 1) / 2
    have hq : 2 * q + 1 = m + 10 - 2 := by dsimp [q, m]; omega
    refine hOG q ⟨L', hInX', fun t => ?_, hgold'⟩
    dsimp [L']
    rw [← zrow_shift, hq, show m + 10 - 2 + t = m + (10 + t) - 2 by dsimp [m]; omega]
    exact E_two_white (by dsimp [m]; omega) hedge hfin (10 + t) (by omega)

/-! ## 3. Two-white-wheel doubling collisions and periodic-driver reductions -/

private def shiftSeed (L : Nat → Bool) (m T0 : Nat) (p : Int) : Bool :=
  if 0 ≤ p ∧ p ≤ (m + T0 : Nat) then zrow L T0 (m + T0 - p.toNat) else false

private theorem shiftSeed_neg (L : Nat → Bool) (m T0 : Nat) {p : Int} (hp : p < 0) :
    shiftSeed L m T0 p = false := by
  unfold shiftSeed
  simp only [show ¬(0 ≤ p ∧ p ≤ (m + T0 : Nat)) by omega, ↓reduceIte]

private theorem shiftSeed_zero {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (T0 : Nat) :
    shiftSeed L m T0 0 = true := by
  unfold shiftSeed
  split
  · rw [Int.toNat_zero, Nat.sub_zero]; exact (zrow_edge hm hedge hfin T0).1
  · omega

private theorem shiftSeed_Ld_eq_E {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (T0 : Nat) :
    ∀ s j, j ≤ m + T0 → Ld (shiftSeed L m T0) 0 j s = E L m j (T0 + s) := by
  intro s
  induction s with
  | zero =>
    intro j hj
    have hp : (0 : Int) - ((0 : Nat) : Int) + (j : Int) = (j : Int) := by omega
    simp only [Ld, evol, hp, shiftSeed, E, Nat.add_zero, Int.toNat_natCast]
    split
    · rfl
    · omega
  | succ s ih =>
    intro j hj
    have hwhite : ∀ p : Int, p < 0 → shiftSeed L m T0 p = false :=
      fun _ hp => shiftSeed_neg L m T0 hp
    match j with
    | 0 =>
      rw [Ld_zero_succ hwhite, ih 0 (by omega), E_zero hm hedge hfin, E_zero hm hedge hfin]
    | 1 =>
      rw [Ld_one_succ hwhite, ih 0 (by omega), E_zero hm hedge hfin, Bool.true_or,
          show T0 + (s + 1) = (T0 + s) + 1 by omega, E_one hm hedge hfin]
    | j + 2 =>
      rw [Ld_step, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) hj,
          show T0 + (s + 1) = (T0 + s) + 1 by omega]
      exact (E_entry L m j (T0 + s) (by omega)).symm

/-- Backward wheel reconstruction west of ANY permanent white wheel `w` inside
`E L m`: every wheel `w - g` (`g <= w`) equals `backCol a g`, where
`a s = E L m (w - 1) (T + s)` is the adjacent western wheel. -/
theorem backCol_eq_E_west {L : Nat → Bool} {m w T : Nat} (hwm : w ≤ m + T)
    (hwhite : ∀ t, T ≤ t → E L m w t = false) :
    ∀ g, g ≤ w → ∀ s, E L m (w - g) (T + s) = backCol (fun t => E L m (w - 1) (T + t)) g s := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hgw s
    rcases g with _ | _ | g
    · simpa [backCol] using hwhite (T + s) (by omega)
    · rfl
    · have hstep := E_entry L m (w - (g + 2)) (T + s) (by omega)
      rw [show w - (g + 2) + 2 = w - g by omega,
          show w - (g + 2) + 1 = w - (g + 1) by omega,
          show T + s + 1 = T + (s + 1) by omega] at hstep
      have hcancel : E L m (w - (g + 2)) (T + s) =
          xor (E L m (w - g) (T + (s + 1)))
            (E L m (w - (g + 1)) (T + s) || E L m (w - g) (T + s)) := by
        rw [hstep]
        cases E L m (w - (g + 2)) (T + s) <;>
          cases (E L m (w - (g + 1)) (T + s) || E L m (w - g) (T + s)) <;> rfl
      rw [hcancel, ih g (by omega) (by omega) (s + 1), ih (g + 1) (by omega) (by omega) s,
          ih g (by omega) (by omega) s]
      rfl

/-- Two-white-wheel doubling FSR law: whenever two permanent white wheels
`w1 < w2` separated by an odd gap `2*r + 1` coexist from `T` in `E L m`, the
adjacent western wheel `a s = E L m (w2 - 1) (T + s)` obeys the `r`-bit
feedback shift register `a (s + r) = (backPolys r).2 (win a r s)` for all `s`.
In particular, at the first doubling gap `g = 5` (`r = 2`), `a` has period `2`. -/
theorem two_white_wheels_fsr {L : Nat → Bool} {m w2 T r : Nat}
    (hwm : w2 ≤ m + T) (hr : 2 * r + 1 ≤ w2)
    (hw2 : ∀ t, T ≤ t → E L m w2 t = false)
    (hw1 : ∀ t, T ≤ t → E L m (w2 - (2 * r + 1)) t = false) :
    let a := fun s => E L m (w2 - 1) (T + s)
    (∀ s, a (s + r) = (backPolys r).2 (win a r s)) ∧
    (r = 2 → ∀ s, a (s + 2) = a s) := by
  let a := fun s => E L m (w2 - 1) (T + s)
  have hb : ∀ s, backCol a (2 * r + 1) s = false := fun s => by
    rw [← backCol_eq_E_west hwm hw2 (2 * r + 1) hr s]
    exact hw1 (T + s) (by omega)
  refine ⟨fun s => ?_, fun hr2 s => ?_⟩
  · have hspec := (backPolys_spec r).2.2.2 a s
    rw [hb s] at hspec
    change a (s + r) = (backPolys r).2 (win a r s)
    cases ha : a (s + r) <;> cases hp : (backPolys r).2 (win a r s) <;> simp [ha, hp] at hspec ⊢
  · subst hr2
    have h5 := (backCol_explicit_two_to_five a s).2.2.2
    rw [hb s] at h5
    change a (s + 2) = a s
    cases ha : a s <;> cases ha2 : a (s + 2) <;> simp [ha, ha2] at h5 ⊢

private theorem sp_A0_28_white :
    ∀ t, t < 16 → Sp A0 28 t = false := by
  decide +kernel

/-- Wheel `28` of every nonzero finite `zrow` start is permanently white from
tick `160,532` onward (via `forced_front_low_left_side` and `A0`). -/
theorem E_28_white {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : ∀ t, 160532 ≤ t → E L m 28 t = false := by
  obtain ⟨s, hs, hstrip⟩ := forced_front_low_left_side (x := shiftSeed L m 53207) (lo := 0)
    (fun _ hp => shiftSeed_neg L m 53207 hp) (shiftSeed_zero hm hedge hfin 53207)
  intro t ht
  have hst := hstrip 28 (by decide) (t - 53207 - s) (by omega)
  rw [shiftSeed_Ld_eq_E hm hedge hfin 53207 _ 28 (by omega),
      show 53207 + (t - 53207 - s + s) = t by omega] at hst
  rw [hst]
  have hper : ∀ k, Sp A0 28 (k + 16) = Sp A0 28 k := fun k => by
    unfold Sp
    have hmul : ∀ n, Rule30UniversalLeftSide.rowAt 87867 A0 (n + 16) =
        Rule30UniversalLeftSide.rowAt 87867 A0 n := by
      intro n
      induction n with
      | zero => exact A0_return
      | succ n ih =>
        show Rule30UniversalLeftSide.stepK 87867 (Rule30UniversalLeftSide.rowAt 87867 A0 (n + 16)) =
          Rule30UniversalLeftSide.stepK 87867 (Rule30UniversalLeftSide.rowAt 87867 A0 n)
        rw [ih]
    rw [hmul k]
  have hmod : ∀ n, Sp A0 28 n = Sp A0 28 (n % 16) := by
    intro n
    have hdiv : n = n % 16 + 16 * (n / 16) := by omega
    conv => lhs; rw [hdiv]
    generalize n / 16 = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  rw [hmod]
  exact sp_A0_28_white _ (Nat.mod_lt _ (by decide))

/-- Excluding eventually `2^e`-periodic drivers immediately west of an
even-separation permanent white diagonal implies `Q01` directly (and hence
excludes eventual period 2). -/
theorem Q01_of_no_periodic_white_driver
    (hNP : ∀ q, 1 ≤ q → ∀ L : Nat → Bool, InX L →
      (∀ t, zrow L t (2 * q + t) = false) →
      ¬ ∃ e T, ∀ s, T ≤ s → zrow L (s + 2 ^ e) (2 * q + (s + 2 ^ e) + 1) =
        zrow L s (2 * q + s + 1)) : Q01 := by
  intro L hfin hX
  obtain ⟨W, hW⟩ := hfin
  obtain ⟨m, hm, hedge, hz⟩ := last_black (show L 1 = true from hX 0) W hW
  let L' := zrow L 10
  have hX' : InX L' := fun k => by
    dsimp [L']; rw [← zrow_shift, show 10 + 2 * k = 2 * (5 + k) by omega]; exact hX (5 + k)
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · let q := (m + 10 - 2) / 2
    have hq2 : 2 * q = m + 10 - 2 := by dsimp [q]; omega
    refine hNP q (by dsimp [q]; omega) L' hX' (fun t => ?_) ⟨0, 0, fun s _ => ?_⟩
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 10 - 2 + t = m + (10 + t) - 2 by omega]
      exact E_two_white hm hedge hz (10 + t) (by omega)
    · dsimp [L']
      rw [← zrow_shift, ← zrow_shift, hq2,
          show m + 10 - 2 + (s + 2 ^ 0) + 1 = m + (10 + (s + 1)) - 1 by omega,
          show m + 10 - 2 + s + 1 = m + (10 + s) - 1 by omega]
      have a1 : E L m 1 (10 + (s + 1)) = true := by
        rw [show 10 + (s + 1) = (9 + (s + 1)) + 1 by omega]; exact E_one hm hedge hz _
      have a2 : E L m 1 (10 + s) = true := by
        rw [show 10 + s = (9 + s) + 1 by omega]; exact E_one hm hedge hz _
      exact a1.trans a2.symm
  · let q := (m + 10 - 7) / 2
    have hq2 : 2 * q = m + 10 - 7 := by dsimp [q]; omega
    have hw7 : ∀ t, 10 ≤ t → E L m 7 t = false := E_seven_white hm hedge hz
    have hw2 : ∀ t, 10 ≤ t → E L m 2 t = false := fun t ht => E_two_white hm hedge hz t (by omega)
    have hper6 : ∀ s, E L m 6 (10 + (s + 2)) = E L m 6 (10 + s) :=
      (two_white_wheels_fsr (m := m) (w2 := 7) (T := 10) (r := 2) (by omega) (by decide)
        hw7 hw2).2 rfl
    refine hNP q (by dsimp [q]; omega) L' hX' (fun t => ?_) ⟨1, 0, fun s _ => ?_⟩
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 10 - 7 + t = m + (10 + t) - 7 by omega]
      exact hw7 (10 + t) (by omega)
    · dsimp [L']
      rw [← zrow_shift, ← zrow_shift, hq2,
          show m + 10 - 7 + (s + 2 ^ 1) + 1 = m + (10 + (s + 2)) - 6 by omega,
          show m + 10 - 7 + s + 1 = m + (10 + s) - 6 by omega]
      exact hper6 s

/-- Excluding TWO coexisting permanent white diagonals (one at even separation
`2*q` and a second `g >= 1` diagonals west) inside `InX` implies `Q01` directly
(using `(w = 2, w = 7, g = 5)` for odd `m` and `(w = 7, w = 28, g = 21)` for
even `m`). -/
theorem Q01_of_no_two_white_wheels
    (hNT : ∀ q g, 1 ≤ q → 1 ≤ g → ¬ ∃ L : Nat → Bool, InX L ∧
      (∀ t, zrow L t (2 * q + t) = false) ∧
      (∀ t, zrow L t (2 * q + g + t) = false)) : Q01 := by
  intro L hfin hX
  obtain ⟨W, hW⟩ := hfin
  obtain ⟨m, hm, hedge, hz⟩ := last_black (show L 1 = true from hX 0) W hW
  let L' := zrow L 160532
  have hX' : InX L' := fun k => by
    dsimp [L']
    rw [← zrow_shift, show 160532 + 2 * k = 2 * (80266 + k) by omega]
    exact hX (80266 + k)
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · let q := (m + 160532 - 28) / 2
    have hq2 : 2 * q = m + 160532 - 28 := by dsimp [q]; omega
    refine hNT q 21 (by dsimp [q]; omega) (by decide) ⟨L', hX', fun t => ?_, fun t => ?_⟩
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 160532 - 28 + t = m + (160532 + t) - 28 by omega]
      exact E_28_white hm hedge hz (160532 + t) (by omega)
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 160532 - 28 + 21 + t = m + (160532 + t) - 7 by omega]
      exact E_seven_white hm hedge hz (160532 + t) (by omega)
  · let q := (m + 160532 - 7) / 2
    have hq2 : 2 * q = m + 160532 - 7 := by dsimp [q]; omega
    refine hNT q 5 (by dsimp [q]; omega) (by decide) ⟨L', hX', fun t => ?_, fun t => ?_⟩
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 160532 - 7 + t = m + (160532 + t) - 7 by omega]
      exact E_seven_white hm hedge hz (160532 + t) (by omega)
    · dsimp [L']
      rw [← zrow_shift, hq2, show m + 160532 - 7 + 5 + t = m + (160532 + t) - 2 by omega]
      exact E_two_white hm hedge hz (160532 + t) (by omega)

/-! ## 4. Doubling-ladder logarithmic large-lag repeat deficit on `freeWord L` -/

private def zDiag (L : Nat → Bool) (m s : Nat) : Diagram :=
  fun t i => if i < 0 then false else Ld (shiftSeed L m s) 0 i.toNat t

private theorem zDiag_law (L : Nat → Bool) (m s : Nat) : Law (zDiag L m s) := by
  have hwhite : ∀ p : Int, p < 0 → shiftSeed L m s p = false :=
    fun _ hp => shiftSeed_neg L m s hp
  intro t i
  unfold zDiag
  by_cases hi : i < 0
  · simp [hi, show i - 1 < 0 by omega, show i - 2 < 0 by omega, rule]
  · by_cases h0 : i = 0
    · subst h0
      simp only [show ¬(0 : Int) < 0 by omega, show (0 : Int) - 1 < 0 by omega,
        show (0 : Int) - 2 < 0 by omega, ↓reduceIte, Int.toNat_zero, rule, Bool.false_or,
        Bool.false_xor]
      exact Ld_zero_succ hwhite t
    · by_cases h1 : i = 1
      · subst h1
        simp only [show ¬(1 : Int) < 0 by omega, show ¬(1 : Int) - 1 < 0 by omega,
          show (1 : Int) - 2 < 0 by omega, ↓reduceIte, rule, Bool.false_xor]
        exact Ld_one_succ hwhite t
      · simp only [show ¬i < 0 by omega, show ¬i - 1 < 0 by omega, show ¬i - 2 < 0 by omega,
          ↓reduceIte]
        have eq := Ld_step (x := shiftSeed L m s) (lo := 0) (i.toNat - 2) t
        rw [show i.toNat - 2 + 2 = i.toNat by omega,
            show i.toNat - 2 + 1 = (i - 1).toNat by omega,
            show i.toNat - 2 = (i - 2).toNat by omega] at eq
        exact eq

private theorem zDiag_edge {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (s : Nat) : Edge (zDiag L m s) := by
  refine ⟨?_, fun i hi => by simp [zDiag, hi]⟩
  have hp : (0 : Int) - ((0 : Nat) : Int) + ((0 : Nat) : Int) = 0 := by omega
  simp only [zDiag, show ¬(0 : Int) < 0 by omega, ↓reduceIte, Int.toNat_zero, Ld, evol, hp]
  exact shiftSeed_zero hm hedge hfin s

private theorem zDiag_zero_val {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (s : Nat) (i : Int) (hi : i ≤ (m + s : Nat)) :
    zDiag L m s 0 i = zrow L s ((m + s : Nat) - i).toNat := by
  unfold zDiag
  by_cases hn : i < 0
  · simp only [hn, ↓reduceIte]
    exact ((zrow_edge hm hedge hfin s).2 _ (by omega)).symm
  · simp only [hn, ↓reduceIte]
    rw [shiftSeed_Ld_eq_E hm hedge hfin s 0 i.toNat (by omega), Nat.add_zero]
    unfold E; congr 1; omega

private theorem freeWord_settled_repeat_bound {L : Nat → Bool} {m K P Tset i j len : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hX : InX L) (hP : 0 < P) (hK : K ≤ m + Tset) (hj : Tset + K ≤ 2 * j) (hij : i < j)
    (hper : ∀ u, u ≤ K → ∀ t, Tset ≤ t → E L m u (t + P) = E L m u t)
    (hrep : ∀ r, r < len → freeWord L (i + r) = freeWord L (j + r)) :
    2 * len + K + 3 ≤ m + 2 * j + 2 * P := by
  have hsep : ∃ u, u < 2 * P ∧
      zrow L (2 * j) (m + 2 * j - K + u) ≠ zrow L (2 * i) (m + 2 * j - K + u) := by
    apply Classical.byContradiction
    intro hno
    have hcyc : ∀ (s : Nat) (b : Int), b ≤ (K : Int) → (0 ≤ b → Tset ≤ s) →
        Cycles (zDiag L m s) b P := by
      intro s b hb hs t
      have aux : ∀ (u : Int), u ≤ b → zDiag L m s (t + P) u = zDiag L m s t u := by
        intro u hu
        unfold zDiag
        by_cases hn : u < 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          have hs' : Tset ≤ s := hs (by omega)
          rw [shiftSeed_Ld_eq_E hm hedge hfin s (t + P) u.toNat (by omega),
              shiftSeed_Ld_eq_E hm hedge hfin s t u.toNat (by omega),
              show s + (t + P) = (s + t) + P by omega]
          exact hper u.toNat (by omega) (s + t) (by omega)
      exact ⟨aux b (Int.le_refl b), aux (b - 1) (by omega)⟩
    have hsame : SameWord (zDiag L m (2 * j)) (zDiag L m (2 * i)) (K : Int)
        ((K : Int) - (2 * j : Nat) + (2 * i : Nat)) (2 * P) := by
      intro u hu
      rw [zDiag_zero_val hm hedge hfin (2 * j) ((K : Int) - u) (by omega),
          zDiag_zero_val hm hedge hfin (2 * i) ((K : Int) - (2 * j : Nat) + (2 * i : Nat) - u)
            (by omega),
          show (((m + 2 * j : Nat) : Int) - ((K : Int) - u)).toNat = m + 2 * j - K + u by omega,
          show (((m + 2 * i : Nat) : Int) -
            ((K : Int) - (2 * j : Nat) + (2 * i : Nat) - u)).toNat = m + 2 * j - K + u by omega]
      exact Classical.byContradiction fun hne => hno ⟨u, hu, hne⟩
    have hloc := locate (zDiag_law L m (2 * j)) (zDiag_law L m (2 * i))
      (zDiag_edge hm hedge hfin (2 * j)) (zDiag_edge hm hedge hfin (2 * i))
      (Int.natCast_nonneg K) hP
      (hcyc (2 * j) (K : Int) (Int.le_refl _) (fun _ => by omega))
      (hcyc (2 * i) ((K : Int) - (2 * j : Nat) + (2 * i : Nat)) (by omega) (fun _ => by omega))
      hsame
    omega
  obtain ⟨u, hu, hne⟩ := hsep
  apply Classical.byContradiction
  intro hbig
  exact hne (rows_agree hX hrep (m + 2 * j - K + u) (by omega)).symm

/-- Doubling-ladder repeat deficit at every clock rung `n` (`P = 2^(4 + n)`):
combining `Rule30ClockReach.boundary` and `prefix_or_anchor` eliminates the
`-2 * P` penalty completely for all large-lag repeats of `freeWord L`, giving
`2 * len + depth n + 3 <= m + 2 * j`. -/
theorem freeWord_doubling_rung_large_lag {L : Nat → Bool} {m n i j len : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hX : InX L) (hij : i < j)
    (hage : 2 * (depth n + 4 * 2 ^ (4 + n)) + onset (2 ^ (4 + n)) +
      (4 * 2 ^ (4 + n) + 4) * 2 ^ (4 + n) ≤ 2 * j)
    (hlag : depth n + 4 * 2 ^ (4 + n) + 2 < 2 * (j - i))
    (hrep : ∀ r, r < len → freeWord L (i + r) = freeWord L (j + r)) :
    2 * len + depth n + 3 ≤ m + 2 * j := by
  let P := 2 ^ (4 + n)
  let K := depth n
  let T0 := K + 4 * P
  let b := Ld (shiftSeed L m T0) 0
  have hP : 0 < P := Nat.two_pow_pos (4 + n)
  have hwhite : ∀ p : Int, p < 0 → shiftSeed L m T0 p = false :=
    fun _ hp => shiftSeed_neg L m T0 hp
  have hlaw : Recurrence b := Ld_recurrence hwhite
  have hroot : b 0 0 = true := by
    simpa [b, Ld, evol] using shiftSeed_zero hm hedge hfin T0
  have hpref : Prefix b K (onset P) P := boundary hlaw hroot n
  have hK1 : 1 ≤ K := by dsimp [K, depth]; omega
  rcases prefix_or_anchor hlaw hroot hK1 hP hpref (4 * P) with hcarry | ⟨w, hw1, hw2, _, hblk⟩
  · have hper : ∀ u, u ≤ K + 4 * P → ∀ t, T0 + (onset P + 4 * P * P) ≤ t →
        E L m u (t + P) = E L m u t := by
      intro u hu t ht
      have h1 := hcarry u hu (t - T0) (by omega)
      dsimp only [b] at h1
      rw [shiftSeed_Ld_eq_E hm hedge hfin T0 (t - T0 + P) u (by dsimp [T0]; omega),
          shiftSeed_Ld_eq_E hm hedge hfin T0 (t - T0) u (by dsimp [T0]; omega),
          show T0 + (t - T0 + P) = t + P by omega,
          show T0 + (t - T0) = t by omega] at h1
      exact h1
    have hmul : 4 * P * P ≤ (4 * P + 4) * P := Nat.mul_le_mul_right P (by omega)
    have hrepB := freeWord_settled_repeat_bound hm hedge hfin hX hP (K := K + 4 * P)
      (Tset := T0 + (onset P + 4 * P * P)) (by dsimp [T0]; omega)
      (by dsimp only [T0, K, P] at *; omega) hij hper hrep
    omega
  · have hmul : (w - K + 4) * P ≤ (4 * P + 4) * P := Nat.mul_le_mul_right P (by omega)
    have hb : b (w + 2) (2 * j - T0) = true := hblk (2 * j - T0)
      (by dsimp only [T0, K, P] at *; omega)
    dsimp only [b] at hb
    rw [shiftSeed_Ld_eq_E hm hedge hfin T0 (2 * j - T0) (w + 2) (by dsimp [T0]; omega),
        show T0 + (2 * j - T0) = 2 * j by dsimp only [T0, K, P] at *; omega] at hb
    have hE2i : zrow L (2 * i) (m + 2 * j - (w + 2)) = false :=
      (zrow_edge hm hedge hfin (2 * i)).2 (m + 2 * j - (w + 2)) (by omega)
    apply Classical.byContradiction
    intro hbig
    have hag := rows_agree hX hrep (m + 2 * j - (w + 2)) (by omega)
    rw [hE2i] at hag
    unfold E at hb
    rw [hb] at hag
    exact Bool.noConfusion hag

/-- Explicit logarithmic doubling-ladder repeat deficit for large-lag repeats
of `freeWord L`: for `2*j >= 1,048,576` and lag above the rung threshold,
`2 * len + 14 * (2 * j).log2 + 87642 <= m + 2 * j`. -/
theorem freeWord_doubling_log_large_lag {L : Nat → Bool} {m i j len : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hX : InX L) (hij : i < j) (hbig : 1048576 ≤ 2 * j)
    (hlag : depth (((2 * j).log2 - 12) / 2) +
      4 * 2 ^ (4 + ((2 * j).log2 - 12) / 2) + 2 < 2 * (j - i))
    (hrep : ∀ r, r < len → freeWord L (i + r) = freeWord L (j + r)) :
    2 * len + 14 * (2 * j).log2 + 87642 ≤ m + 2 * j := by
  let n := ((2 * j).log2 - 12) / 2
  have hlog : 20 ≤ (2 * j).log2 := (Nat.le_log2 (by omega)).2 hbig
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  let P := 2 ^ (4 + n)
  have hPge : 256 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 4 + n)
  have hPsq : 16 * (P * P) ≤ 2 * j := by
    have hexp : 4 + ((4 + n) + (4 + n)) ≤ (2 * j).log2 := by dsimp [n]; omega
    have hpow : 2 ^ (4 + ((4 + n) + (4 + n))) ≤ 2 * j := (Nat.le_log2 (by omega)).1 hexp
    have hrew : 2 ^ (4 + ((4 + n) + (4 + n))) = 16 * (P * P) := by
      dsimp [P]
      rw [Nat.pow_add, Nat.pow_add]
    omega
  have hn_le_P : n ≤ P := by
    have h := Nat.lt_two_pow_self (n := 4 + n)
    dsimp [P]; omega
  have hP256 : 256 * P ≤ P * P := Nat.mul_le_mul_right P hPge
  have hage : 2 * (depth n + 4 * P) + onset P + (4 * P + 4) * P ≤ 2 * j := by
    have hmul : (4 * P + 4) * P = 4 * (P * P) + 4 * P := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hdep : depth n ≤ 87866 + 28 * P := by
      unfold depth; omega
    unfold onset
    omega
  have hr := freeWord_doubling_rung_large_lag hm hedge hfin hX hij hage hlag hrep
  unfold depth at hr
  dsimp only [n] at hr
  omega

end Ruliology.CellularAutomata.Rule30Wall1Doubling
