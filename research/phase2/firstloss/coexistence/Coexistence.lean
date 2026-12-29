module
public import QuietClock

/-!
# Coexistence Constraints Across Two White Intervals After a First Clock Loss

This module proves five families of universal (all-exponent) results governing
when an opposite-phase pair `(s, s + 2^e)` after `FirstLoss d a e` can remain
reset-free across both white intervals `[a, b]` and `[b, c]`:

1. Divider `[b, c]` past-clock catch laws using only `White d b` and
   `d (b + 2) ≡ true`: `q(s) = 1` kills `d(b+1, s+1) = 0` by `b + 3`;
   `q(s..s+3) = 1111` catches unconditionally by `b + 5`; `1100` kills
   `d(b+1, s+4) = 1` by `b + 5`; `0^8` catches unconditionally by `b + 11`;
   paired anti-match exclusions and the doubling-divider bound `b + 23 ≤ c`.
2. Sharpened `QuietClock` arrival coupling: `q(s) = q(s + 2^e)` on quiet
   transitions and `2 * h + (c - b) + 4 ≤ 6 * 2^e` (or `2 * 2^e` when `b + 1`
   keeps clock `2 * 2^e`), improving `quiet_bound` by `2 * h`.
3. Second-interval gap spectrum: `d (c - 1)` never has period `2^e`, widths
   `5` (for `e ≥ 1`) and `6, 10, 18, 22` (for all `e`) are impossible, and
   width `c - b = 14` forces a single-date catch `Catch d a b s ∨ Catch d b c s`
   at every tick `s` and every exponent `e`.
4. Soundness of adaptive carry-branching (`smartCarry_sound`) with a direct
   kernel exclusion of the first unresolved ordered-visit 32-bit entrance word
   `0x04800000` inside `[a, a + 12]` for every `e ≥ 1`.
5. An explicit infinite closed-second-interval obstruction family (`P = 16^k`,
   `c - b = 8`, new-difference branch) where both dates `0` and `P` are dry
   across all of `[b, b + 8]` and dry west of `b` through `2 * P - 4` wheels.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Coexistence

open Rule30FirstLossBounds Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30DoublingLanes (period_between_whites period_mul_add trailingOnes trailingOnes_spec)
open Rule30ZeroBoundaryLanes (testBit_pack)
open Rule30RootedWhiteReturns (Column)
open Rule30RecurrentStrip (Clock Reset)
open Rule30WhiteMasks

set_option autoImplicit false

/-! ## 1. Universal divider `[b, c]` past-clock catch laws -/

private theorem step_b1 {d : Nat → Column} (hd : Recurrence d) {b : Nat}
    (wb : White d b) (pos : 0 < b) (t : Nat) :
    d (b + 1) (t + 1) = xor (d (b - 1) t) (d (b + 1) t) := by
  have h := hd.2.2 (b - 1) t
  rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega, wb] at h
  simpa using h

private theorem step_b3 {d : Nat → Column} (hd : Recurrence d) {b : Nat}
    (hb2 : ∀ t, d (b + 2) t = true) (t : Nat) :
    d (b + 3) (t + 1) = !(d (b + 1) t) := by
  have h := hd.2.2 (b + 1) t
  rw [show b + 1 + 1 = b + 2 by omega, show b + 1 + 2 = b + 3 by omega, hb2] at h
  simpa using h

/-- At any white divider `b` with `d (b + 2) ≡ true`, a white entrance bit at
`b + 1` following a black closing-clock bit `d (b - 1) s = true` closes `010`
inside `[b + 1, b + 3]`. -/
theorem divider_zero_entrance_catches {d : Nat → Column} (hd : Recurrence d)
    {b c s : Nat} (wb : White d b) (pos : 0 < b) (room : b + 3 ≤ c)
    (hb2 : ∀ t, d (b + 2) t = true)
    (hq : d (b - 1) s = true) (he : d (b + 1) (s + 1) = false) :
    Catch d b c (s + 1) := by
  have hprev : d (b + 1) s = true := by
    have h := step_b1 hd wb pos s
    rw [hq, he] at h
    cases hv : d (b + 1) s <;> simp [hv] at h ⊢
  have h3 : d (b + 3) (s + 1) = false := by
    rw [step_b3 hd hb2 s, hprev]; rfl
  refine ⟨b + 1, 1, by omega, by omega, by decide, he, ?_, h3⟩
  intro u hu
  rw [show u = 0 by omega, show b + 1 + 1 + 0 = b + 2 by omega]
  exact hb2 (s + 1)

/-- Four consecutive black ticks of the closing clock `d (b - 1)` immediately
before `s + 4` force a reset inside `[b, b + 5]`, regardless of `d (b + 1)`. -/
theorem divider_four_blacks_catches {d : Nat → Column} (hd : Recurrence d)
    {b c s : Nat} (wb : White d b) (pos : 0 < b) (room : b + 5 ≤ c)
    (hb2 : ∀ t, d (b + 2) t = true)
    (q0 : d (b - 1) s = true) (q1 : d (b - 1) (s + 1) = true)
    (q2 : d (b - 1) (s + 2) = true) (q3 : d (b - 1) (s + 3) = true) :
    Catch d b c (s + 4) := by
  cases he4 : d (b + 1) (s + 4) with
  | false =>
    exact divider_zero_entrance_catches hd wb pos (by omega) hb2 q3 he4
  | true =>
    have hb1_s3 : d (b + 1) (s + 3) = false := by
      have h := step_b1 hd wb pos (s + 3)
      rw [show s + 3 + 1 = s + 4 by omega, q3, he4] at h
      cases hv : d (b + 1) (s + 3) <;> simp [hv] at h ⊢
    have hb1_s2 : d (b + 1) (s + 2) = true := by
      have h := step_b1 hd wb pos (s + 2)
      rw [show s + 2 + 1 = s + 3 by omega, q2, hb1_s3] at h
      cases hv : d (b + 1) (s + 2) <;> simp [hv] at h ⊢
    have hb1_s1 : d (b + 1) (s + 1) = false := by
      have h := step_b1 hd wb pos (s + 1)
      rw [show s + 1 + 1 = s + 2 by omega, q1, hb1_s2] at h
      cases hv : d (b + 1) (s + 1) <;> simp [hv] at h ⊢
    have hb1_s0 : d (b + 1) s = true := by
      have h := step_b1 hd wb pos s
      rw [q0, hb1_s1] at h
      cases hv : d (b + 1) s <;> simp [hv] at h ⊢
    have h3_s1 : d (b + 3) (s + 1) = false := by rw [step_b3 hd hb2 s, hb1_s0]; rfl
    have h3_s2 : d (b + 3) (s + 2) = true := by rw [step_b3 hd hb2 (s + 1), hb1_s1]; rfl
    have h3_s3 : d (b + 3) (s + 3) = false := by rw [step_b3 hd hb2 (s + 2), hb1_s2]; rfl
    have h3_s4 : d (b + 3) (s + 4) = true := by rw [step_b3 hd hb2 (s + 3), hb1_s3]; rfl
    have step4 (t : Nat) : d (b + 4) (t + 1) = !(d (b + 3) t || d (b + 4) t) := by
      have h := hd.2.2 (b + 2) t
      rw [show b + 2 + 1 = b + 3 by omega, show b + 2 + 2 = b + 4 by omega, hb2] at h
      simpa using h
    have step5 (t : Nat) :
        d (b + 5) (t + 1) = xor (d (b + 3) t) (d (b + 4) t || d (b + 5) t) := by
      have h := hd.2.2 (b + 3) t
      rw [show b + 3 + 1 = b + 4 by omega, show b + 3 + 2 = b + 5 by omega] at h
      exact h
    have h4_s3 : d (b + 4) (s + 3) = false := by
      rw [show s + 3 = (s + 2) + 1 by omega, step4, h3_s2]; rfl
    have h4_s4 : d (b + 4) (s + 4) = true := by
      rw [show s + 4 = (s + 3) + 1 by omega, step4, h3_s3, h4_s3]; rfl
    have h5_s4 : d (b + 5) (s + 4) = false := by
      rw [show s + 4 = (s + 3) + 1 by omega, step5, h3_s3, h4_s3]
      simp only [Bool.false_or, Bool.false_xor]
      rw [show s + 3 = (s + 2) + 1 by omega, step5, h3_s2]
      cases h42 : d (b + 4) (s + 2) with
      | true => rfl
      | false =>
        have h4_s1 : d (b + 4) (s + 1) = true := by
          have h := step4 (s + 1)
          rw [show s + 1 + 1 = s + 2 by omega, h42, h3_s1] at h
          cases hv : d (b + 4) (s + 1) <;> simp [hv] at h ⊢
        have h5_s2 : d (b + 5) (s + 2) = true := by
          rw [show s + 2 = (s + 1) + 1 by omega, step5, h3_s1, h4_s1]; rfl
        rw [h5_s2]; rfl
    refine ⟨b, 4, by omega, by omega, by decide, wb (s + 4), ?_, h5_s4⟩
    intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl
    · exact he4
    · exact hb2 (s + 4)
    · exact h3_s4
    · exact h4_s4

/-- Closing-clock past word `1100` kills `d (b + 1) (s + 4) = true` by forcing
`010` on `[b + 3, b + 5]`. -/
theorem divider_1100_one_entrance_catches {d : Nat → Column} (hd : Recurrence d)
    {b c s : Nat} (wb : White d b) (pos : 0 < b) (room : b + 5 ≤ c)
    (hb2 : ∀ t, d (b + 2) t = true)
    (q0 : d (b - 1) s = true) (q1 : d (b - 1) (s + 1) = true)
    (q2 : d (b - 1) (s + 2) = false) (q3 : d (b - 1) (s + 3) = false)
    (he4 : d (b + 1) (s + 4) = true) :
    Catch d b c (s + 4) := by
  have hb1_s3 : d (b + 1) (s + 3) = true := by
    have h := step_b1 hd wb pos (s + 3)
    rw [show s + 3 + 1 = s + 4 by omega, q3, he4] at h
    cases hv : d (b + 1) (s + 3) <;> simp [hv] at h ⊢
  have hb1_s2 : d (b + 1) (s + 2) = true := by
    have h := step_b1 hd wb pos (s + 2)
    rw [show s + 2 + 1 = s + 3 by omega, q2, hb1_s3] at h
    cases hv : d (b + 1) (s + 2) <;> simp [hv] at h ⊢
  have hb1_s1 : d (b + 1) (s + 1) = false := by
    have h := step_b1 hd wb pos (s + 1)
    rw [show s + 1 + 1 = s + 2 by omega, q1, hb1_s2] at h
    cases hv : d (b + 1) (s + 1) <;> simp [hv] at h ⊢
  have hb1_s0 : d (b + 1) s = true := by
    have h := step_b1 hd wb pos s
    rw [q0, hb1_s1] at h
    cases hv : d (b + 1) s <;> simp [hv] at h ⊢
  have h3_s1 : d (b + 3) (s + 1) = false := by rw [step_b3 hd hb2 s, hb1_s0]; rfl
  have h3_s2 : d (b + 3) (s + 2) = true := by rw [step_b3 hd hb2 (s + 1), hb1_s1]; rfl
  have h3_s3 : d (b + 3) (s + 3) = false := by rw [step_b3 hd hb2 (s + 2), hb1_s2]; rfl
  have h3_s4 : d (b + 3) (s + 4) = false := by rw [step_b3 hd hb2 (s + 3), hb1_s3]; rfl
  have step4 (t : Nat) : d (b + 4) (t + 1) = !(d (b + 3) t || d (b + 4) t) := by
    have h := hd.2.2 (b + 2) t
    rw [show b + 2 + 1 = b + 3 by omega, show b + 2 + 2 = b + 4 by omega, hb2] at h
    simpa using h
  have step5 (t : Nat) :
      d (b + 5) (t + 1) = xor (d (b + 3) t) (d (b + 4) t || d (b + 5) t) := by
    have h := hd.2.2 (b + 3) t
    rw [show b + 3 + 1 = b + 4 by omega, show b + 3 + 2 = b + 5 by omega] at h
    exact h
  have h4_s3 : d (b + 4) (s + 3) = false := by
    rw [show s + 3 = (s + 2) + 1 by omega, step4, h3_s2]; rfl
  have h4_s4 : d (b + 4) (s + 4) = true := by
    rw [show s + 4 = (s + 3) + 1 by omega, step4, h3_s3, h4_s3]; rfl
  have h5_s4 : d (b + 5) (s + 4) = false := by
    rw [show s + 4 = (s + 3) + 1 by omega, step5, h3_s3, h4_s3]
    simp only [Bool.false_or, Bool.false_xor]
    rw [show s + 3 = (s + 2) + 1 by omega, step5, h3_s2]
    cases h42 : d (b + 4) (s + 2) with
    | true => rfl
    | false =>
      have h4_s1 : d (b + 4) (s + 1) = true := by
        have h := step4 (s + 1)
        rw [show s + 1 + 1 = s + 2 by omega, h42, h3_s1] at h
        cases hv : d (b + 4) (s + 1) <;> simp [hv] at h ⊢
      have h5_s2 : d (b + 5) (s + 2) = true := by
        rw [show s + 2 = (s + 1) + 1 by omega, step5, h3_s1, h4_s1]; rfl
      rw [h5_s2]; rfl
  refine ⟨b + 3, 1, by omega, by omega, by decide, h3_s4, ?_, h5_s4⟩
  intro u hu
  rw [show u = 0 by omega, show b + 3 + 1 + 0 = b + 4 by omega]
  exact h4_s4

private theorem causalCatch_of_black2 {d : Nat → Column} (hd : Recurrence d)
    {b c t0 : Nat} {w : List Bool} {fuel : Nat}
    (hc : causalCatch w fuel = true)
    (wb : White d b) (hb2 : ∀ t, d (b + 2) t = true) (room : b + 2 + fuel ≤ c)
    (hw : ∀ u, u < w.length → d (b + 1) (t0 + u) = w.getD u false) :
    Catch d b c (t0 + w.length - 1) := by
  refine Classical.byContradiction fun hnc => ?_
  dsimp only [causalCatch] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen1, _⟩, hbody⟩ := hc
  let W := w.length
  let s := t0 + W - 1
  have hs_eq : t0 + (W - 1) = s := by omega
  have hw_last : d (b + 1) s = w.getD (W - 1) false := by
    rw [← hs_eq]; exact hw (W - 1) (by omega)
  obtain ⟨s1, hs1_eq, hs1_inv⟩ :=
    dfaNext_sound 0 wb (by omega) hnc (Or.inl ⟨rfl, rfl⟩)
  rw [Nat.add_zero, hw_last] at hs1_eq
  rw [hs1_eq] at hbody; dsimp only at hbody
  obtain ⟨s2, hs2_eq, hs2_inv⟩ :=
    dfaNext_sound 1 wb (by omega) hnc hs1_inv
  rw [show b + 1 + 1 = b + 2 by omega, hb2 s] at hs2_eq
  rw [hs2_eq] at hbody; dsimp only at hbody
  have hloop : ∀ (rem k : Nat) (ws : List World),
      k + rem = 1 + fuel →
      1 ≤ k →
      (∃ p2 p1 st, (p2, p1, st) ∈ ws ∧ p2.length = W ∧ p1.length = W ∧
        (∀ u, u < W → p2.getD u false = d (b + k) (t0 + u)) ∧
        (∀ u, u < W → p1.getD u false = d (b + k + 1) (t0 + u)) ∧
        dfaInv st (trailingOnes (fun i => d i s) b (k + 1))) →
      runWorlds W rem ws = true → False := by
    intro rem; induction rem with
    | zero =>
      intro k ws _ _ ⟨_, _, _, hmem, _⟩ hrun
      rcases ws with _ | ⟨h, t⟩
      · nomatch hmem
      · nomatch hrun
    | succ rem ih =>
      intro k ws hkrem hk1 ⟨p2, p1, st, hmem, hl2, hl1, hp2, hp1, hinv⟩ hrun
      rcases ws with _ | ⟨h, t⟩
      · nomatch hmem
      · change runWorlds W rem (stepWorlds W (h :: t)) = true at hrun
        let c0 := d (b + k + 2) t0
        have hscan := scanRow_eq_col hd hl2 hl1 hp2 hp1
        have hlast : (scanRow p2 p1 c0).getD (W - 1) false = d (b + k + 2) s := by
          rw [hscan (W - 1) (by omega), hs_eq]
        obtain ⟨st', hst'_eq, hst'_inv⟩ :=
          dfaNext_sound (k + 1) wb (by omega) hnc hinv
        rw [show b + (k + 1) + 1 = b + k + 2 by omega, ← hlast] at hst'_eq
        exact ih (k + 1) (stepWorlds W (h :: t)) (by omega) (by omega)
          ⟨p1, scanRow p2 p1 c0, st', mem_stepWorlds hmem hst'_eq, hl1,
           by rw [scanRow_length, hl2], hp1,
           fun u hu => by rw [show b + (k + 1) + 1 = b + k + 2 by omega]; exact hscan u hu,
           hst'_inv⟩ hrun
  have hrep : ∀ (n v : Nat), v < n → (List.replicate n true).getD v false = true := by
    intro n; induction n with
    | zero => intro _ hv; omega
    | succ n ih =>
      intro v hv
      cases v with
      | zero => rfl
      | succ v => exact ih v (by omega)
  exact hloop fuel 1 [(w, List.replicate W true, s2)] (by omega) (Nat.le_refl 1)
    ⟨w, List.replicate W true, s2, List.mem_singleton.mpr rfl, rfl, List.length_replicate,
     fun u hu => (hw u hu).symm,
     fun u hu => by rw [hrep W u hu, hb2], hs2_inv⟩ hbody

private theorem causal_white9 : causalCatch (List.replicate 9 false) 7 = true := by
  decide +kernel

private theorem causal_black9 : causalCatch (List.replicate 9 true) 6 = true := by
  decide +kernel

/-- Eight consecutive white ticks of the closing clock `d (b - 1)` keep
`d (b + 1)` constant for nine ticks (`0^9` or `1^9`), forcing a catch inside
`[b, b + 9]` whenever `b + 9 ≤ c`. -/
theorem divider_eight_whites_catches {d : Nat → Column} (hd : Recurrence d)
    {b c s : Nat} (wb : White d b) (pos : 0 < b) (room : b + 9 ≤ c)
    (hb2 : ∀ t, d (b + 2) t = true)
    (hq : ∀ u, u < 8 → d (b - 1) (s + u) = false) :
    Catch d b c (s + 8) := by
  have hconst : ∀ u, u < 9 → d (b + 1) (s + u) = d (b + 1) s := by
    intro u; induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      rw [show s + (u + 1) = (s + u) + 1 by omega, step_b1 hd wb pos (s + u),
          hq u (by omega), Bool.false_xor]
      exact ih (by omega)
  have hrep_get (val : Bool) (u : Nat) (hu : u < 9) :
      (List.replicate 9 val).getD u false = val := by
    revert u; intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8
      by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  cases h0 : d (b + 1) s with
  | false =>
    have h := causalCatch_of_black2 (t0 := s) (w := List.replicate 9 false) (fuel := 7)
      hd causal_white9 wb hb2 (by omega) (fun u hu => by
        rw [List.length_replicate] at hu
        rw [hconst u hu, h0, hrep_get false u hu])
    simpa [List.length_replicate] using h
  | true =>
    have h := causalCatch_of_black2 (c := c) (t0 := s) (w := List.replicate 9 true) (fuel := 6)
      hd causal_black9 wb hb2 (by omega) (fun u hu => by
        rw [List.length_replicate] at hu
        rw [hconst u hu, h0, hrep_get true u hu])
    simpa [List.length_replicate] using h

private theorem fl_ne_and_lt {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (loss : FirstLoss d a e) (ab : NextWhite d a b) (s : Nat) :
    a + 1 < b ∧ d (a + 1) s ≠ d (a + 1) (s + 2 ^ e) := by
  have room := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1
  have ne : d (a + 1) s ≠ d (a + 1) (s + 2 ^ e) := by
    rw [loss.flip]; cases d (a + 1) s <;> decide
  exact ⟨by omega, ne⟩

/-- On every second interval `[b, c]` after a first loss (regardless of whether
the clock doubles at `b`), four consecutive blacks on `d (b - 1)` catch on `[b, c]`. -/
theorem second_interval_four_blacks {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (q0 : d (b - 1) s = true) (q1 : d (b - 1) (s + 1) = true)
    (q2 : d (b - 1) (s + 2) = true) (q3 : d (b - 1) (s + 3) = true) :
    Catch d b c (s + 4) := by
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab s
  obtain ⟨gap, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  exact divider_four_blacks_catches hd ab.2.1 (by omega) gap hb2 q0 q1 q2 q3

/-- In the anti-matching branch `d (b + 1) (s + 1) ≠ d (b + 1) (s + 1 + 2^e)`,
both closing-clock bits `d (b - 1) s` and `d (b - 1) (s + 2^e)` cannot be black
without forcing a `010` reset inside `[b + 1, b + 3]`. -/
theorem second_interval_antimatch_both_black {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (anti : d (b + 1) (s + 1) ≠ d (b + 1) (s + 1 + 2 ^ e))
    (q0 : d (b - 1) s = true) (q1 : d (b - 1) (s + 2 ^ e) = true) :
    Catch d b c (s + 1) ∨ Catch d b c (s + 1 + 2 ^ e) := by
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab s
  obtain ⟨gap, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  cases h0 : d (b + 1) (s + 1) with
  | false =>
    exact Or.inl (divider_zero_entrance_catches hd ab.2.1 (by omega) (by omega) hb2 q0 h0)
  | true =>
    have h1 : d (b + 1) (s + 2 ^ e + 1) = false := by
      rw [show s + 2 ^ e + 1 = s + 1 + 2 ^ e by omega]
      cases hv : d (b + 1) (s + 1 + 2 ^ e)
      · rfl
      · exfalso; exact anti (h0.trans hv.symm)
    have hc := divider_zero_entrance_catches (c := c) hd ab.2.1 (by omega) (by omega) hb2 q1 h1
    rw [show s + 2 ^ e + 1 = s + 1 + 2 ^ e by omega] at hc
    exact Or.inr hc

/-- In the anti-matching branch at `s + 4`, both opposite phases cannot see
`1100` on `d (b - 1)` without catching inside `[b + 3, b + 5]`. -/
theorem second_interval_antimatch_1100 {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (anti : d (b + 1) (s + 4) ≠ d (b + 1) (s + 4 + 2 ^ e))
    (q0 : d (b - 1) s = true ∧ d (b - 1) (s + 1) = true ∧
          d (b - 1) (s + 2) = false ∧ d (b - 1) (s + 3) = false)
    (q1 : d (b - 1) (s + 2 ^ e) = true ∧ d (b - 1) (s + 2 ^ e + 1) = true ∧
          d (b - 1) (s + 2 ^ e + 2) = false ∧ d (b - 1) (s + 2 ^ e + 3) = false) :
    Catch d b c (s + 4) ∨ Catch d b c (s + 4 + 2 ^ e) := by
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab s
  obtain ⟨gap, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  cases h0 : d (b + 1) (s + 4) with
  | true =>
    exact Or.inl (divider_1100_one_entrance_catches hd ab.2.1 (by omega) gap hb2
      q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 h0)
  | false =>
    have h1 : d (b + 1) (s + 2 ^ e + 4) = true := by
      rw [show s + 2 ^ e + 4 = s + 4 + 2 ^ e by omega]
      cases hv : d (b + 1) (s + 4 + 2 ^ e)
      · exfalso; exact anti (h0.trans hv.symm)
      · rfl
    have hc := divider_1100_one_entrance_catches hd ab.2.1 (by omega) gap hb2
      q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 h1
    rw [show s + 2 ^ e + 4 = s + 4 + 2 ^ e by omega] at hc
    exact Or.inr hc

/-- Whenever the divider `b` doubles the clock (`d (b + 1)` flips at `2^(e+1)`),
`b` itself is a `FirstLoss` at exponent `e + 1`, forcing `b + 23 ≤ c` for `e ≥ 1`. -/
theorem second_interval_doubling_gap_ge_23 {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c : Nat} (he : 1 ≤ e)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (flip : ∀ t, d (b + 1) (t + 2 ^ (e + 1)) = !(d (b + 1) t)) :
    FirstLoss d b (e + 1) ∧ b + 23 ≤ c := by
  have hlt := ab.1
  have h2p : PeriodFrom (d (a + 1)) 0 (2 ^ (e + 1)) := fun t _ => by
    rw [Nat.pow_succ, show t + 2 ^ e * 2 = t + 2 ^ e + 2 ^ e by omega,
        loss.flip, loss.flip, Bool.not_not]
  have hclock : Clock d b (2 ^ (e + 1)) := by
    intro i hi t _
    by_cases hle : i ≤ a
    · have h1 := period_mul_add (d i) (loss.clock i hle) 2 t
      rwa [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at h1
    · by_cases hltb : i < b
      · exact period_between_whites hd clocks loss.white h2p ab i
          (by omega) (Nat.le_of_lt hltb) t (Nat.zero_le _)
      · have hib : i = b := by omega
        subst hib; rw [ab.2.1, ab.2.1]
  have hmin : ∀ q, 0 < q → Clock d b q → 2 ^ (e + 1) ≤ q := by
    intro q hq hcl
    have hq_a : Clock d a q := fun i hi => hcl i (by omega)
    have hge : 2 ^ e ≤ q := loss.least q hq hq_a
    have hper1 : PeriodFrom (d (a + 1)) 0 q := hcl (a + 1) (by
      have := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1; omega)
    have hgcd := period_gcd (d (a + 1)) q (2 ^ (e + 1)) hper1 h2p
    have hdvd : Nat.gcd q (2 ^ (e + 1)) ∣ 2 ^ (e + 1) := Nat.gcd_dvd_right _ _
    by_cases hltg : Nat.gcd q (2 ^ (e + 1)) < 2 ^ (e + 1)
    · exfalso
      obtain ⟨m, hm⟩ := dvd_two_pow_pred e hdvd hltg
      have hp : PeriodFrom (d (a + 1)) 0 (2 ^ e) := fun t _ => by
        have h := period_mul_add (d (a + 1)) hgcd m t
        rwa [Nat.mul_comm, ← hm] at h
      have h0 := hp 0 (Nat.zero_le _)
      rw [loss.flip] at h0
      cases hv : d (a + 1) 0 <;> simp [hv] at h0
    · have heq : Nat.gcd q (2 ^ (e + 1)) = 2 ^ (e + 1) :=
        Nat.le_antisymm (Nat.le_of_dvd (Nat.two_pow_pos _) hdvd) (by omega)
      have hdvdq : 2 ^ (e + 1) ∣ q := heq ▸ Nat.gcd_dvd_left q (2 ^ (e + 1))
      exact Nat.le_of_dvd hq hdvdq
  have hfl : FirstLoss d b (e + 1) := ⟨hclock, hmin, ab.2.1, flip⟩
  exact ⟨hfl, firstLoss_gap_ge_23_of_two_le hd clocks (by omega) hfl bc⟩

/-! ## 2. Sharpened `QuietClock` arrival coupling -/

/-- Two consecutive quiet comparisons across `[b, c]` force equality of the
closing-clock bits `d (b - 1)` at the earlier tick. -/
theorem quiet_prev_source_eq {d : Nat → Column} (hd : Recurrence d)
    {b c s t : Nat} (wb : White d b) (pos : 0 < b) (bc : b < c)
    (q0 : Quiet d b c s t) (q1 : Quiet d b c (s + 1) (t + 1)) :
    d (b - 1) s = d (b - 1) t := by
  have e0 : d (b + 1) s = d (b + 1) t := q0 (b + 1) (by omega) (by omega)
  have e1 : d (b + 1) (s + 1) = d (b + 1) (t + 1) := q1 (b + 1) (by omega) (by omega)
  rw [step_b1 hd wb pos s, step_b1 hd wb pos t, e0] at e1
  exact Bool.xor_left_inj.mp e1

private theorem quiet_arrival_price {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s h L : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (size : L = 2 * 2 ^ e ∨ L = 4 * 2 ^ e) (cyc : PeriodFrom (d (c - 1)) 0 L)
    (quiet : Quiet d b c s (s + 2 ^ e))
    (miss : ¬ (Catch d (b + 4) c s ∧ Catch d (b + 4) c (s + 2 ^ e)))
    (arr : Arrival d b s (s + 2 ^ e) h) :
    (c - b) % 2 = 0 ∧ 2 * h + (c - b) + 4 + 2 * 2 ^ e ≤ 2 * L := by
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab s
  have hbc := bc.1
  obtain ⟨h', k, ah', ak, choice⟩ := across hd ab.2.1 bc.2.1 bc.1 lt ne
  have heqh : h = h' := by
    rcases Nat.lt_trichotomy h h' with hlt | heq | hgt
    · exact (arr.2 (ah'.1 h hlt)).elim
    · exact heq
    · exact (ah'.2 (arr.1 h' hgt)).elim
  subst heqh
  have ⟨even, hk⟩ : (c - b) % 2 = 0 ∧ 2 * k = 2 * h + (c - b) := by
    rcases choice with ⟨_, eq⟩ | ⟨bad, _⟩
    · exact ⟨by omega, eq⟩
    · exact (bad quiet).elim
  obtain ⟨p, pos, H⟩ := clocks c
  have shifted_q : Quiet d b c (s + p) (s + p + 2 ^ e) := by
    intro j l r
    rw [show s + p + 2 ^ e = s + 2 ^ e + p by omega,
        H j r _ (by omega), H j r _ (by omega)]
    exact quiet j l r
  have pull (u : Nat) : Catch d (b + 4) c (u + p) → Catch d (b + 4) c u := by
    rintro ⟨j, n, lo, hi, hr, x, y, z⟩
    refine ⟨j, n, lo, hi, hr, ?_, ?_, ?_⟩
    · exact (H _ (by omega) u (by omega)).symm.trans x
    · intro i hi'; exact (H _ (by omega) u (by omega)).symm.trans (y i hi')
    · exact (H _ hi u (by omega)).symm.trans z
  have prev : Quiet d b c (s + p - 1) (s + p - 1 + 2 ^ e) := by
    apply Classical.byContradiction
    intro bad
    have next : Quiet d b c (s + p - 1 + 1) (s + p - 1 + 2 ^ e + 1) := by
      rw [show s + p - 1 + 2 ^ e + 1 = s + p + 2 ^ e by omega,
          show s + p - 1 + 1 = s + p by omega]
      exact shifted_q
    have ne_prev : d (a + 1) (s + p - 1) ≠ d (a + 1) (s + p - 1 + 2 ^ e) := by
      rw [loss.flip]; cases d (a + 1) (s + p - 1) <;> decide
    obtain ⟨w, n, lo, hi, _, _, r, r'⟩ :=
      first_quiet hd clocks ab.2.1 bc.2.1 bc.1 lt ne_prev next bad
    rw [show s + p - 1 + 1 = s + p by omega] at r
    rw [show s + p - 1 + 2 ^ e + 1 = s + 2 ^ e + p by omega] at r'
    exact miss ⟨pull s ⟨w + 1, n, by omega, hi, r⟩, pull _ ⟨w + 1, n, by omega, hi, r'⟩⟩
  have hprev_c : d (c - 1) (s + p - 1) = d (c - 1) (s + p - 1 + 2 ^ e) :=
    prev (c - 1) (by omega) (by omega)
  have hsil : Same (source d c (s + p - 1)) (source d c (s + p - 1 + 2 ^ e)) (k + 1) := by
    intro i hi
    cases i with
    | zero => exact hprev_c
    | succ i =>
      unfold source
      rw [show s + p - 1 + (i + 1) = s + i + p by omega,
          show s + p - 1 + 2 ^ e + (i + 1) = s + 2 ^ e + i + p by omega,
          H (c - 1) (by omega) (s + i) (by omega),
          H (c - 1) (by omega) (s + 2 ^ e + i) (by omega)]
      exact ak.1 i (by omega)
  have hshort := short_silence (s := s + p - 1) hd loss bc.2.1 (by omega) size cyc hsil
  exact ⟨even, by omega⟩

/-- Sharpened `QuietClock.quiet_bound` retaining the incoming discrepancy delay
`h` at `b`: `2 * h + (c - b) + 4 ≤ 6 * 2^e` in general, and `≤ 2 * 2^e` when
`d (b + 1)` retains clock `2 * 2^e`. -/
theorem quiet_arrival_bound {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s h : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (quiet : Quiet d b c s (s + 2 ^ e))
    (miss : ¬ (Catch d (b + 4) c s ∧ Catch d (b + 4) c (s + 2 ^ e)))
    (arr : Arrival d b s (s + 2 ^ e) h) :
    (c - b) % 2 = 0 ∧ 2 * h + (c - b) + 4 ≤ 6 * 2 ^ e ∧
    (PeriodFrom (d (b + 1)) 0 (2 * 2 ^ e) → 2 * h + (c - b) + 4 ≤ 2 * 2 ^ e) := by
  obtain ⟨even, cap⟩ := quiet_arrival_price hd clocks loss ab bc (Or.inr rfl)
    (next_clock hd clocks loss ab bc) quiet miss arr
  refine ⟨even, by omega, ?_⟩
  intro small
  have hbc := bc.1
  have per := period_between_whites hd clocks ab.2.1 small bc (c - 1) (by omega) (by omega)
  have bound := (quiet_arrival_price hd clocks loss ab bc (Or.inl rfl) per quiet miss arr).2
  omega

/-! ## 3. Second-interval gap spectrum and universal `c - b = 14` catch -/

/-- On every second interval `[b, c]` after a first loss, the closing wheel
`d (c - 1)` cannot have period `2^e`. -/
theorem second_interval_not_period_P {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c) :
    ¬ PeriodFrom (d (c - 1)) 0 (2 ^ e) := by
  intro hpc
  have hlt := ab.1
  have hbc := bc.1
  have hb1 : PeriodFrom (d (b + 1)) 0 (2 ^ e) := fun t _ => by
    have h1 := backCol_eq_strip hd bc.2.1 (c - (b + 1)) (by omega) (t + 2 ^ e)
    have h2 := backCol_eq_strip hd bc.2.1 (c - (b + 1)) (by omega) t
    rw [show c - (c - (b + 1)) = b + 1 by omega] at h1 h2
    rw [h1, h2]
    exact backCol_period (d (c - 1)) hpc (c - (b + 1)) t (Nat.zero_le _)
  have hq : PeriodFrom (d (b - 1)) 0 (2 ^ e) := fun t _ => by
    have h1 := step_b1 hd ab.2.1 (by omega) (t + 2 ^ e)
    have h2 := step_b1 hd ab.2.1 (by omega) t
    rw [show t + 2 ^ e + 1 = (t + 1) + 2 ^ e by omega,
        hb1 (t + 1) (Nat.zero_le _), hb1 t (Nat.zero_le _)] at h1
    rw [h2] at h1
    exact Bool.xor_left_inj.mp h1.symm
  have ha1 : d (a + 1) (0 + 2 ^ e) = d (a + 1) 0 := by
    have room := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1
    have h1 := backCol_eq_strip hd ab.2.1 (b - (a + 1)) (by omega) (0 + 2 ^ e)
    have h2 := backCol_eq_strip hd ab.2.1 (b - (a + 1)) (by omega) 0
    rw [show b - (b - (a + 1)) = a + 1 by omega] at h1 h2
    rw [h1, h2]
    exact backCol_period (d (b - 1)) hq (b - (a + 1)) 0 (Nat.zero_le _)
  rw [loss.flip] at ha1
  cases hv : d (a + 1) 0 <;> simp [hv] at ha1

/-- Width `c - b = 5` is impossible for every `e ≥ 1` because `backCol y 3 ≡ 1`
forces `y` to alternate with period `2 ≤ 2^e`. -/
theorem second_interval_gap_not_5_of_pos {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c : Nat} (he : 1 ≤ e)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c) :
    c - b ≠ 5 := by
  intro h5
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab 0
  obtain ⟨_, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  have hflip : ∀ t, d (c - 1) (t + 1) = !(d (c - 1) t) := fun t => by
    have h := backCol_eq_strip hd bc.2.1 3 (by omega) t
    rw [show c - 3 = b + 2 by omega, hb2 t, (backCol_explicit_two_to_five _ t).2.1] at h
    cases hv : d (c - 1) t <;> cases hw : d (c - 1) (t + 1) <;> simp [hv, hw] at h ⊢
  have hp2 : PeriodFrom (d (c - 1)) 0 2 := fun t _ => by
    rw [show t + 2 = (t + 1) + 1 by omega, hflip (t + 1), hflip t, Bool.not_not]
  have hpP : PeriodFrom (d (c - 1)) 0 (2 ^ e) := fun t _ => by
    have h := period_mul_add (d (c - 1)) hp2 (2 ^ (e - 1)) t
    have hpow : 2 ^ (e - 1) * 2 = 2 ^ e := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
    rwa [hpow] at h
  exact second_interval_not_period_P hd clocks loss ab bc hpP

/-! Bitset de Bruijn pruning for even black-wheel layers `backCol y (2 * m) ≡ true`. -/

private noncomputable def initBlackMask (m : Nat) : Nat :=
  (List.range (2 ^ m)).foldl
    (fun acc w => if (backVecPair w (2 * m)).1.testBit 0 then acc ||| (1 <<< w) else acc) 0

private def pruneStep (m mask : Nat) : Nat :=
  let half := 2 ^ (m - 1)
  (List.range (2 ^ m)).foldl (fun acc w =>
    let hasPrev := (mask.testBit (2 * (w % half))) || (mask.testBit (2 * (w % half) + 1))
    let hasNext := (mask.testBit (w / 2)) || (mask.testBit (w / 2 + half))
    if mask.testBit w && hasPrev && hasNext then acc ||| (1 <<< w) else acc) 0

private def pruneIter (m : Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | k + 1, mask => pruneIter m k (pruneStep m mask)

private theorem testBit_one_ne_zero {n : Nat} (hn : n ≠ 0) : (1 : Nat).testBit n = false :=
  Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem testBit_foldl_or (P : Nat → Bool) :
    ∀ (xs : List Nat) (acc j : Nat),
      (xs.foldl (fun a w => if P w then a ||| (1 <<< w) else a) acc).testBit j =
        (acc.testBit j || (xs.any (fun w => Nat.beq w j && P w)))
  | [], acc, j => by simp
  | x :: xs, acc, j => by
    simp only [List.foldl_cons, List.any_cons]
    rw [testBit_foldl_or P xs]
    by_cases hp : P x = true
    · simp only [hp, ↓reduceIte, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hxj : x = j
      · subst hxj; simp [Nat.beq_refl]
      · have hne : Nat.beq x j = false := by
          cases h : Nat.beq x j
          · rfl
          · exact absurd (Nat.beq_eq.mp h) hxj
        have hlt : (decide (x ≤ j) && (1 : Nat).testBit (j - x)) = false := by
          by_cases hle : x ≤ j
          · simp [hle, testBit_one_ne_zero (show j - x ≠ 0 by omega)]
          · simp [hle]
        simp [hne, hlt]
    · have hpf : P x = false := Bool.eq_false_iff.mpr hp
      simp [hpf]

private theorem testBit_initBlackMask (m w : Nat) (hw : w < 2 ^ m) :
    (initBlackMask m).testBit w = (backVecPair w (2 * m)).1.testBit 0 := by
  unfold initBlackMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hp : (backVecPair w (2 * m)).1.testBit 0
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨x, _, hxb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hxb
    rw [hxb.1, hp] at hxb; exact Bool.noConfusion hxb.2
  · exact List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw, by simp [Nat.beq_refl, hp]⟩

private theorem testBit_pruneStep (m mask w : Nat) (hw : w < 2 ^ m) :
    (pruneStep m mask).testBit w =
      (mask.testBit w &&
        (mask.testBit (2 * (w % 2 ^ (m - 1))) || mask.testBit (2 * (w % 2 ^ (m - 1)) + 1)) &&
        (mask.testBit (w / 2) || mask.testBit (w / 2 + 2 ^ (m - 1)))) := by
  unfold pruneStep
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or]
  let P := fun x =>
    mask.testBit x &&
      (mask.testBit (2 * (x % 2 ^ (m - 1))) || mask.testBit (2 * (x % 2 ^ (m - 1)) + 1)) &&
      (mask.testBit (x / 2) || mask.testBit (x / 2 + 2 ^ (m - 1)))
  change (List.range (2 ^ m)).any (fun x => Nat.beq x w && P x) = P w
  cases hp : P w
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨x, _, hxb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hxb
    rw [hxb.1, hp] at hxb; exact Bool.noConfusion hxb.2
  · exact List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw, by simp [Nat.beq_refl, hp]⟩

private theorem win_prev_eq (y : Column) {m : Nat} (hm : 1 ≤ m) (t : Nat) :
    win y m t = 2 * (win y m (t + 1) % 2 ^ (m - 1)) + (y t).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [win, testBit_pack]
  have hmul : ∀ n (b : Bool), (2 * n + b.toNat).testBit 0 = b ∧
      ∀ k, (2 * n + b.toNat).testBit (k + 1) = n.testBit k := fun n b => by
    constructor
    · rw [Nat.testBit_zero]; cases b <;> simp <;> omega
    · intro k; rw [Nat.testBit_succ]; cases b <;> simp [show (2 * n + 1) / 2 = n by omega]
  cases i with
  | zero =>
    rw [(hmul _ _).1]
    simp [show 0 < m by omega]
  | succ i =>
    rw [(hmul _ _).2 i, Nat.testBit_mod_two_pow, win, testBit_pack]
    by_cases hi : i + 1 < m
    · have him : i < m - 1 := by omega
      have him2 : i < m := by omega
      simp [hi, him, him2, show t + (i + 1) = t + 1 + i by omega]
    · have him : ¬ (i < m - 1) := by omega
      simp [hi, him]

private theorem win_next_eq (y : Column) {m : Nat} (hm : 1 ≤ m) (t : Nat) :
    win y m (t + 1) = win y m t / 2 + (y (t + m)).toNat * 2 ^ (m - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hdiv : win y m t / 2 < 2 ^ (m - 1) := by
    have hlt := win_lt y m t
    have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    omega
  have hor : ∀ (a : Nat) (b : Bool), a < 2 ^ (m - 1) →
      (a + b.toNat * 2 ^ (m - 1)).testBit i =
        if i < m - 1 then a.testBit i
        else if i = m - 1 then b else false := fun a b ha => by
    cases b with
    | false =>
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      by_cases hi : i < m - 1
      · simp [hi]
      · have hlt : a < 2 ^ i :=
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hi, Nat.testBit_lt_two_pow hlt]
    | true =>
      simp only [Bool.toNat_true, Nat.one_mul]
      by_cases hi : i < m - 1
      · simp only [hi, ↓reduceIte]
        have hmod := Nat.testBit_mod_two_pow (a + 2 ^ (m - 1)) (m - 1) i
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha] at hmod
        simpa [hi] using hmod.symm
      · by_cases heq : i = m - 1
        · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha]
          decide
        · simp only [hi, heq, ↓reduceIte]
          have hlt : a + 2 ^ (m - 1) < 2 ^ i := by
            have hp : 2 ^ (m - 1) * 2 ≤ 2 ^ i := by
              rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
            omega
          exact Nat.testBit_lt_two_pow hlt
  rw [hor _ _ hdiv, win, testBit_pack,
      show win y m t / 2 = win y m t >>> 1 from (Nat.shiftRight_eq_div_pow _ 1).symm,
      Nat.testBit_shiftRight, win, testBit_pack]
  by_cases hi : i < m - 1
  · simp [hi, show i < m by omega, show 1 + i < m by omega, show t + 1 + i = t + (1 + i) by omega]
  · by_cases heq : i = m - 1
    · subst heq; simp [show m - 1 < m by omega, show t + 1 + (m - 1) = t + m by omega]
    · simp [hi, heq, show ¬ i < m by omega]

private theorem pruneIter_mem {y : Column} {m P : Nat} (hm : 1 ≤ m) (hP : 0 < P)
    (hper : PeriodFrom y 0 P) (hblack : ∀ t, backCol y (2 * m) t = true) :
    ∀ k t, (pruneIter m k (initBlackMask m)).testBit (win y m t) = true := by
  intro k; induction k with
  | zero =>
    intro t
    rw [pruneIter, testBit_initBlackMask m _ (win_lt y m t)]
    have hsp := (backVecPair_spec y (m - 1) t (2 * m)).1 0 (by omega)
    rw [Nat.sub_add_cancel hm, Nat.add_zero, hblack t] at hsp
    exact hsp
  | succ k ih =>
    intro t
    have hprev_t : win y m (t + P - 1) =
        2 * (win y m t % 2 ^ (m - 1)) + (y (t + P - 1)).toNat := by
      have h := win_prev_eq y hm (t + P - 1)
      have hwin_eq : win y m (t + P - 1 + 1) = win y m t := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [win, win, testBit_pack, testBit_pack]
        by_cases hi : i < m
        · simp only [hi, decide_true, Bool.true_and,
            show t + P - 1 + 1 + i = (t + i) + P by omega]
          exact hper (t + i) (Nat.zero_le _)
        · simp [hi]
      rwa [hwin_eq] at h
    have hstep : ∀ mask, (∀ u, mask.testBit (win y m u) = true) →
        ∀ u, (pruneStep m mask).testBit (win y m u) = true := by
      intro mask hmask u
      rw [testBit_pruneStep m mask _ (win_lt y m u), hmask u, Bool.true_and]
      have h1 : (mask.testBit (2 * (win y m u % 2 ^ (m - 1))) ||
          mask.testBit (2 * (win y m u % 2 ^ (m - 1)) + 1)) = true := by
        have hpr := hmask (u + P - 1)
        have heq : win y m (u + P - 1) =
            2 * (win y m u % 2 ^ (m - 1)) + (y (u + P - 1)).toNat := by
          have h := win_prev_eq y hm (u + P - 1)
          have hwe : win y m (u + P - 1 + 1) = win y m u := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [win, win, testBit_pack, testBit_pack]
            by_cases hi : i < m
            · simp only [hi, decide_true, Bool.true_and,
                show u + P - 1 + 1 + i = (u + i) + P by omega]
              exact hper (u + i) (Nat.zero_le _)
            · simp [hi]
          rwa [hwe] at h
        rw [heq] at hpr
        cases hv : y (u + P - 1) <;> simp [hv] at hpr ⊢ <;> simp [hpr]
      have h2 : (mask.testBit (win y m u / 2) ||
          mask.testBit (win y m u / 2 + 2 ^ (m - 1))) = true := by
        have hnx := hmask (u + 1)
        rw [win_next_eq y hm u] at hnx
        cases hv : y (u + m) <;> simp [hv] at hnx ⊢ <;> simp [hnx]
      rw [h1, h2]; rfl
    clear hprev_t
    have hcomm : ∀ n mask, pruneIter m n (pruneStep m mask) = pruneStep m (pruneIter m n mask) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn => intro mask; exact ihn (pruneStep m mask)
    rw [pruneIter, hcomm]
    exact hstep _ ih t

private theorem mask_g6_empty : pruneIter 2 1 (initBlackMask 2) = 0 := by decide +kernel
private theorem mask_g10_empty : pruneIter 4 2 (initBlackMask 4) = 0 := by decide +kernel
private theorem mask_g18_empty : pruneIter 8 7 (initBlackMask 8) = 0 := by decide +kernel
private theorem mask_g22_empty : pruneIter 10 5 (initBlackMask 10) = 0 := by decide +kernel

private theorem exclude_even_g2 {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c m steps : Nat} (hm : 1 ≤ m)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (hempty : pruneIter m steps (initBlackMask m) = 0) :
    c - b ≠ 2 * m + 2 := by
  intro heq
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab 0
  obtain ⟨_, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  have hper := next_clock hd clocks loss ab bc
  have hbl : ∀ t, backCol (d (c - 1)) (2 * m) t = true := fun t => by
    have h := backCol_eq_strip hd bc.2.1 (2 * m) (by omega) t
    rw [show c - 2 * m = b + 2 by omega, hb2 t] at h; exact h.symm
  have hmem := pruneIter_mem hm (by have := Nat.two_pow_pos e; omega) hper hbl steps 0
  rw [hempty, Nat.zero_testBit] at hmem
  exact Bool.noConfusion hmem

/-- Second-interval widths `6`, `10`, `18`, and `22` are impossible at every
exponent `e`, whether or not the clock doubles at `b`. -/
theorem second_interval_gap_not_6_10_18_22 {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c) :
    c - b ≠ 6 ∧ c - b ≠ 10 ∧ c - b ≠ 18 ∧ c - b ≠ 22 :=
  ⟨exclude_even_g2 hd clocks (m := 2) (steps := 1) (by omega) loss ab bc mask_g6_empty,
   exclude_even_g2 hd clocks (m := 4) (steps := 2) (by omega) loss ab bc mask_g10_empty,
   exclude_even_g2 hd clocks (m := 8) (steps := 7) (by omega) loss ab bc mask_g18_empty,
   exclude_even_g2 hd clocks (m := 10) (steps := 5) (by omega) loss ab bc mask_g22_empty⟩

private noncomputable def g14Mask : Nat := pruneIter 6 3 (initBlackMask 6)

private noncomputable def g14Check : Bool :=
  (List.range 256).all fun w8 =>
    let e0 := w8 % 64
    let e1 := (w8 / 2) % 64
    let e2 := w8 / 4
    if g14Mask.testBit e0 && g14Mask.testBit e1 && g14Mask.testBit e2 then
      if dryCheck (w8 % 128) 7 then
        let b1_0 := (backVecPair (w8 % 128) 13).1.testBit 0
        let b1_1 := (backVecPair (w8 / 2) 13).1.testBit 0
        let q0 := xor b1_0 b1_1
        (List.range 2).all fun b8 =>
          let e3 := (w8 / 8) + 32 * b8
          if g14Mask.testBit e3 then
            let b1_2 := (backVecPair (w8 / 4 + 64 * b8) 13).1.testBit 0
            let q1 := xor b1_1 b1_2
            !q0 && q1
          else true
      else true
    else true

private theorem g14Check_true : g14Check = true := by decide +kernel

/-- Whenever `c - b = 14` after any first clock loss, every single date `s`
catches either in `[a, b]` or in `[b, c]`: every dry row on `[b, b + 14]`
forces `d (b - 1) s = false` and `d (b - 1) (s + 1) = true`, closing `010` on
`[b - 4, b - 2] ⊆ [a, b]`. -/
theorem second_interval_gap_14_single_catch {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b c s : Nat}
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (h14 : c - b = 14) :
    Catch d a b s ∨ Catch d b c s := by
  by_cases hbc : Catch d b c s
  · exact Or.inr hbc
  left
  obtain ⟨lt, ne⟩ := fl_ne_and_lt hd clocks loss ab s
  obtain ⟨_, hb2⟩ := geometry hd clocks ab.2.1 bc.2.1 bc.1 lt ne
  have hgap_a : a + 5 ≤ b := (firstLoss_gap_bounds hd clocks loss ab).1
  have hper := next_clock hd clocks loss ab bc
  have hbl : ∀ t, backCol (d (c - 1)) 12 t = true := fun t => by
    have h := backCol_eq_strip hd bc.2.1 12 (by omega) t
    rw [show c - 12 = b + 2 by omega, hb2 t] at h; exact h.symm
  have hmem := pruneIter_mem (m := 6) (by omega) (by have := Nat.two_pow_pos e; omega)
    hper hbl 3
  let y := d (c - 1)
  let w8 := win y 8 s
  have hw8_lt : w8 < 256 := win_lt y 8 s
  have he0 : w8 % 64 = win y 6 s := by
    change win y 8 s % 2 ^ 6 = win y 6 s
    have h1 := win_mod y 7 s; have h2 := win_mod y 6 s
    rw [← h2, ← h1]; simp [Nat.mod_mod_of_dvd _ (show 2 ^ 6 ∣ 2 ^ 7 by decide)]
  have he1 : (w8 / 2) % 64 = win y 6 (s + 1) := by
    change (win y 8 s / 2) % 2 ^ 6 = win y 6 (s + 1)
    rw [win_div y 7 s]; exact win_mod y 6 (s + 1)
  have he2 : w8 / 4 = win y 6 (s + 2) := by
    change win y 8 s / 4 = win y 6 (s + 2)
    rw [show win y 8 s / 4 = (win y 8 s / 2) / 2 by omega, win_div y 7 s, win_div y 6 (s + 1)]
  have hw7_0 : w8 % 128 = win y 7 s := win_mod y 7 s
  have hw7_1 : w8 / 2 = win y 7 (s + 1) := win_div y 7 s
  have hw7_2 : w8 / 4 + 64 * (y (s + 8)).toNat = win y 7 (s + 2) := by
    have h := win_next_eq y (m := 7) (by omega) (s + 1)
    rw [show s + 1 + 1 = s + 2 by omega, show s + 1 + 7 = s + 8 by omega, ← hw7_1] at h
    rw [h, Nat.mul_comm]; omega
  have hlive : Live (source d c s) 7 := miss_dry hd bc.2.1 (by omega) hbc
  have hdry7 : dryCheck (w8 % 128) 7 = true := by
    rw [hw7_0]
    have hwin_eq : win (source d c s) 7 0 = win y 7 s := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [win, win, testBit_pack, testBit_pack]
      by_cases hi : i < 7 <;> simp [hi, source, y]
    rw [← hwin_eq]; exact check_live (n := 6) hlive
  have hb1_vec (u : Nat) : (backVecPair (win y 7 u) 13).1.testBit 0 = d (b + 1) u := by
    have h1 := (backVecPair_spec y 6 u 13).1 0 (by omega)
    rw [Nat.add_zero] at h1
    have h2 := backCol_eq_strip hd bc.2.1 13 (by omega) u
    rw [show c - 13 = b + 1 by omega] at h2
    exact h1.trans h2.symm
  have hok := List.all_eq_true.mp g14Check_true w8 (List.mem_range.mpr hw8_lt)
  dsimp only at hok
  have hm0 : g14Mask.testBit (w8 % 64) = true := he0 ▸ hmem s
  have hm1 : g14Mask.testBit ((w8 / 2) % 64) = true := he1 ▸ hmem (s + 1)
  have hm2 : g14Mask.testBit (w8 / 4) = true := he2 ▸ hmem (s + 2)
  rw [hm0, hm1, hm2, Bool.true_and, Bool.true_and, ite_eq_left rfl, ite_eq_left hdry7] at hok
  have hb8_lt : (y (s + 8)).toNat < 2 := by cases y (s + 8) <;> decide
  have hok2 := List.all_eq_true.mp hok (y (s + 8)).toNat (List.mem_range.mpr hb8_lt)
  have he3 : w8 / 8 + 32 * (y (s + 8)).toNat = win y 6 (s + 3) := by
    have hdiv3 : w8 / 8 = win y 6 (s + 2) / 2 := by
      rw [← he2]; omega
    rw [hdiv3, win_next_eq y (m := 6) (by omega) (s + 2),
        show s + 2 + 6 = s + 8 by omega, Nat.mul_comm]
  have hm3 : g14Mask.testBit (w8 / 8 + 32 * (y (s + 8)).toNat) = true :=
    he3 ▸ hmem (s + 3)
  rw [ite_eq_left hm3, hw7_0, hw7_1, hw7_2, hb1_vec s, hb1_vec (s + 1), hb1_vec (s + 2)] at hok2
  have hq0 : xor (d (b + 1) s) (d (b + 1) (s + 1)) = d (b - 1) s := by
    rw [step_b1 hd ab.2.1 (by omega) s]
    cases d (b - 1) s <;> cases d (b + 1) s <;> rfl
  have hq1 : xor (d (b + 1) (s + 1)) (d (b + 1) (s + 2)) = d (b - 1) (s + 1) := by
    rw [step_b1 hd ab.2.1 (by omega) (s + 1)]
    cases d (b - 1) (s + 1) <;> cases d (b + 1) (s + 1) <;> rfl
  rw [hq0, hq1, Bool.and_eq_true, Bool.not_eq_true'] at hok2
  obtain ⟨hq_s0, hq_s1⟩ := hok2
  have hb_m2 : d (b - 2) s = false := by
    rw [backCol_eq_strip hd ab.2.1 2 (by omega) s, (backCol_explicit_two_to_five _ s).1, hq_s0]
  have hb_m3 : d (b - 3) s = true := by
    rw [backCol_eq_strip hd ab.2.1 3 (by omega) s,
        (backCol_explicit_two_to_five _ s).2.1, hq_s0, hq_s1]; rfl
  have hb_m4 : d (b - 4) s = false := by
    rw [backCol_eq_strip hd ab.2.1 4 (by omega) s,
        (backCol_explicit_two_to_five _ s).2.2.1, hq_s0, hq_s1]; rfl
  refine ⟨b - 4, 1, by omega, by omega, by decide, hb_m4, ?_, ?_⟩
  · intro u hu; rw [show u = 0 by omega, show b - 4 + 1 + 0 = b - 3 by omega]; exact hb_m3
  · rw [show b - 4 + 1 + 1 = b - 2 by omega]; exact hb_m2

/-! ## 4. Adaptive carry-branching soundness and exclusion of `0x04800000` -/

/-- Exact column evolution from tick `ts` through tick `T - 1` (bit `t` is tick `t`),
given previous two columns `p2`, `p1` and carry bit `c0` at tick `ts`. -/
def scanColRange (p2 p1 : Nat) (c0 : Bool) (ts : Nat) : Nat → Nat
  | 0 => if c0 then 1 <<< ts else 0
  | n + 1 =>
    let prev := scanColRange p2 p1 c0 ts n
    let t := ts + n
    let bit := xor (p2.testBit t) (p1.testBit t || prev.testBit t)
    if bit then prev ||| (1 <<< (t + 1)) else prev

private theorem scanColRange_testBit (p2 p1 : Nat) (c0 : Bool) (ts : Nat) :
    ∀ n u,
      (u = ts → (scanColRange p2 p1 c0 ts n).testBit u = c0) ∧
      (ts + n < u → (scanColRange p2 p1 c0 ts n).testBit u = false) ∧
      (∀ t, ts ≤ t → t < ts + n →
        (scanColRange p2 p1 c0 ts n).testBit (t + 1) =
          xor (p2.testBit t) (p1.testBit t || (scanColRange p2 p1 c0 ts n).testBit t))
  | 0 => fun u => by
    refine ⟨fun hu => ?_, fun hlt => ?_, fun t h1 h2 => by omega⟩
    · subst hu; cases c0 <;> simp [scanColRange, Nat.testBit_shiftLeft]
    · cases c0
      · simp [scanColRange]
      · simp [scanColRange, Nat.testBit_shiftLeft, testBit_one_ne_zero (show u - ts ≠ 0 by omega)]
  | n + 1 => fun u => by
    have ih := scanColRange_testBit p2 p1 c0 ts n
    let prev := scanColRange p2 p1 c0 ts n
    let t0 := ts + n
    let b := xor (p2.testBit t0) (p1.testBit t0 || prev.testBit t0)
    have hstep (j : Nat) :
        (scanColRange p2 p1 c0 ts (n + 1)).testBit j =
          if j = t0 + 1 then b else prev.testBit j := by
      change (if b then prev ||| (1 <<< (t0 + 1)) else prev).testBit j = _
      cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hj : j = t0 + 1
        · subst hj; rw [ite_eq_left rfl]; exact (ih (t0 + 1)).2.1 (by omega)
        · simp [hj]
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hj : j = t0 + 1
        · subst hj; simp
        · have hbit : (decide (t0 + 1 ≤ j) && (1 : Nat).testBit (j - (t0 + 1))) = false := by
            by_cases hle : t0 + 1 ≤ j
            · simp [hle, testBit_one_ne_zero (show j - (t0 + 1) ≠ 0 by omega)]
            · simp [hle]
          simp [hj, hbit]
    refine ⟨fun hu => ?_, fun hlt => ?_, fun t h1 h2 => ?_⟩
    · rw [hstep u, ite_eq_right (by omega)]; exact (ih u).1 hu
    · rw [hstep u, ite_eq_right (by omega)]; exact (ih u).2.1 (by omega)
    · by_cases heq : t = t0
      · subst heq
        rw [hstep (t0 + 1), ite_eq_left rfl, hstep t0, ite_eq_right (by omega)]
      · rw [hstep (t + 1), ite_eq_right (by omega), hstep t, ite_eq_right (by omega)]
        exact (ih 0).2.2 t h1 (by omega)

private theorem scanColRange_eq_strip {d : Nat → Column} (hd : Recurrence d)
    {i t0 len ts : Nat} {p2 p1 : Nat} {c0 : Bool} (hts : ts < len)
    (hp2 : ∀ t, ts ≤ t → t < len → p2.testBit t = d i (t0 + t))
    (hp1 : ∀ t, ts ≤ t → t < len → p1.testBit t = d (i + 1) (t0 + t))
    (hc0 : d (i + 2) (t0 + ts) = c0) :
    ∀ t, ts ≤ t → t < len →
      (scanColRange p2 p1 c0 ts (len - 1 - ts)).testBit t = d (i + 2) (t0 + t) := by
  intro t h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, t = ts + k := ⟨t - ts, by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero, (scanColRange_testBit p2 p1 c0 ts (len - 1 - ts) ts).1 rfl, hc0]
  | succ k ih =>
    have hrec := (scanColRange_testBit p2 p1 c0 ts (len - 1 - ts) 0).2.2 (ts + k)
      (by omega) (by omega)
    rw [show ts + (k + 1) = (ts + k) + 1 by omega, hrec,
        hp2 (ts + k) (by omega) (by omega), hp1 (ts + k) (by omega) (by omega),
        ih (by omega) (by omega), show t0 + (ts + k + 1) = (t0 + (ts + k)) + 1 by omega]
    exact (hd.2.2 i (t0 + (ts + k))).symm

/-- Sound adaptive carry-branching evaluator (`SmartCarry`): returns `true` only
when every reachable carry branch through `rem` additional columns closes a
reset at tick `len - 1`. -/
noncomputable def smartCarry (len : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | rem + 1, budget, ts, st, p2, p1 =>
    if len ≤ ts + 1 then false
    else if p1.testBit ts then
      let forced := !(p2.testBit ts)
      let nts := ts + 1
      let nxt := scanColRange p2 p1 forced nts (len - 1 - nts)
      match dfaNext st (nxt.testBit (len - 1)) with
      | none => true
      | some nst => smartCarry len rem budget nts nst p1 nxt
    else if budget = 0 then false
    else
      let stepBranch (c0 : Bool) :=
        let nxt := scanColRange p2 p1 c0 ts (len - 1 - ts)
        match dfaNext st (nxt.testBit (len - 1)) with
        | none => true
        | some nst => smartCarry len rem (budget - 1) ts nst p1 nxt
      stepBranch false && stepBranch true

/-- Soundness of `smartCarry`: whenever `smartCarry` returns `true` from column
`k` (with `k + rem` within `[a, b]`), date `t0 + len - 1` catches inside `[a, b]`. -/
theorem smartCarry_sound {d : Nat → Column} (hd : Recurrence d)
    {a b t0 len : Nat} (wa : White d a) (hlen : 1 ≤ len) :
    ∀ (rem budget ts st p2 p1 k : Nat),
      1 ≤ k →
      a + k + rem ≤ b →
      ts < len →
      (∀ t, ts ≤ t → t < len → p2.testBit t = d (a + k - 1) (t0 + t)) →
      (∀ t, ts ≤ t → t < len → p1.testBit t = d (a + k) (t0 + t)) →
      dfaInv st (trailingOnes (fun i => d i (t0 + len - 1)) a k) →
      smartCarry len rem budget ts st p2 p1 = true →
      Catch d a b (t0 + len - 1) := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; dsimp [smartCarry] at h; exact Bool.noConfusion h
  | succ rem ih =>
    intro budget ts st p2 p1 k hk hroom hts hp2 hp1 hinv hsc
    apply Classical.byContradiction
    intro hnc
    dsimp only [smartCarry] at hsc
    by_cases hlt : len ≤ ts + 1
    · rw [ite_eq_left hlt] at hsc; exact Bool.noConfusion hsc
    rw [ite_eq_right hlt] at hsc
    have hts1 : ts + 1 < len := by omega
    have hstep_i : a + k - 1 + 1 = a + k ∧ a + k - 1 + 2 = a + k + 1 := ⟨by omega, by omega⟩
    by_cases hp1t : p1.testBit ts = true
    · rw [ite_eq_left hp1t] at hsc
      have hf : d (a + k + 1) (t0 + (ts + 1)) = !(p2.testBit ts) := by
        have h := hd.2.2 (a + k - 1) (t0 + ts)
        rw [hstep_i.1, hstep_i.2] at h
        rw [show t0 + (ts + 1) = (t0 + ts) + 1 by omega, h,
            ← hp2 ts (Nat.le_refl _) hts, ← hp1 ts (Nat.le_refl _) hts, hp1t]
        simp
      have hcol := scanColRange_eq_strip (i := a + k - 1) (t0 := t0) (len := len) (ts := ts + 1)
        (c0 := !(p2.testBit ts)) hd hts1 (fun t h1 h2 => hp2 t (by omega) h2)
        (fun t h1 h2 => by rw [hstep_i.1]; exact hp1 t (by omega) h2)
        (by rw [hstep_i.2]; exact hf)
      have hlast : (scanColRange p2 p1 (!(p2.testBit ts)) (ts + 1) (len - 1 - (ts + 1))).testBit
          (len - 1) = d (a + k + 1) (t0 + len - 1) := by
        have h := hcol (len - 1) (by omega) (by omega)
        rw [hstep_i.2, show t0 + (len - 1) = t0 + len - 1 by omega] at h; exact h
      obtain ⟨nst, hdfa, hninv⟩ := dfaNext_sound k wa (by omega) hnc hinv
      rw [← hlast] at hdfa
      rw [hdfa] at hsc
      exact hnc (ih budget (ts + 1) nst p1
        (scanColRange p2 p1 (!(p2.testBit ts)) (ts + 1) (len - 1 - (ts + 1))) (k + 1)
        (by omega) (by omega) hts1
        (fun t h1 h2 => by rw [show a + (k + 1) - 1 = a + k by omega]; exact hp1 t (by omega) h2)
        (fun t h1 h2 => by
          have h := hcol t h1 h2; rw [hstep_i.2] at h; exact h)
        hninv hsc)
    · rw [ite_eq_right hp1t] at hsc
      by_cases hb0 : budget = 0
      · rw [ite_eq_left hb0] at hsc; exact Bool.noConfusion hsc
      rw [ite_eq_right hb0, Bool.and_eq_true] at hsc
      let c0 := d (a + k + 1) (t0 + ts)
      have hcol := scanColRange_eq_strip (i := a + k - 1) (t0 := t0) (len := len) (ts := ts)
        (c0 := c0) hd hts hp2 (fun t h1 h2 => by rw [hstep_i.1]; exact hp1 t h1 h2)
        (by rw [hstep_i.2])
      have hlast : (scanColRange p2 p1 c0 ts (len - 1 - ts)).testBit (len - 1) =
          d (a + k + 1) (t0 + len - 1) := by
        have h := hcol (len - 1) (by omega) (by omega)
        rw [hstep_i.2, show t0 + (len - 1) = t0 + len - 1 by omega] at h; exact h
      obtain ⟨nst, hdfa, hninv⟩ := dfaNext_sound k wa (by omega) hnc hinv
      rw [← hlast] at hdfa
      have hbr : (match dfaNext st
          ((scanColRange p2 p1 c0 ts (len - 1 - ts)).testBit (len - 1)) with
        | none => true
        | some nst => smartCarry len rem (budget - 1) ts nst p1
            (scanColRange p2 p1 c0 ts (len - 1 - ts))) = true := by
        cases hc : c0
        · exact hsc.1
        · exact hsc.2
      rw [hdfa] at hbr
      exact hnc (ih (budget - 1) ts nst p1 (scanColRange p2 p1 c0 ts (len - 1 - ts)) (k + 1)
        (by omega) (by omega) hts
        (fun t h1 h2 => by rw [show a + (k + 1) - 1 = a + k by omega]; exact hp1 t h1 h2)
        (fun t h1 h2 => by have h := hcol t h1 h2; rw [hstep_i.2] at h; exact h)
        hninv hbr)

private noncomputable def evalSide32 (ent q6 W budget : Nat) : Bool :=
  let c2 := (1 <<< 32) - 1
  let c3 := scanColRange ent c2 (q6.testBit 0) 0 31
  let c4 := scanColRange c2 c3 (q6.testBit 1) 0 31
  let c5 := scanColRange c3 c4 (q6.testBit 2) 0 31
  let c6 := scanColRange c4 c5 (q6.testBit 3) 0 31
  let c7 := scanColRange c5 c6 (q6.testBit 4) 0 31
  let c8 := scanColRange c6 c7 (q6.testBit 5) 0 31
  let cols := [ent, c2, c3, c4, c5, c6, c7, c8]
  match cols.foldl (fun ost col => ost.bind fun st => dfaNext st (col.testBit 31)) (some 0) with
  | none => true
  | some st8 => smartCarry 32 (W - 8) budget 0 st8 c7 c8

private theorem pack6_spec (b0 b1 b2 b3 b4 b5 : Bool) :
    let q := b0.toNat + 2 * b1.toNat + 4 * b2.toNat +
             8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat
    q < 64 ∧ q.testBit 0 = b0 ∧ q.testBit 1 = b1 ∧ q.testBit 2 = b2 ∧
    q.testBit 3 = b3 ∧ q.testBit 4 = b4 ∧ q.testBit 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem evalSide32_sound {d : Nat → Column} (hd : Recurrence d)
    {a b t0 ent W budget : Nat} (wa : White d a) (hb2 : ∀ t, d (a + 2) t = true)
    (hW : 8 ≤ W) (hroom : a + W ≤ b)
    (hent : ∀ t, t < 32 → ent.testBit t = d (a + 1) (t0 + t))
    (hall : (List.range 64).all (fun q6 => evalSide32 ent q6 W budget) = true) :
    Catch d a b (t0 + 31) := by
  apply Classical.byContradiction
  intro hnc
  let q6 :=
    (d (a + 3) t0).toNat + 2 * (d (a + 4) t0).toNat + 4 * (d (a + 5) t0).toNat +
    8 * (d (a + 6) t0).toNat + 16 * (d (a + 7) t0).toNat + 32 * (d (a + 8) t0).toNat
  have hps := pack6_spec (d (a + 3) t0) (d (a + 4) t0) (d (a + 5) t0)
    (d (a + 6) t0) (d (a + 7) t0) (d (a + 8) t0)
  have hq_lt : q6 < 64 := hps.1
  have hqb : q6.testBit 0 = d (a + 3) t0 ∧ q6.testBit 1 = d (a + 4) t0 ∧
      q6.testBit 2 = d (a + 5) t0 ∧ q6.testBit 3 = d (a + 6) t0 ∧
      q6.testBit 4 = d (a + 7) t0 ∧ q6.testBit 5 = d (a + 8) t0 := hps.2
  have hc2 : ∀ t, t < 32 → ((1 <<< 32) - 1).testBit t = d (a + 2) (t0 + t) := fun t ht => by
    rw [hb2]
    have hbit : ((2 ^ 32 - 1 : Nat).testBit t) = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
    simpa [Nat.shiftLeft_eq] using hbit
  let c2 := (1 <<< 32) - 1
  let c3 := scanColRange ent c2 (q6.testBit 0) 0 31
  let c4 := scanColRange c2 c3 (q6.testBit 1) 0 31
  let c5 := scanColRange c3 c4 (q6.testBit 2) 0 31
  let c6 := scanColRange c4 c5 (q6.testBit 3) 0 31
  let c7 := scanColRange c5 c6 (q6.testBit 4) 0 31
  let c8 := scanColRange c6 c7 (q6.testBit 5) 0 31
  have eq3 := scanColRange_eq_strip (i := a + 1) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => hent t ht) (fun t _ ht => hc2 t ht) hqb.1.symm
  have eq4 := scanColRange_eq_strip (i := a + 2) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => hc2 t ht) (fun t _ ht => eq3 t (Nat.zero_le _) ht) hqb.2.1.symm
  have eq5 := scanColRange_eq_strip (i := a + 3) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => eq3 t (Nat.zero_le _) ht)
    (fun t _ ht => eq4 t (Nat.zero_le _) ht) hqb.2.2.1.symm
  have eq6 := scanColRange_eq_strip (i := a + 4) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => eq4 t (Nat.zero_le _) ht)
    (fun t _ ht => eq5 t (Nat.zero_le _) ht) hqb.2.2.2.1.symm
  have eq7 := scanColRange_eq_strip (i := a + 5) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => eq5 t (Nat.zero_le _) ht)
    (fun t _ ht => eq6 t (Nat.zero_le _) ht) hqb.2.2.2.2.1.symm
  have eq8 := scanColRange_eq_strip (i := a + 6) (t0 := t0) (len := 32) (ts := 0)
    hd (by omega) (fun t _ ht => eq6 t (Nat.zero_le _) ht)
    (fun t _ ht => eq7 t (Nat.zero_le _) ht) hqb.2.2.2.2.2.symm
  obtain ⟨s1, h1, i1⟩ := dfaNext_sound 0 wa (by omega) hnc (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨s2, h2, i2⟩ := dfaNext_sound 1 wa (by omega) hnc i1
  obtain ⟨s3, h3, i3⟩ := dfaNext_sound 2 wa (by omega) hnc i2
  obtain ⟨s4, h4, i4⟩ := dfaNext_sound 3 wa (by omega) hnc i3
  obtain ⟨s5, h5, i5⟩ := dfaNext_sound 4 wa (by omega) hnc i4
  obtain ⟨s6, h6, i6⟩ := dfaNext_sound 5 wa (by omega) hnc i5
  obtain ⟨s7, h7, i7⟩ := dfaNext_sound 6 wa (by omega) hnc i6
  obtain ⟨s8, h8, i8⟩ := dfaNext_sound 7 wa (by omega) hnc i7
  have hok := List.all_eq_true.mp hall q6 (List.mem_range.mpr hq_lt)
  dsimp only [evalSide32, List.foldl_cons, List.foldl_nil, Option.bind] at hok
  rw [hent 31 (by omega), hc2 31 (by omega),
      eq3 31 (Nat.zero_le _) (by omega), eq4 31 (Nat.zero_le _) (by omega),
      eq5 31 (Nat.zero_le _) (by omega), eq6 31 (Nat.zero_le _) (by omega),
      eq7 31 (Nat.zero_le _) (by omega), eq8 31 (Nat.zero_le _) (by omega)] at hok
  change (match (((((((dfaNext 0 (d (a + 1) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 2) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 3) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 4) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 5) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 6) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 7) (t0 + 31))).bind fun st =>
      dfaNext st (d (a + 8) (t0 + 31)) with
    | none => true
    | some st8 => smartCarry 32 (W - 8) budget 0 st8 c7 c8) = true at hok
  rw [Nat.add_zero] at h1
  rw [show a + 1 + 1 = a + 2 by omega] at h2
  rw [show a + 2 + 1 = a + 3 by omega] at h3
  rw [show a + 3 + 1 = a + 4 by omega] at h4
  rw [show a + 4 + 1 = a + 5 by omega] at h5
  rw [show a + 5 + 1 = a + 6 by omega] at h6
  rw [show a + 6 + 1 = a + 7 by omega] at h7
  rw [show a + 7 + 1 = a + 8 by omega] at h8
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Option.bind_some] at hok
  have hc := smartCarry_sound (b := b) (len := 32) hd wa (by omega) (W - 8) budget 0 s8 c7 c8 8
    (by omega) (by omega) (by omega)
    (fun t _ ht => eq7 t (Nat.zero_le _) ht)
    (fun t _ ht => eq8 t (Nat.zero_le _) ht)
    i8 hok
  exact hnc (by simpa using hc)

private theorem cert_comp_04800000 :
    (List.range 64).all (fun q6 => evalSide32 0xfb7fffff q6 12 4) = true := by
  decide +kernel

/-- The first 32-bit entrance history unresolved by the ordered-visit scan
(`0x04800000 = 0^23 1 00 1 0^5`) is excluded at every exponent `e ≥ 1`: its
complement side catches inside `[a, a + 12] ⊆ [a, b]` across all 64 initial
values on `a + 3 .. a + 8`. -/
theorem entrance_04800000_catches {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b t0 : Nat} (he : 1 ≤ e)
    (loss : FirstLoss d a e) (ab : NextWhite d a b)
    (hmatch : ∀ t, t < 32 → d (a + 1) (t0 + t) = (0x04800000 : Nat).testBit t) :
    Catch d a b (t0 + 31 + 2 ^ e) := by
  have hgap := firstLoss_gap_ge_21_of_pos hd clocks he loss ab
  have hb2 := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).1
  have hcomp : ∀ t, t < 32 → (0xfb7fffff : Nat).testBit t = d (a + 1) (t0 + 2 ^ e + t) := by
    intro t ht
    rw [show t0 + 2 ^ e + t = (t0 + t) + 2 ^ e by omega, loss.flip, hmatch t ht]
    have hchk : (List.range 32).all
        (fun i => (0xfb7fffff : Nat).testBit i == !((0x04800000 : Nat).testBit i)) = true := by
      decide +kernel
    simpa using List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  have hc := evalSide32_sound (b := b) (t0 := t0 + 2 ^ e) (W := 12) (budget := 4)
    hd loss.white hb2 (by omega) (by omega) hcomp cert_comp_04800000
  rwa [show t0 + 2 ^ e + 31 = t0 + 31 + 2 ^ e by omega] at hc

/-! ## 5. Infinite all-`k` closed-second-interval obstruction (`g2 = 8`, `P = 16^k`) -/

private def qInf (t : Nat) : Bool :=
  match t % 5 with
  | 0 => true
  | 3 => true
  | _ => false

private def qInfCol (j t : Nat) : Bool :=
  match j % 8, t % 5 with
  | 0, _ => false
  | 1, 0 | 1, 3 => true
  | 2, 0 | 2, 3 => true
  | 3, 0 | 3, 2 | 3, 3 | 3, 4 => true
  | 4, 0 | 4, 3 => true
  | 5, 0 | 5, 1 => true
  | 6, _ => true
  | 7, 1 | 7, 2 | 7, 3 => true
  | _, _ => false

private theorem qInfCol_step_all :
    (List.range 8).all (fun r => (List.range 5).all fun s =>
      qInfCol (r + 2) s == xor (qInfCol r (s + 1)) (qInfCol (r + 1) s || qInfCol r s)) = true := by
  decide +kernel

private theorem qInfCol_step (r s : Nat) (hr : r < 8) (hs : s < 5) :
    qInfCol (r + 2) s = xor (qInfCol r (s + 1)) (qInfCol (r + 1) s || qInfCol r s) := by
  have h1 := List.all_eq_true.mp qInfCol_step_all r (List.mem_range.mpr hr)
  have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
  exact beq_iff_eq.mp h2

private theorem qInfCol_mod (a b : Nat) : qInfCol a b = qInfCol (a % 8) (b % 5) := by
  unfold qInfCol; rw [Nat.mod_mod, Nat.mod_mod]

private theorem backCol_qInf (j t : Nat) : backCol qInf j t = qInfCol j t := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    match j with
    | 0 => simp [backCol, qInfCol]
    | 1 =>
      simp only [backCol, qInf, qInfCol]
      have hm : t % 5 < 5 := Nat.mod_lt t (by decide)
      rcases (show t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 by omega)
        with h | h | h | h | h <;> rw [h] <;> rfl
    | j + 2 =>
      dsimp only [backCol]
      rw [ih j (by omega) (t + 1), ih (j + 1) (by omega) t, ih j (by omega) t]
      have h1 : qInfCol (j + 2) t = qInfCol (j % 8 + 2) (t % 5) := by
        rw [qInfCol_mod (j + 2), qInfCol_mod (j % 8 + 2),
            show (j % 8 + 2) % 8 = (j + 2) % 8 by omega, Nat.mod_mod]
      have h2 : qInfCol j (t + 1) = qInfCol (j % 8) (t % 5 + 1) := by
        rw [qInfCol_mod j (t + 1), qInfCol_mod (j % 8) (t % 5 + 1),
            show (t % 5 + 1) % 5 = (t + 1) % 5 by omega, Nat.mod_mod]
      have h3 : qInfCol (j + 1) t = qInfCol (j % 8 + 1) (t % 5) := by
        rw [qInfCol_mod (j + 1), qInfCol_mod (j % 8 + 1),
            show (j % 8 + 1) % 8 = (j + 1) % 8 by omega, Nat.mod_mod]
      rw [h1, h2, h3, qInfCol_mod j t]
      exact (qInfCol_step (j % 8) (t % 5) (Nat.mod_lt j (by decide))
        (Nat.mod_lt t (by decide))).symm

private theorem dry_qInf (w : Nat) : Dry (row qInf) w := by
  rintro j n _ ⟨hmod, h0, hmid, hend⟩
  have hr (i : Nat) : row qInf i = decide (1 ≤ i % 8 ∧ i % 8 ≤ 6) := by
    unfold row
    rw [backCol_qInf]
    have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
    rcases (show i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 by omega)
      with h | h | h | h | h | h | h | h <;> simp [qInfCol, h]
  rw [hr] at h0 hend
  have h1 := hmid 0 (by omega)
  rw [hr] at h1
  have hj7 : j % 8 = 0 := by
    have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1
    omega
  have h6 : n = 6 := by
    rcases Nat.lt_trichotomy n 6 with hlt | heq | hgt
    · have hc := hend
      simp only [decide_eq_false_iff_not] at hc
      omega
    · exact heq
    · have hc := hmid 6 (by omega)
      rw [hr] at hc
      simp only [decide_eq_true_eq] at hc
      omega
  omega

/-- Closed `c - b = 8` boundary sequence of period `2 * 16^k` (`k ≥ 1`). -/
def g8Cycle (k t : Nat) : Bool :=
  let P := 16 ^ k
  let r := t % (2 * P)
  if r < P then
    if r = 0 then true
    else
      match (r - 1) % 5 with
      | 2 | 4 => true
      | _ => false
  else
    let u := r - P
    if u < 2 then false
    else if u = 2 then true
    else if u + 1 < P then decide (u % 2 = 0)
    else false

private theorem sixteen_pow_mod_five : ∀ k, 16 ^ k % 5 = 1
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, sixteen_pow_mod_five k]

private theorem sixteen_pow_ge (k : Nat) (hk : 1 ≤ k) : 16 ≤ 16 ^ k := by
  calc 16 = 16 ^ 1 := rfl
    _ ≤ 16 ^ k := Nat.pow_le_pow_right (by decide) hk

private theorem sixteen_pow_even (k : Nat) (hk : 1 ≤ k) : 16 ^ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

private theorem g8Cycle_period (k t : Nat) :
    g8Cycle k (t + 2 * 16 ^ k) = g8Cycle k t := by
  simp [g8Cycle, Nat.add_mod_right]

private theorem g8_at_zero {k : Nat} (hk : 1 ≤ k) : g8Cycle k 0 = true := by
  have hP := sixteen_pow_ge k hk
  dsimp only [g8Cycle]; rw [Nat.zero_mod, ite_eq_left (by omega), ite_eq_left rfl]

private theorem g8_at_lo {k x : Nat} (h1 : 1 ≤ x) (h2 : x < 16 ^ k) :
    g8Cycle k x = match (x - 1) % 5 with | 2 | 4 => true | _ => false := by
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left h2, ite_eq_right (by omega)]

private theorem g8_at_p0 {k : Nat} (hk : 1 ≤ k) : g8Cycle k (16 ^ k) = false := by
  have hP := sixteen_pow_ge k hk
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem g8_at_p1 {k : Nat} (hk : 1 ≤ k) : g8Cycle k (16 ^ k + 1) = false := by
  have hP := sixteen_pow_ge k hk
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem g8_at_p2 {k : Nat} (hk : 1 ≤ k) : g8Cycle k (16 ^ k + 2) = true := by
  have hP := sixteen_pow_ge k hk
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem g8_at_hi {k x : Nat} (h1 : 16 ^ k + 3 ≤ x) (h2 : x + 1 < 2 * 16 ^ k) :
    g8Cycle k x = decide ((x - 16 ^ k) % 2 = 0) := by
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem g8_at_last {k : Nat} (hk : 1 ≤ k) : g8Cycle k (2 * 16 ^ k - 1) = false := by
  have hP := sixteen_pow_ge k hk
  dsimp only [g8Cycle]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem g8_val_of_mod5 :
    ∀ r : Nat, r < 5 →
      let b0 := match r with | 2 | 4 => true | _ => false
      let b1 := match (r + 1) % 5 with | 2 | 4 => true | _ => false
      let b2 := match (r + 2) % 5 with | 2 | 4 => true | _ => false
      let w := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
      w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 := by
  intro r hr
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem g8Cycle_window_valid {k : Nat} (hk : 1 ≤ k) (t : Nat) :
    let w := win (g8Cycle k) 3 t
    w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5 := by
  have hP16 : 16 ≤ 16 ^ k := sixteen_pow_ge k hk
  have hP5 : 16 ^ k % 5 = 1 := sixteen_pow_mod_five k
  have hP2 : 16 ^ k % 2 = 0 := sixteen_pow_even k hk
  have hwin_mod : win (g8Cycle k) 3 t = win (g8Cycle k) 3 (t % (2 * 16 ^ k)) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [win, win, testBit_pack, testBit_pack]
    by_cases hi : i < 3
    · simp only [hi, decide_true, Bool.true_and]
      have h : (t % (2 * 16 ^ k) + i) % (2 * 16 ^ k) = (t + i) % (2 * 16 ^ k) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp [g8Cycle, h]
    · simp [hi]
  rw [hwin_mod]
  have hr : t % (2 * 16 ^ k) < 2 * 16 ^ k := Nat.mod_lt t (by omega)
  generalize t % (2 * 16 ^ k) = r at hr ⊢
  have hval : win (g8Cycle k) 3 r =
      (g8Cycle k r).toNat + 2 * (g8Cycle k (r + 1)).toNat + 4 * (g8Cycle k (r + 2)).toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [win, testBit_pack]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
    · cases g8Cycle k r <;> cases g8Cycle k (r + 1) <;> cases g8Cycle k (r + 2) <;> decide
    · cases g8Cycle k r <;> cases g8Cycle k (r + 1) <;> cases g8Cycle k (r + 2) <;> decide
    · cases g8Cycle k r <;> cases g8Cycle k (r + 1) <;> cases g8Cycle k (r + 2) <;> decide
    · have hlt : (g8Cycle k r).toNat + 2 * (g8Cycle k (r + 1)).toNat +
          4 * (g8Cycle k (r + 2)).toNat < 2 ^ i := by
        have h8 : 8 ≤ 2 ^ i :=
          Nat.le_trans (show 8 = 2 ^ 3 by rfl ▸ Nat.le_refl 8)
            (Nat.pow_le_pow_right (by decide) hi)
        cases g8Cycle k r <;> cases g8Cycle k (r + 1) <;> cases g8Cycle k (r + 2) <;>
          simp <;> omega
      rw [Nat.testBit_lt_two_pow hlt]; simp [show ¬ i < 3 by omega]
  rw [hval]
  by_cases h0 : r = 0
  · subst h0
    rw [g8_at_zero hk, g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega)]; decide
  · by_cases h1 : r + 2 < 16 ^ k
    · rw [g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
          g8_at_lo (by omega) (by omega)]
      rw [show (r + 1 - 1) % 5 = ((r - 1) % 5 + 1) % 5 by omega,
          show (r + 2 - 1) % 5 = ((r - 1) % 5 + 2) % 5 by omega]
      exact g8_val_of_mod5 ((r - 1) % 5) (Nat.mod_lt _ (by decide))
    · by_cases h2 : r = 16 ^ k - 2
      · subst h2
        rw [g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
            show 16 ^ k - 2 + 2 = 16 ^ k by omega, g8_at_p0 hk,
            show (16 ^ k - 2 - 1) % 5 = 3 by omega, show (16 ^ k - 2 + 1 - 1) % 5 = 4 by omega]
        decide
      · by_cases h3 : r = 16 ^ k - 1
        · subst h3
          rw [g8_at_lo (by omega) (by omega), show 16 ^ k - 1 + 1 = 16 ^ k by omega, g8_at_p0 hk,
              show 16 ^ k - 1 + 2 = 16 ^ k + 1 by omega, g8_at_p1 hk,
              show (16 ^ k - 1 - 1) % 5 = 4 by omega]
          decide
        · by_cases h4 : r = 16 ^ k
          · subst h4; rw [g8_at_p0 hk, g8_at_p1 hk, g8_at_p2 hk]; decide
          · by_cases h5 : r = 16 ^ k + 1
            · subst h5
              rw [g8_at_p1 hk, show 16 ^ k + 1 + 1 = 16 ^ k + 2 by omega, g8_at_p2 hk,
                  g8_at_hi (by omega) (by omega),
                  show (16 ^ k + 1 + 2 - 16 ^ k) % 2 = 1 by omega]
              decide
            · by_cases h6 : r = 16 ^ k + 2
              · subst h6
                rw [g8_at_p2 hk, g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
                    show (16 ^ k + 2 + 1 - 16 ^ k) % 2 = 1 by omega,
                    show (16 ^ k + 2 + 2 - 16 ^ k) % 2 = 0 by omega]
                decide
              · by_cases h7 : r + 3 < 2 * 16 ^ k
                · rw [g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
                      g8_at_hi (by omega) (by omega),
                      show (r + 1 - 16 ^ k) % 2 = ((r - 16 ^ k) % 2 + 1) % 2 by omega,
                      show (r + 2 - 16 ^ k) % 2 = (r - 16 ^ k) % 2 by omega]
                  rcases Nat.mod_two_eq_zero_or_one (r - 16 ^ k) with hp | hp <;> rw [hp] <;> decide
                · by_cases h8 : r = 2 * 16 ^ k - 3
                  · subst h8
                    rw [g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
                        show 2 * 16 ^ k - 3 + 2 = 2 * 16 ^ k - 1 by omega, g8_at_last hk,
                        show (2 * 16 ^ k - 3 - 16 ^ k) % 2 = 1 by omega,
                        show (2 * 16 ^ k - 3 + 1 - 16 ^ k) % 2 = 0 by omega]
                    decide
                  · by_cases h9 : r = 2 * 16 ^ k - 2
                    · subst h9
                      have hw : g8Cycle k (2 * 16 ^ k - 2 + 2) = g8Cycle k 0 := by
                        simpa [show 2 * 16 ^ k - 2 + 2 = 0 + 2 * 16 ^ k by omega] using
                          g8Cycle_period k 0
                      rw [hw, g8_at_hi (by omega) (by omega),
                          show 2 * 16 ^ k - 2 + 1 = 2 * 16 ^ k - 1 by omega, g8_at_last hk,
                          g8_at_zero hk, show (2 * 16 ^ k - 2 - 16 ^ k) % 2 = 0 by omega]
                      decide
                    · have h10 : r = 2 * 16 ^ k - 1 := by omega
                      subst h10
                      have hw1 : g8Cycle k (2 * 16 ^ k - 1 + 1) = g8Cycle k 0 := by
                        simpa [show 2 * 16 ^ k - 1 + 1 = 0 + 2 * 16 ^ k by omega] using
                          g8Cycle_period k 0
                      have hw2 : g8Cycle k (2 * 16 ^ k - 1 + 2) = g8Cycle k 1 := by
                        simpa [show 2 * 16 ^ k - 1 + 2 = 1 + 2 * 16 ^ k by omega] using
                          g8Cycle_period k 1
                      rw [hw1, hw2, g8_at_last hk, g8_at_zero hk,
                          g8_at_lo (by omega) (by omega)]
                      decide

private theorem g8_back6_true :
    (backPolys 3).1 1 = true ∧ (backPolys 3).1 2 = true ∧
    (backPolys 3).1 4 = true ∧ (backPolys 3).1 5 = true := by decide +kernel

private theorem g8_back7_of_win4 (y : Column) (t : Nat) :
    backCol y 7 t = xor (y (t + 3)) ((backPolys 3).2 (win y 3 t)) :=
  (backPolys_spec 3).2.2.2 y t

private theorem g8_back7_val :
    ∀ w : Nat, w < 16 → (w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 5) →
      xor (w.testBit 3) ((backPolys 3).2 (w % 8)) =
        decide (w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 10) := by
  intro w hw hmod
  have hchk : (List.range 16).all (fun v =>
      if v % 8 == 1 || v % 8 == 2 || v % 8 == 4 || v % 8 == 5 then
        xor (v.testBit 3) ((backPolys 3).2 (v % 8)) ==
          decide (v = 1 ∨ v = 4 ∨ v = 5 ∨ v = 10)
      else true) = true := by decide +kernel
  have h := List.all_eq_true.mp hchk w (List.mem_range.mpr hw)
  have hcond : (w % 8 == 1 || w % 8 == 2 || w % 8 == 4 || w % 8 == 5) = true := by
    rcases hmod with hm | hm | hm | hm <;> simp [hm]
  rw [ite_eq_left hcond] at h
  exact beq_iff_eq.mp h

/-- Closing clock `q = d(b - 1)` generated by the `c - b = 8` family `g8Cycle k`. -/
def g8Clock (k t : Nat) : Bool :=
  xor (backCol (g8Cycle k) 7 t) (backCol (g8Cycle k) 7 (t + 1))

private theorem g8_b1_eval {k : Nat} (hk : 1 ≤ k) (t : Nat) :
    backCol (g8Cycle k) 7 t =
      decide (win (g8Cycle k) 4 t = 1 ∨ win (g8Cycle k) 4 t = 4 ∨
        win (g8Cycle k) 4 t = 5 ∨ win (g8Cycle k) 4 t = 10) := by
  rw [g8_back7_of_win4]
  have hmod : win (g8Cycle k) 4 t % 8 = win (g8Cycle k) 3 t := win_mod (g8Cycle k) 3 t
  have htop : (win (g8Cycle k) 4 t).testBit 3 = g8Cycle k (t + 3) := win_top (g8Cycle k) 3 t
  rw [← htop, ← hmod]
  exact g8_back7_val (win (g8Cycle k) 4 t) (win_lt _ 4 t) (hmod ▸ g8Cycle_window_valid hk t)

private theorem win4_eq (y : Column) (t : Nat) :
    win y 4 t =
      (y t).toNat + 2 * (y (t + 1)).toNat + 4 * (y (t + 2)).toNat + 8 * (y (t + 3)).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [win, testBit_pack]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | rfl | hi
  · cases y t <;> cases y (t + 1) <;> cases y (t + 2) <;> cases y (t + 3) <;> decide
  · cases y t <;> cases y (t + 1) <;> cases y (t + 2) <;> cases y (t + 3) <;> decide
  · cases y t <;> cases y (t + 1) <;> cases y (t + 2) <;> cases y (t + 3) <;> decide
  · cases y t <;> cases y (t + 1) <;> cases y (t + 2) <;> cases y (t + 3) <;> decide
  · have hlt : (y t).toNat + 2 * (y (t + 1)).toNat + 4 * (y (t + 2)).toNat +
        8 * (y (t + 3)).toNat < 2 ^ i := by
      have h16 : 16 ≤ 2 ^ i :=
        Nat.le_trans (show 16 = 2 ^ 4 by rfl ▸ Nat.le_refl 16)
          (Nat.pow_le_pow_right (by decide) hi)
      cases y t <;> cases y (t + 1) <;> cases y (t + 2) <;> cases y (t + 3) <;> simp <;> omega
    rw [Nat.testBit_lt_two_pow hlt]; simp [show ¬ i < 4 by omega]

private theorem g8_b1_mod5_aux : ∀ r : Nat, r < 5 →
    let b0 := match r with | 2 | 4 => true | _ => false
    let b1 := match (r + 1) % 5 with | 2 | 4 => true | _ => false
    let b2 := match (r + 2) % 5 with | 2 | 4 => true | _ => false
    let b3 := match (r + 3) % 5 with | 2 | 4 => true | _ => false
    let w := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat
    decide (w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 10) =
      match r with | 0 | 1 | 2 => true | _ => false := by
  intro r hr
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem g8_b1_first_half {k : Nat} (hk : 1 ≤ k) (t : Nat) (ht : t ≤ 16 ^ k) :
    backCol (g8Cycle k) 7 t =
      if t = 0 then false
      else match (t - 1) % 5 with | 0 | 1 | 2 => true | _ => false := by
  have hP16 : 16 ≤ 16 ^ k := sixteen_pow_ge k hk
  have hP5 : 16 ^ k % 5 = 1 := sixteen_pow_mod_five k
  rw [g8_b1_eval hk t, win4_eq]
  by_cases h0 : t = 0
  · subst h0
    rw [g8_at_zero hk, g8_at_lo (by omega) (by omega),
        g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega)]
    decide
  · rw [ite_eq_right h0]
    by_cases hlt : t + 3 < 16 ^ k
    · rw [g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
          g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
          show (t + 1 - 1) % 5 = ((t - 1) % 5 + 1) % 5 by omega,
          show (t + 2 - 1) % 5 = ((t - 1) % 5 + 2) % 5 by omega,
          show (t + 3 - 1) % 5 = ((t - 1) % 5 + 3) % 5 by omega]
      exact g8_b1_mod5_aux ((t - 1) % 5) (Nat.mod_lt _ (by decide))
    · rcases (show t = 16 ^ k - 3 ∨ t = 16 ^ k - 2 ∨ t = 16 ^ k - 1 ∨ t = 16 ^ k by omega)
        with rfl | rfl | rfl | rfl
      · rw [g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
            g8_at_lo (by omega) (by omega), show 16 ^ k - 3 + 3 = 16 ^ k by omega, g8_at_p0 hk,
            show (16 ^ k - 3 - 1) % 5 = 2 by omega, show (16 ^ k - 3 + 1 - 1) % 5 = 3 by omega,
            show (16 ^ k - 3 + 2 - 1) % 5 = 4 by omega]
        decide
      · rw [g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega),
            show 16 ^ k - 2 + 2 = 16 ^ k by omega, g8_at_p0 hk,
            show 16 ^ k - 2 + 3 = 16 ^ k + 1 by omega, g8_at_p1 hk,
            show (16 ^ k - 2 - 1) % 5 = 3 by omega, show (16 ^ k - 2 + 1 - 1) % 5 = 4 by omega]
        decide
      · rw [g8_at_lo (by omega) (by omega), show 16 ^ k - 1 + 1 = 16 ^ k by omega, g8_at_p0 hk,
            show 16 ^ k - 1 + 2 = 16 ^ k + 1 by omega, g8_at_p1 hk,
            show 16 ^ k - 1 + 3 = 16 ^ k + 2 by omega, g8_at_p2 hk,
            show (16 ^ k - 1 - 1) % 5 = 4 by omega]
        decide
      · rw [g8_at_p0 hk, g8_at_p1 hk, g8_at_p2 hk, g8_at_hi (by omega) (by omega),
            show (16 ^ k + 3 - 16 ^ k) % 2 = 1 by omega, show (16 ^ k - 1) % 5 = 0 by omega]
        decide

private theorem g8_b1_second_half {k : Nat} (hk : 1 ≤ k) (u : Nat) (hu : u ≤ 16 ^ k - 2) :
    backCol (g8Cycle k) 7 (16 ^ k + u) = true := by
  have hP16 : 16 ≤ 16 ^ k := sixteen_pow_ge k hk
  have hP2 : 16 ^ k % 2 = 0 := sixteen_pow_even k hk
  rw [g8_b1_eval hk (16 ^ k + u), win4_eq]
  by_cases h0 : u = 0
  · subst h0
    rw [Nat.add_zero, g8_at_p0 hk, g8_at_p1 hk, g8_at_p2 hk, g8_at_hi (by omega) (by omega),
        show (16 ^ k + 3 - 16 ^ k) % 2 = 1 by omega]
    decide
  · by_cases h1 : u = 1
    · subst h1
      rw [g8_at_p1 hk, show 16 ^ k + 1 + 1 = 16 ^ k + 2 by omega, g8_at_p2 hk,
          g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
          show (16 ^ k + 1 + 2 - 16 ^ k) % 2 = 1 by omega,
          show (16 ^ k + 1 + 3 - 16 ^ k) % 2 = 0 by omega]
      decide
    · by_cases h2 : u = 2
      · subst h2
        rw [g8_at_p2 hk, g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
            g8_at_hi (by omega) (by omega),
            show (16 ^ k + 2 + 1 - 16 ^ k) % 2 = 1 by omega,
            show (16 ^ k + 2 + 2 - 16 ^ k) % 2 = 0 by omega,
            show (16 ^ k + 2 + 3 - 16 ^ k) % 2 = 1 by omega]
        decide
      · by_cases hlt : u + 4 < 16 ^ k
        · rw [g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
              g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
              show (16 ^ k + u - 16 ^ k) % 2 = u % 2 by omega,
              show (16 ^ k + u + 1 - 16 ^ k) % 2 = (u % 2 + 1) % 2 by omega,
              show (16 ^ k + u + 2 - 16 ^ k) % 2 = u % 2 by omega,
              show (16 ^ k + u + 3 - 16 ^ k) % 2 = (u % 2 + 1) % 2 by omega]
          rcases Nat.mod_two_eq_zero_or_one u with hp | hp <;> rw [hp] <;> decide
        · rcases (show u = 16 ^ k - 4 ∨ u = 16 ^ k - 3 ∨ u = 16 ^ k - 2 by omega)
            with rfl | rfl | rfl
          · rw [g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
                g8_at_hi (by omega) (by omega),
                show 16 ^ k + (16 ^ k - 4) + 3 = 2 * 16 ^ k - 1 by omega, g8_at_last hk,
                show (16 ^ k + (16 ^ k - 4) - 16 ^ k) % 2 = 0 by omega,
                show (16 ^ k + (16 ^ k - 4) + 1 - 16 ^ k) % 2 = 1 by omega,
                show (16 ^ k + (16 ^ k - 4) + 2 - 16 ^ k) % 2 = 0 by omega]
            decide
          · have hw : g8Cycle k (16 ^ k + (16 ^ k - 3) + 3) = g8Cycle k 0 := by
              simpa [show 16 ^ k + (16 ^ k - 3) + 3 = 0 + 2 * 16 ^ k by omega] using
                g8Cycle_period k 0
            rw [hw, g8_at_hi (by omega) (by omega), g8_at_hi (by omega) (by omega),
                show 16 ^ k + (16 ^ k - 3) + 2 = 2 * 16 ^ k - 1 by omega, g8_at_last hk,
                g8_at_zero hk,
                show (16 ^ k + (16 ^ k - 3) - 16 ^ k) % 2 = 1 by omega,
                show (16 ^ k + (16 ^ k - 3) + 1 - 16 ^ k) % 2 = 0 by omega]
            decide
          · have hw0 : g8Cycle k (16 ^ k + (16 ^ k - 2) + 2) = g8Cycle k 0 := by
              simpa [show 16 ^ k + (16 ^ k - 2) + 2 = 0 + 2 * 16 ^ k by omega] using
                g8Cycle_period k 0
            have hw1 : g8Cycle k (16 ^ k + (16 ^ k - 2) + 3) = g8Cycle k 1 := by
              simpa [show 16 ^ k + (16 ^ k - 2) + 3 = 1 + 2 * 16 ^ k by omega] using
                g8Cycle_period k 1
            rw [hw0, hw1, g8_at_hi (by omega) (by omega),
                show 16 ^ k + (16 ^ k - 2) + 1 = 2 * 16 ^ k - 1 by omega, g8_at_last hk,
                g8_at_zero hk, g8_at_lo (by omega) (by omega),
                show (16 ^ k + (16 ^ k - 2) - 16 ^ k) % 2 = 0 by omega]
            decide

private theorem g8_dry_1001 : dryCheck 9 4 = true := by decide +kernel
private theorem g8_dry_0100 : dryCheck 4 4 = true := by decide +kernel

/-- Infinite closed-second-interval obstruction family (`P = 16^k`, `k ≥ 1`):
`g8Cycle k` closes a genuine width-8 second interval (`backCol y 8 ≡ false`,
`backCol y 6 ≡ true`, no intermediate white, `2 * P`-periodic closing clock `q`
with unequal halves and opposite `b + 1` entrance bits) such that both dates `0`
and `P` are dry across the entire closed second interval `[b, b + 8]` AND dry
west of `b` through `2 * P - 4` wheels (with phase `0` dry through `2 * P`). -/
theorem closed_second_interval_obstruction {k : Nat} (hk : 1 ≤ k) :
    let P := 16 ^ k
    let y := g8Cycle k
    let q := g8Clock k
    (∀ t, y (t + 2 * P) = y t) ∧
    (∀ t, backCol y 8 t = false) ∧
    (∀ t, backCol y 6 t = true) ∧
    (∀ j, 1 ≤ j → j ≤ 7 → ∃ t, backCol y j t = true) ∧
    (∀ t, q (t + 2 * P) = q t) ∧
    q 0 ≠ q P ∧
    backCol y 7 0 ≠ backCol y 7 P ∧
    Live y 4 ∧
    Live (offset y P) 4 ∧
    Dry (row q) (2 * P) ∧
    Dry (row (offset q P)) (2 * P - 4) := by
  let P := 16 ^ k
  have hP16 : 16 ≤ P := sixteen_pow_ge k hk
  have hper_y : ∀ t, g8Cycle k (t + 2 * P) = g8Cycle k t := g8Cycle_period k
  have hb6 : ∀ t, backCol (g8Cycle k) 6 t = true := fun t => by
    rw [(backPolys_spec 3).2.2.1]
    rcases g8Cycle_window_valid hk t with h | h | h | h <;> rw [h]
    · exact g8_back6_true.1
    · exact g8_back6_true.2.1
    · exact g8_back6_true.2.2.1
    · exact g8_back6_true.2.2.2
  have hb8 : ∀ t, backCol (g8Cycle k) 8 t = false := fun t => by
    change xor (backCol (g8Cycle k) 6 (t + 1))
      (backCol (g8Cycle k) 7 t || backCol (g8Cycle k) 6 t) = false
    rw [hb6 (t + 1), hb6 t, Bool.or_true]; rfl
  have hq_per : ∀ t, g8Clock k (t + 2 * P) = g8Clock k t := fun t => by
    unfold g8Clock
    rw [backCol_period (g8Cycle k) (fun u _ => hper_y u) 7 t (Nat.zero_le _),
        show t + 2 * P + 1 = (t + 1) + 2 * P by omega,
        backCol_period (g8Cycle k) (fun u _ => hper_y u) 7 (t + 1) (Nat.zero_le _)]
  have hq0_same : Same (g8Clock k) qInf P := fun i hi => by
    unfold g8Clock qInf
    rw [g8_b1_first_half hk i (by omega), g8_b1_first_half hk (i + 1) (by omega)]
    by_cases h0 : i = 0
    · subst h0; decide
    · simp only [h0, show i + 1 ≠ 0 by omega, ↓reduceIte,
        show i + 1 - 1 = (i - 1) + 1 by omega]
      have ha1 : ((i - 1) + 1) % 5 = ((i - 1) % 5 + 1) % 5 := by omega
      have him : i % 5 = ((i - 1) % 5 + 1) % 5 := by omega
      rw [ha1, him]
      rcases (show (i - 1) % 5 = 0 ∨ (i - 1) % 5 = 1 ∨ (i - 1) % 5 = 2 ∨
          (i - 1) % 5 = 3 ∨ (i - 1) % 5 = 4 by omega) with h | h | h | h | h <;> rw [h] <;> decide
  have hqP_zero : ∀ i, i < P - 2 → offset (g8Clock k) P i = false := fun i hi => by
    unfold offset g8Clock
    rw [g8_b1_second_half hk i (by omega),
        show P + i + 1 = P + (i + 1) by omega,
        g8_b1_second_half hk (i + 1) (by omega)]; rfl
  have hdry_q0 : Dry (row (g8Clock k)) (2 * P) := by
    have h := dry_qInf (2 * P)
    rintro j n hjn ⟨hmod, h0, hmid, hend⟩
    apply h j n hjn
    refine ⟨hmod, ?_, ?_, ?_⟩
    · rw [← row_eq hq0_same j (by omega)]; exact h0
    · intro u hu; rw [← row_eq hq0_same (j + 1 + u) (by omega)]; exact hmid u hu
    · rw [← row_eq hq0_same (j + 1 + n) (by omega)]; exact hend
  have hflat : Flat (offset (g8Clock k) P) (P - 2) := fun i hi => by
    rw [hqP_zero i hi, hqP_zero 0 (by omega)]
  have hdry_qP : Dry (row (offset (g8Clock k) P)) (2 * P - 4) := by
    rintro j n hjn ⟨hmod, h0, hmid, hend⟩
    have hz : ∀ i, i ≤ 2 * P - 4 → row (offset (g8Clock k) P) i = false := fun i hi => by
      by_cases h3 : 3 ≤ i
      · exact blank hflat i h3 (by omega)
      · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · exact (initial _).1
        · rw [(initial _).2.1, hqP_zero 0 (by omega)]
        · rw [(initial _).2.2, hqP_zero 0 (by omega)]
    have hb1 := hmid 0 (by omega)
    rw [hz (j + 1 + 0) (by omega)] at hb1
    exact Bool.noConfusion hb1
  have hwin0 : win (g8Cycle k) 4 0 = 9 := by
    rw [win4_eq, g8_at_zero hk, g8_at_lo (by omega) (by omega),
        g8_at_lo (by omega) (by omega), g8_at_lo (by omega) (by omega)]
    decide
  have hwinP : win (offset (g8Cycle k) P) 4 0 = 4 := by
    rw [win4_eq]; unfold offset
    rw [Nat.add_zero, g8_at_p0 hk, g8_at_p1 hk, g8_at_p2 hk,
        g8_at_hi (by omega) (by omega), show (P + 3 - P) % 2 = 1 by omega]
    decide
  have live_of_win4 (x : Bits) (v : Nat) (hv : win x 4 0 = v) (hchk : dryCheck v 4 = true) :
      Live x 4 := by
    rintro j n hjn ⟨hmod, h0, hmid, hend⟩
    have bit (i : Nat) (hi : i ≤ 8) : (backVecPair v i).1.testBit 0 = row x i := by
      rw [← hv]; exact (backVecPair_spec x 3 0 i).1 0 (by omega)
    have hbad := List.all_eq_true.mp (List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega)))
      n (List.mem_range.mpr (by omega))
    simp only [Bool.not_eq_true'] at hbad
    have htrue :
        (decide (j + 1 + n ≤ 2 * 4 ∧ n % 3 = 1) && !(backVecPair v j).1.testBit 0 &&
          (List.range n).all (fun i => (backVecPair v (j + 1 + i)).1.testBit 0) &&
          !(backVecPair v (j + 1 + n)).1.testBit 0) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
        List.mem_range]
      refine ⟨⟨⟨⟨hjn, hmod⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [bit j (by omega), h0]
      · intro u hu; rw [bit (j + 1 + u) (by omega)]; exact hmid u hu
      · rw [bit (j + 1 + n) (by omega), hend]
    rw [htrue] at hbad; exact Bool.noConfusion hbad
  have hnw : ∀ j, 1 ≤ j → j ≤ 7 → ∃ t, backCol (g8Cycle k) j t = true := by
    intro j hj1 hj7
    have hb_at0 (i : Nat) (hi : i ≤ 5) :
        backCol (g8Cycle k) i 0 = (backVecPair 9 i).1.testBit 0 := by
      rw [← hwin0]; exact ((backVecPair_spec (g8Cycle k) 3 0 i).1 0 (by omega)).symm
    have h7_1 : backCol (g8Cycle k) 7 1 = true := by
      rw [g8_b1_first_half hk 1 (by omega)]; decide
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [hb_at0 1 (by omega)]; decide⟩
    · exact ⟨0, by rw [hb_at0 2 (by omega)]; decide⟩
    · exact ⟨0, by rw [hb_at0 3 (by omega)]; decide⟩
    · exact ⟨0, by rw [hb_at0 4 (by omega)]; decide⟩
    · exact ⟨0, by rw [hb_at0 5 (by omega)]; decide⟩
    · exact ⟨0, hb6 0⟩
    · exact ⟨1, h7_1⟩
  have hq0_ne : g8Clock k 0 ≠ g8Clock k P := by
    have h0 : g8Clock k 0 = true := hq0_same 0 (by omega)
    have hP : g8Clock k P = false := hqP_zero 0 (by omega)
    rw [h0, hP]; decide
  have hb7_ne : backCol (g8Cycle k) 7 0 ≠ backCol (g8Cycle k) 7 P := by
    rw [g8_b1_first_half hk 0 (by omega), g8_b1_first_half hk P (by omega)]
    have m4 : (P - 1) % 5 = 0 := by have := sixteen_pow_mod_five k; omega
    simp [show P ≠ 0 by omega, m4]
  exact ⟨hper_y, hb8, hb6, hnw, hq_per, hq0_ne, hb7_ne,
    live_of_win4 _ 9 hwin0 g8_dry_1001, live_of_win4 _ 4 hwinP g8_dry_0100,
    hdry_q0, hdry_qP⟩

end Ruliology.CellularAutomata.Rule30Coexistence
