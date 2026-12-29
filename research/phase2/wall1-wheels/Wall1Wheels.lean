module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30FourFronts
public import Ruliology.CellularAutomata.Rule30PeriodTwo
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Western wheels coupled to a blind period-two centre (Wall 1)

This module connects the moving western edge and the western wheels it generates
to the zero-boundary left half (`Rule30ZeroBoundary.zrow`) induced by a blind
period-two centre (`Rule30PeriodTwo`).

Main results:

1. Universal western wheels inside `zrow` (`zrow_four_fronts_low`,
   `zrow_four_fronts`, `E_two_white`, `E_seven_white`): every nonzero finite
   start `L` of `zrow` inevitably grows the single seed's universal strip `A0`
   on wheels `0 .. 53,207` and one of `{A0, A1, B0, B1}` on wheels `0 .. 87,866`,
   and forms explicit permanent white wheels of both parities (`w = 2` from tick
   `2`, `w = 7` from tick `10`). By contrast, the infinite wall-free `stripe` has
   no permanently white or black left-moving diagonals
   (`stripe_has_no_white_left_diag`).
2. Single-seed causal split and wheel-birth skeleton
   (`seed_old_wheels_blind_to_period_two`, `zrow_depth4_eq_not_golden`,
   `wheel_birth_period_two`): if period 2 begins at tick `T`, every wheel
   `u < T` is causally blind to the centre for all `t >= T`, whereas every wheel
   `j >= m` is born white at depth `0`, forced black at depth `1` on odd
   `j - m`, and obeys `zrow L (2*r + 1) 4 = !(freeWord L r || freeWord L (r+1))`
   at depth `4`.
3. Wheel-to-free-word repeat separation (`freeWord_settled_repeat_bound`,
   `freeWord_wheel_repeat_bound`): colliding `zrow_four_fronts` with
   `Rule30EdgeLocation.locate` gives the explicit repeat deficit
   `2 * n + 87837 <= m + 2 * j` for every finite constrained start past settling.
4. White-wheel period-two feedback machine (`wfm_unique_wheel`,
   `wfm_eternal_white_wheel`, `wfm_k2_golden_fails`, `wfm_k4_golden_fails`,
   `not_eventually_period_two_of_wfm_golden`): across any permanent white
   left-moving diagonal at even separation `k0 = 2 * q`, `InX` uniquely dictates
   both the adjacent western wheel `a(s)` and the entire `freeWord` from the
   `k0 - 1` interior bits alone, and conversely every valid interior admits an
   eternal `InX` row with a permanent white wheel and permanent black shadow.
   However, `k0 = 2` and `k0 = 4` already break the physical `golden` (`no 00`)
   condition, and proving `WFMGolden` for all even `k0` excludes eventual period
   2 for the single seed unconditionally.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Wall1Wheels

open Rule30AgedLeftDiagonals (Recurrence)
open Rule30EdgeLocation (Diagram Law Edge Cycles SameWord locate)
open Rule30FiniteDiagonals (Ld Ld_zero_succ Ld_one_succ Ld_step)
open Rule30FourFronts (forced_front_four_left_side forced_front_low_left_side)
open Rule30FourFrontsBase (OnStrip)
open Rule30FourLeftSides (A0 A1 B0 B1 A0_return A1_return B0_return B1_return Sp)
open Rule30Jen (rule cell cell_left_edge cell_eq_false_of_lt)
open Rule30PeriodTwo (normalize m1_even golden effective_white)
open Rule30Prize (center)
open Rule30Realization (evol)
open Rule30ZeroBoundary (zrow zrow_wall zrow_zero zrow_zero_of_pos zrow_succ zrow_shift
  zrow_edge InX leftRow leftRow_fin left_half_is_zbl)
open Rule30ZeroWallDiagonals (E E_entry E_zero E_one freeWord rows_agree)

set_option autoImplicit false

/-! ## 1. Universal western wheels inside `zrow` and wall-free contrast -/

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
  · rw [Int.toNat_zero, Nat.sub_zero]
    exact (zrow_edge hm hedge hfin T0).1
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

/-- Every nonzero finite start `L` of `zrow` inevitably grows the single seed's
universal period-16 western strip `A0` through wheel `53,207` (starting from
time offset `T0 = 53,207`, strip tick `107,310`, phase shift `s ≤ 15`). -/
theorem zrow_four_fronts_low {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∃ s, s ≤ 15 ∧ OnStrip (fun j t => E L m j (53207 + t)) A0 s 107310 53207 := by
  obtain ⟨s, hs, hstrip⟩ := forced_front_low_left_side (x := shiftSeed L m 53207) (lo := 0)
    (fun _ hp => shiftSeed_neg L m 53207 hp) (shiftSeed_zero hm hedge hfin 53207)
  refine ⟨s, hs, fun j hj t ht => ?_⟩
  dsimp only
  rw [← shiftSeed_Ld_eq_E hm hedge hfin 53207 (t + s) j (by omega)]
  exact hstrip j hj t ht

/-- Every nonzero finite start `L` of `zrow` inevitably grows one of the four
universal period-16 western strips `{A0, A1, B0, B1}` through wheel `87,866`
(starting from time offset `T0 = 87,866`, strip tick `177,560`, shift `s ≤ 15`). -/
theorem zrow_four_fronts {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∃ s, s ≤ 15 ∧
      (OnStrip (fun j t => E L m j (87866 + t)) A0 s 177560 87866 ∨
       OnStrip (fun j t => E L m j (87866 + t)) A1 s 177560 87866 ∨
       OnStrip (fun j t => E L m j (87866 + t)) B0 s 177560 87866 ∨
       OnStrip (fun j t => E L m j (87866 + t)) B1 s 177560 87866) := by
  obtain ⟨s, hs, hstrip⟩ := forced_front_four_left_side (x := shiftSeed L m 87866) (lo := 0)
    (fun _ hp => shiftSeed_neg L m 87866 hp) (shiftSeed_zero hm hedge hfin 87866)
  have lift : ∀ {v : Nat}, OnStrip (Ld (shiftSeed L m 87866) 0) v s 177560 87866 →
      OnStrip (fun j t => E L m j (87866 + t)) v s 177560 87866 := by
    intro v hv j hj t ht
    dsimp only
    rw [← shiftSeed_Ld_eq_E hm hedge hfin 87866 (t + s) j (by omega)]
    exact hv j hj t ht
  refine ⟨s, hs, ?_⟩
  rcases hstrip with h | h | h | h
  · exact Or.inl (lift h)
  · exact Or.inr (Or.inl (lift h))
  · exact Or.inr (Or.inr (Or.inl (lift h)))
  · exact Or.inr (Or.inr (Or.inr (lift h)))

/-- Wheel `2` of every nonzero finite `zrow` start is permanently white from tick `2`. -/
theorem E_two_white {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : ∀ t, 2 ≤ t → E L m 2 t = false := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show s + 2 = (s + 1) + 1 by omega, E_entry L m 0 (s + 1) (by omega),
      E_zero hm hedge hfin, E_one hm hedge hfin]
  rfl

/-- Wheel `7` of every nonzero finite `zrow` start is permanently white from tick `10`. -/
theorem E_seven_white {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : ∀ t, 10 ≤ t → E L m 7 t = false := by
  have h1 := E_one hm hedge hfin
  have h2 := E_two_white hm hedge hfin
  have h3_flip : ∀ t, 2 ≤ t → E L m 3 (t + 1) = !E L m 3 t := by
    intro t ht
    have h1t : E L m 1 t = true := by
      have e := h1 (t - 1)
      rwa [show t - 1 + 1 = t by omega] at e
    rw [E_entry L m 1 t (by omega), h1t, h2 t ht]
    cases E L m 3 t <;> rfl
  have h4_step : ∀ t, 3 ≤ t → E L m 4 (t + 1) = (E L m 3 t || E L m 4 t) := by
    intro t ht
    rw [E_entry L m 2 t (by omega), h2 t (by omega)]
    simp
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
      rw [show 5 + (n + 1) = (5 + n) + 1 by omega, h4_step (5 + n) (by omega), ih]
      simp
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

/-- Contrast: the infinite wall-free period-two `stripe` has neither a permanently
white nor a permanently black left-moving diagonal (every diagonal alternates
with period `2`). -/
theorem stripe_has_no_white_left_diag (u t : Nat) :
    zrow Rule30ZeroBoundary.stripe t (u + t) = decide ((u + t) % 2 = 1) := by
  rw [Rule30ZeroBoundary.zrow_stripe]
  rfl

/-! ## 2. Single-seed causal split and wheel-birth skeleton under period 2 -/

/-- Any western wheel `u < T` of the single seed is causally blind to the centre
column `x = 0` from tick `T` onward: changing the driver at `x = 0` arbitrarily
leaves `cell (T + s) (u - (T + s))` unchanged for every `s`. -/
theorem seed_old_wheels_blind_to_period_two (c : Nat → Bool) {T u : Nat} (hu : u < T) :
    ∀ s : Nat,
      Rule30DrivenLeft.L c (fun p => cell T p) s ((u : Int) - ((T + s : Nat) : Int)) =
        cell (T + s) ((u : Int) - ((T + s : Nat) : Int)) := by
  have hcone : ∀ s : Nat, ∀ p : Int, p < -(s : Int) →
      Rule30DrivenLeft.L c (fun q => cell T q) s p = cell (T + s) p := by
    intro s
    induction s with
    | zero =>
      intro p hp
      exact Rule30DrivenLeft.L_zero hp
    | succ s ih =>
      intro p hp
      rw [Rule30DrivenLeft.L_succ (by omega), show T + (s + 1) = (T + s) + 1 by omega]
      show rule _ _ _ = rule _ _ _
      rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
  intro s
  exact hcone s ((u : Int) - ((T + s : Nat) : Int)) (by omega)

/-- Exact equivalence between depth-4 odd-tick whiteness and the `golden`
(`no 00`) condition on `freeWord L` inside any `InX L` run. -/
theorem zrow_depth4_eq_not_golden {L : Nat → Bool} (hX : InX L) (r : Nat) :
    zrow L (2 * r + 1) 4 = !(freeWord L r || freeWord L (r + 1)) := by
  have h1e : ∀ k, zrow L (2 * k) 1 = true := hX
  have h2e : ∀ k, zrow L (2 * k) 2 = !freeWord L k := by
    intro k
    have s := zrow_succ L (2 * k) 0
    rw [zrow_wall, h1e k] at s
    change freeWord L k = xor (zrow L (2 * k) 2) true at s
    cases h : zrow L (2 * k) 2 <;> cases hf : freeWord L k <;> simp [h, hf] at s ⊢
  have h2o : ∀ k, zrow L (2 * k + 1) 2 = !freeWord L k := by
    intro k
    have s := zrow_succ L (2 * k + 1) 0
    rw [zrow_wall, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, h1e (k + 1)] at s
    change true = xor (zrow L (2 * k + 1) 2) (freeWord L k || false) at s
    cases h : zrow L (2 * k + 1) 2 <;> cases hf : freeWord L k <;> simp [h, hf] at s ⊢
  have h3e : ∀ k, zrow L (2 * k) 3 = freeWord L k := by
    intro k
    have s := zrow_succ L (2 * k) 1
    rw [h1e k, h2o k] at s
    cases h : zrow L (2 * k) 3 <;> cases hf : freeWord L k <;> simp [h, hf] at s ⊢
  have h3o : ∀ k, zrow L (2 * k + 1) 3 = freeWord L (k + 1) := by
    intro k
    have s := zrow_succ L (2 * k + 1) 1
    change zrow L (2 * k + 1 + 1) 2 =
      xor (zrow L (2 * k + 1) 3) (zrow L (2 * k + 1) 2 || freeWord L k) at s
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, h2e (k + 1), h2o k] at s
    cases h : zrow L (2 * k + 1) 3 <;> cases hf : freeWord L k <;>
      cases hf1 : freeWord L (k + 1) <;> simp [h, hf, hf1] at s ⊢
  have s4 := zrow_succ L (2 * r + 1) 2
  rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, h3e (r + 1), h3o r, h2o r] at s4
  cases h4 : zrow L (2 * r + 1) 4 <;> cases hf : freeWord L r <;>
    cases hf1 : freeWord L (r + 1) <;> simp [h4, hf, hf1] at s4 ⊢

/-- Birth skeleton of every western wheel `j >= m` born at the blind period-2
centre: it starts white at depth `0`, is forced black at depth `1` on odd
`j - m`, and at depth `4` on odd `j - m` equals `!(f r || f (r + 1))` (hence
white whenever `golden` holds). -/
theorem wheel_birth_period_two {L : Nat → Bool} {m : Nat} (hX : InX L) {j : Nat} (hj : m ≤ j) :
    E L m j (j - m) = false ∧
    ((j - m) % 2 = 1 → E L m j (j - m + 1) = true) ∧
    ((j - m) % 2 = 1 →
      E L m j (j - m + 4) =
        !(freeWord L ((j - m + 3) / 2) || freeWord L ((j - m + 3) / 2 + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold E; rw [show m + (j - m) - j = 0 by omega]; exact zrow_wall L _
  · intro hodd
    unfold E
    rw [show m + (j - m + 1) - j = 1 by omega, show j - m + 1 = 2 * ((j - m + 1) / 2) by omega]
    exact hX _
  · intro hodd
    unfold E
    rw [show m + (j - m + 4) - j = 4 by omega,
        show j - m + 4 = 2 * ((j - m + 3) / 2) + 1 by omega]
    exact zrow_depth4_eq_not_golden hX _

/-! ## 3. Wheel-to-freeWord repeat separation via `Rule30EdgeLocation.locate` -/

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
      · have hge : 2 ≤ i := by omega
        simp only [show ¬i < 0 by omega, show ¬i - 1 < 0 by omega, show ¬i - 2 < 0 by omega,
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
    unfold E
    congr 1
    omega

/-- Any settled wheel prefix `0 .. K` of period `P > 0` from time `Tset` onward
forces distinct rows `t1 < t2` (`t2 >= Tset + K`) of `zrow L` to disagree inside
the `2 * P`-cell horizontal block ending at wheel `K` on row `t2`. -/
theorem zrow_horizontal_separation {L : Nat → Bool} {m K P Tset t1 t2 : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hP : 0 < P) (hK : K ≤ m + Tset) (ht2 : Tset + K ≤ t2) (hlt : t1 < t2)
    (hper : ∀ j, j ≤ K → ∀ t, Tset ≤ t → E L m j (t + P) = E L m j t) :
    ∃ i, i < 2 * P ∧
      zrow L t2 (m + t2 - K + i) ≠ zrow L t1 (m + t2 - K + i) := by
  apply Classical.byContradiction
  intro hno
  have hcyc : ∀ (s : Nat) (b : Int), b ≤ (K : Int) → (0 ≤ b → Tset ≤ s) →
      Cycles (zDiag L m s) b P := by
    intro s b hb hs t
    have aux : ∀ (j : Int), j ≤ b → zDiag L m s (t + P) j = zDiag L m s t j := by
      intro j hj
      unfold zDiag
      by_cases hn : j < 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hs' : Tset ≤ s := hs (by omega)
        rw [shiftSeed_Ld_eq_E hm hedge hfin s (t + P) j.toNat (by omega),
            shiftSeed_Ld_eq_E hm hedge hfin s t j.toNat (by omega),
            show s + (t + P) = (s + t) + P by omega]
        exact hper j.toNat (by omega) (s + t) (by omega)
    exact ⟨aux b (Int.le_refl b), aux (b - 1) (by omega)⟩
  have hsame : SameWord (zDiag L m t2) (zDiag L m t1) (K : Int) ((K : Int) - t2 + t1) (2 * P) := by
    intro i hi
    rw [zDiag_zero_val hm hedge hfin t2 ((K : Int) - i) (by omega),
        zDiag_zero_val hm hedge hfin t1 ((K : Int) - t2 + t1 - i) (by omega),
        show (((m + t2 : Nat) : Int) - ((K : Int) - i)).toNat = m + t2 - K + i by omega,
        show (((m + t1 : Nat) : Int) - ((K : Int) - t2 + t1 - i)).toNat = m + t2 - K + i by omega]
    exact Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
  have hloc := locate (zDiag_law L m t2) (zDiag_law L m t1)
    (zDiag_edge hm hedge hfin t2) (zDiag_edge hm hedge hfin t1)
    (Int.natCast_nonneg K) hP
    (hcyc t2 (K : Int) (Int.le_refl _) (fun _ => by omega))
    (hcyc t1 ((K : Int) - t2 + t1) (by omega) (fun h => by omega))
    hsame
  omega

/-- General wheel-to-`freeWord` repeat deficit: if wheels `0 .. K` settle to
period `P > 0` by `Tset`, then any length-`n` repeat of `freeWord L` at `i < j`
with `Tset + K <= 2 * j` satisfies `2 * n + K + 3 <= m + 2 * j + 2 * P`. -/
theorem freeWord_settled_repeat_bound {L : Nat → Bool} {m K P Tset i j n : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hX : InX L) (hP : 0 < P) (hK : K ≤ m + Tset) (hj : Tset + K ≤ 2 * j) (hij : i < j)
    (hper : ∀ u, u ≤ K → ∀ t, Tset ≤ t → E L m u (t + P) = E L m u t)
    (hrep : ∀ r, r < n → freeWord L (i + r) = freeWord L (j + r)) :
    2 * n + K + 3 ≤ m + 2 * j + 2 * P := by
  obtain ⟨u, hu, hne⟩ := zrow_horizontal_separation (t1 := 2 * i) (t2 := 2 * j)
    hm hedge hfin hP hK hj (by omega) hper
  apply Classical.byContradiction
  intro hbig
  have hag := rows_agree hX hrep (m + 2 * j - K + u) (by omega)
  exact hne hag.symm

private theorem sp_period_16 {v : Nat} (hv : Rule30UniversalLeftSide.rowAt 87867 v 16 = v)
    (u t : Nat) : Sp v u (t + 16) = Sp v u t := by
  unfold Sp
  have hmul : ∀ n, Rule30UniversalLeftSide.rowAt 87867 v (n + 16) =
      Rule30UniversalLeftSide.rowAt 87867 v n := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      show Rule30UniversalLeftSide.stepK 87867 (Rule30UniversalLeftSide.rowAt 87867 v (n + 16)) =
        Rule30UniversalLeftSide.stepK 87867 (Rule30UniversalLeftSide.rowAt 87867 v n)
      rw [ih]
  rw [hmul t]

/-- Explicit universal wheel-to-`freeWord` repeat deficit from `zrow_four_fronts`:
for EVERY nonzero finite constrained start `L` (width `m >= 1`) and any length-`n`
repeat of `freeWord L` at `i < j` with `353308 <= 2 * j`,
`2 * n + 87837 <= m + 2 * j`. -/
theorem freeWord_wheel_repeat_bound {L : Nat → Bool} {m i j n : Nat}
    (hm : 1 ≤ m) (hedge : L m = true) (hfin : ∀ k, m < k → L k = false)
    (hX : InX L) (hj : 353308 ≤ 2 * j) (hij : i < j)
    (hrep : ∀ r, r < n → freeWord L (i + r) = freeWord L (j + r)) :
    2 * n + 87837 ≤ m + 2 * j := by
  obtain ⟨s, hs, hstrip⟩ := zrow_four_fronts hm hedge hfin
  have per16 : ∀ u, u ≤ 87866 → ∀ t, 265441 ≤ t → E L m u (t + 16) = E L m u t := by
    have fromStrip : ∀ {v : Nat}, Rule30UniversalLeftSide.rowAt 87867 v 16 = v →
        OnStrip (fun j t => E L m j (87866 + t)) v s 177560 87866 →
        ∀ u, u ≤ 87866 → ∀ t, 265441 ≤ t → E L m u (t + 16) = E L m u t := by
      intro v hv hon u hu t ht
      have h1 := hon u hu (t - 87866 - s + 16) (by omega)
      have h2 := hon u hu (t - 87866 - s) (by omega)
      dsimp only at h1 h2
      have e1 : 87866 + (t - 87866 - s + 16 + s) = t + 16 := by omega
      have e2 : 87866 + (t - 87866 - s + s) = t := by omega
      rw [e1] at h1; rw [e2] at h2
      rw [h1, h2, sp_period_16 hv]
    rcases hstrip with h | h | h | h
    · exact fromStrip A0_return h
    · exact fromStrip A1_return h
    · exact fromStrip B0_return h
    · exact fromStrip B1_return h
  have h := freeWord_settled_repeat_bound hm hedge hfin hX (K := 87866) (P := 16) (Tset := 265441)
    (by decide) (by omega) (by omega) hij per16 hrep
  omega

/-! ## 4. The White-Wheel Period-2 Feedback Machine (WFM) -/

/-- Antidiagonal Gray-code scan: starting from `v0` at time `tMin`,
`scanDiag p1 p2 tMin v0 c (t + 1) = xor (scanDiag ... t) (p1 t || p2 t)` for
`tMin <= t < c - 1`, and `false` at `t >= c`. -/
def scanDiag (p1 p2 : Nat → Bool) (tMin : Nat) (v0 : Bool) (c : Nat) : Nat → Bool
  | 0 => if tMin = 0 ∧ 0 < c then v0 else false
  | t + 1 =>
    if t + 1 < tMin then false
    else if t + 1 = tMin then if t + 1 < c then v0 else false
    else if t + 1 < c then xor (scanDiag p1 p2 tMin v0 c t) (p1 t || p2 t)
    else false

private theorem scanDiag_start (p1 p2 : Nat → Bool) (tMin : Nat) (v0 : Bool) {c : Nat}
    (hc : tMin < c) : scanDiag p1 p2 tMin v0 c tMin = v0 := by
  cases tMin with
  | zero => simp [scanDiag, hc]
  | succ t => simp [scanDiag, hc]

private theorem scanDiag_step (p1 p2 : Nat → Bool) (tMin : Nat) (v0 : Bool) {c t : Nat}
    (h1 : tMin ≤ t) (h2 : t + 1 < c) :
    scanDiag p1 p2 tMin v0 c (t + 1) =
      xor (scanDiag p1 p2 tMin v0 c t) (p1 t || p2 t) := by
  simp only [scanDiag, show ¬t + 1 < tMin by omega, show t + 1 ≠ tMin by omega, h2,
    ↓reduceIte]

private theorem scanDiag_end (p1 p2 : Nat → Bool) (tMin : Nat) (v0 : Bool) (c : Nat) :
    scanDiag p1 p2 tMin v0 c c = false := by
  cases c with
  | zero => simp [scanDiag]
  | succ c => simp [scanDiag]

private theorem scanDiag_xor (p1 p2 : Nat → Bool) (tMin : Nat) (v0 : Bool) {c t : Nat}
    (h1 : tMin ≤ t) (h2 : t < c) :
    scanDiag p1 p2 tMin v0 c t = xor v0 (scanDiag p1 p2 tMin false c t) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = tMin + d := ⟨t - tMin, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, scanDiag_start p1 p2 tMin v0 (by omega),
        scanDiag_start p1 p2 tMin false (by omega)]
    cases v0 <;> rfl
  | succ d ih =>
    rw [show tMin + (d + 1) = (tMin + d) + 1 by omega,
        scanDiag_step p1 p2 tMin v0 (by omega) (by omega),
        scanDiag_step p1 p2 tMin false (by omega) (by omega),
        ih (by omega) (by omega)]
    cases v0 <;> cases scanDiag p1 p2 tMin false c (tMin + d) <;>
      cases (p1 (tMin + d) || p2 (tMin + d)) <;> rfl

private theorem scanDiag_eq_of_rec {f p1 p2 : Nat → Bool} {tMin c : Nat}
    (hstep : ∀ t, tMin ≤ t → t + 1 < c → f (t + 1) = xor (f t) (p1 t || p2 t))
    (hend : f c = false) :
    ∀ t, tMin ≤ t → t ≤ c → f t = scanDiag p1 p2 tMin (f tMin) c t := by
  intro t h1 h2
  by_cases hc : t = c
  · subst hc; rw [hend, scanDiag_end]
  · obtain ⟨d, rfl⟩ : ∃ d, t = tMin + d := ⟨t - tMin, by omega⟩
    induction d with
    | zero => rw [Nat.add_zero, scanDiag_start p1 p2 tMin _ (by omega)]
    | succ d ih =>
      rw [show tMin + (d + 1) = (tMin + d) + 1 by omega,
          hstep (tMin + d) (by omega) (by omega),
          scanDiag_step p1 p2 tMin _ (by omega) (by omega),
          ih (by omega) (by omega) (by omega)]

/-- Rolling antidiagonal array of `WFM(k0, I0)`: `wfmDiag k0 I0 c t` is the cell
at time `t` and depth `c - t` (`t <= c`, `c - t <= k0 + t`). On every odd
antidiagonal `c = k0 + 2 * s + 1`, the entry `a(s)` at `t = s` is uniquely
chosen so depth `1` at even tick `c - 1` is black (`true`). -/
def wfmDiag (k0 : Nat) (I0 : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | 1 => fun t => if t = 0 then I0 1 else false
  | c + 2 =>
    let p1 := wfmDiag k0 I0 (c + 1)
    let p2 := wfmDiag k0 I0 c
    let c' := c + 2
    if c' < k0 then
      scanDiag p1 p2 0 (I0 c') c'
    else if (c' - k0) % 2 = 0 then
      scanDiag p1 p2 ((c' - k0) / 2) false c'
    else
      let s := (c' - k0 - 1) / 2
      let v0 := !(scanDiag p1 p2 s false c' (c' - 1))
      scanDiag p1 p2 s v0 c'

/-- The forced western wheel `a(s) = E(w - 1, s)` immediately west of the white
wheel `w` in `WFM(k0, I0)`. -/
def wfmWheel (k0 : Nat) (I0 : Nat → Bool) (s : Nat) : Bool :=
  wfmDiag k0 I0 (k0 + 2 * s + 1) s

/-- The forced odd-tick free word `f(r) = zrow(2 * r + 1, 1)` of `WFM(k0, I0)`. -/
def wfmFree (k0 : Nat) (I0 : Nat → Bool) (r : Nat) : Bool :=
  wfmDiag k0 I0 (2 * r + 2) (2 * r + 1)

/-- Backward Rule 30 wheel reconstruction west of a permanent white wheel `w`
(`backDiag a 0 ≡ false`, `backDiag a 1 = a`). -/
def backDiag (a : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | 1, t => a t
  | j + 2, t => xor (backDiag a j (t + 1)) (backDiag a (j + 1) t || backDiag a j t)

/-- Initial row `L` realizing `WFM(k0, I0)` on all of `Nat`: matches `I0` on
`1 .. k0 - 1`, holds `0` at `k0`, and reconstructs `k >= k0` via `backDiag`. -/
def wfmRow (k0 : Nat) (I0 : Nat → Bool) (k : Nat) : Bool :=
  if k = 0 then false
  else if k < k0 then I0 k
  else backDiag (wfmWheel k0 I0) (k - k0) 0

private theorem zrow_antidiag_step (L : Nat → Bool) {c t : Nat} (ht : t + 1 < c) :
    zrow L (t + 1) (c - (t + 1)) =
      xor (zrow L t (c - t)) (zrow L t (c - 1 - t) || zrow L t (c - 2 - t)) := by
  have hs := zrow_succ L t (c - 2 - t)
  rw [show c - 2 - t + 1 = c - (t + 1) by omega,
      show c - 2 - t + 2 = c - t by omega] at hs
  rw [hs, show c - 1 - t = c - (t + 1) by omega]

private theorem wfmDiag_succ_succ (k0 : Nat) (I0 : Nat → Bool) (c : Nat) :
    wfmDiag k0 I0 (c + 2) =
      if c + 2 < k0 then
        scanDiag (wfmDiag k0 I0 (c + 1)) (wfmDiag k0 I0 c) 0 (I0 (c + 2)) (c + 2)
      else if (c + 2 - k0) % 2 = 0 then
        scanDiag (wfmDiag k0 I0 (c + 1)) (wfmDiag k0 I0 c) ((c + 2 - k0) / 2) false (c + 2)
      else
        let s := (c + 2 - k0 - 1) / 2
        let v0 := !(scanDiag (wfmDiag k0 I0 (c + 1)) (wfmDiag k0 I0 c) s false (c + 2) (c + 1))
        scanDiag (wfmDiag k0 I0 (c + 1)) (wfmDiag k0 I0 c) s v0 (c + 2) := rfl

private theorem diag_agree_of_step {f g : Nat → Bool} {t0 hi : Nat}
    (h0 : f t0 = g t0)
    (hstep : ∀ u, t0 ≤ u → u + 1 < hi → f u = g u → f (u + 1) = g (u + 1)) :
    ∀ t, t0 ≤ t → t < hi → f t = g t := by
  intro t h1 h2
  obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
  clear h1
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    rw [show t0 + (d + 1) = (t0 + d) + 1 by omega]
    exact hstep (t0 + d) (by omega) (by omega) (ih (by omega))

private theorem zrow_wfmRow_west (k0 : Nat) (I0 : Nat → Bool) (hk0 : 2 ≤ k0) :
    ∀ t j, zrow (wfmRow k0 I0) t (k0 + t + j) = backDiag (wfmWheel k0 I0) j t := by
  intro t
  induction t with
  | zero =>
    intro j
    rw [Nat.add_zero, zrow_zero_of_pos _ (by omega)]
    unfold wfmRow
    simp only [show ¬(k0 + j = 0) by omega, show ¬(k0 + j < k0) by omega, ↓reduceIte,
      show k0 + j - k0 = j by omega]
  | succ t ih =>
    intro j
    have hs := zrow_succ (wfmRow k0 I0) t (k0 + t + j)
    rw [show k0 + (t + 1) + j = k0 + t + j + 1 by omega, hs,
        show k0 + t + j + 2 = k0 + t + (j + 2) by omega,
        show k0 + t + j + 1 = k0 + t + (j + 1) by omega,
        ih (j + 2), ih (j + 1), ih j]
    simp only [backDiag]
    cases backDiag (wfmWheel k0 I0) j (t + 1) <;>
      cases (backDiag (wfmWheel k0 I0) (j + 1) t || backDiag (wfmWheel k0 I0) j t) <;> rfl

private theorem wfmDiag_end (k0 : Nat) (I0 : Nat → Bool) (c : Nat) :
    wfmDiag k0 I0 c c = false := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | c + 2 =>
    rw [wfmDiag_succ_succ]
    split
    · exact scanDiag_end _ _ _ _ _
    · split
      · exact scanDiag_end _ _ _ _ _
      · exact scanDiag_end _ _ _ _ _

private theorem wfmDiag_odd_check {k0 : Nat} (hk0 : 2 ≤ k0) (heven : k0 % 2 = 0)
    (I0 : Nat → Bool) {s : Nat} :
    wfmDiag k0 I0 (k0 + 2 * s + 1) (k0 + 2 * s) = true := by
  have hc : k0 + 2 * s + 1 = (k0 + 2 * s - 1) + 2 := by omega
  generalize hdef : k0 + 2 * s - 1 = c
  have hc' : c + 2 = k0 + 2 * s + 1 := by omega
  rw [hc, hdef, wfmDiag_succ_succ]
  simp only [show ¬(c + 2 < k0) by omega, show ¬((c + 2 - k0) % 2 = 0) by omega, ↓reduceIte]
  have hs : (c + 2 - k0 - 1) / 2 = s := by omega
  have hcm1 : c + 1 = k0 + 2 * s := by omega
  rw [hs, hcm1, scanDiag_xor _ _ s _ (by omega) (by omega)]
  cases scanDiag (wfmDiag k0 I0 (k0 + 2 * s)) (wfmDiag k0 I0 c) s false (c + 2) (k0 + 2 * s) <;>
    rfl

private theorem wfmDiag_wheel_val (k0 : Nat) (I0 : Nat → Bool) (s : Nat) :
    wfmDiag k0 I0 (k0 + 2 * s + 1) s = wfmWheel k0 I0 s := rfl

private theorem wfmDiag_step_aux {k0 : Nat} (I0 : Nat → Bool) {c t : Nat}
    (hc : 2 ≤ c) (ht1 : c ≤ k0 + 2 * t + 1) (ht2 : t + 1 < c) :
    wfmDiag k0 I0 c (t + 1) =
      xor (wfmDiag k0 I0 c t) (wfmDiag k0 I0 (c - 1) t || wfmDiag k0 I0 (c - 2) t) := by
  obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 2 := ⟨c - 2, by omega⟩
  rw [show c0 + 2 - 1 = c0 + 1 by omega, show c0 + 2 - 2 = c0 by omega, wfmDiag_succ_succ]
  by_cases hlt : c0 + 2 < k0
  · simp only [hlt, ↓reduceIte]
    exact scanDiag_step _ _ 0 _ (Nat.zero_le t) ht2
  · simp only [hlt, ↓reduceIte]
    by_cases hev : (c0 + 2 - k0) % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact scanDiag_step _ _ ((c0 + 2 - k0) / 2) _ (by omega) ht2
    · simp only [hev, ↓reduceIte]
      exact scanDiag_step _ _ ((c0 + 2 - k0 - 1) / 2) _ (by omega) ht2

private theorem zrow_wfmRow_eq_wfmDiag {k0 : Nat} (hk0 : 2 ≤ k0) (heven : k0 % 2 = 0)
    (I0 : Nat → Bool) :
    ∀ c t, t ≤ c → c ≤ k0 + 2 * t + 1 →
      zrow (wfmRow k0 I0) t (c - t) = wfmDiag k0 I0 c t := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro t ht1 ht2
    by_cases he : t = c
    · subst he; rw [Nat.sub_self, zrow_wall, wfmDiag_end]
    · match c with
      | 0 => omega
      | 1 =>
        have ht0 : t = 0 := by omega
        subst ht0
        rw [Nat.sub_zero, zrow_zero_of_pos _ (by omega)]
        simp [wfmRow, wfmDiag, show 1 < k0 by omega]
      | c0 + 2 =>
        have hstep : ∀ u, c0 + 2 ≤ k0 + 2 * u + 1 → u + 1 < c0 + 2 →
            zrow (wfmRow k0 I0) u (c0 + 2 - u) = wfmDiag k0 I0 (c0 + 2) u →
            zrow (wfmRow k0 I0) (u + 1) (c0 + 2 - (u + 1)) = wfmDiag k0 I0 (c0 + 2) (u + 1) := by
          intro u hu1 hu2 heq
          rw [zrow_antidiag_step (wfmRow k0 I0) hu2,
              show c0 + 2 - 1 - u = c0 + 1 - u by omega,
              show c0 + 2 - 2 - u = c0 - u by omega,
              ih (c0 + 1) (by omega) u (by omega) (by omega),
              ih c0 (by omega) u (by omega) (by omega),
              wfmDiag_step_aux I0 (by omega) hu1 hu2,
              show c0 + 2 - 1 = c0 + 1 by omega, show c0 + 2 - 2 = c0 by omega, heq]
        by_cases hlt : c0 + 2 < k0
        · have hb : zrow (wfmRow k0 I0) 0 (c0 + 2 - 0) = wfmDiag k0 I0 (c0 + 2) 0 := by
            rw [Nat.sub_zero, zrow_zero_of_pos _ (by omega), wfmDiag_succ_succ]
            unfold wfmRow
            simp only [show ¬(c0 + 2 = 0) by omega, hlt, ↓reduceIte]
            exact (scanDiag_start _ _ 0 _ (by omega)).symm
          exact diag_agree_of_step hb (fun u _ hu2 => hstep u (by omega) hu2)
            t (Nat.zero_le t) (by omega)
        · by_cases hev : (c0 + 2 - k0) % 2 = 0
          · let s := (c0 + 2 - k0) / 2
            have hs_eq : c0 + 2 = k0 + 2 * s := by dsimp [s]; omega
            have hb : zrow (wfmRow k0 I0) s (c0 + 2 - s) = wfmDiag k0 I0 (c0 + 2) s := by
              have hw := zrow_wfmRow_west k0 I0 hk0 s 0
              rw [Nat.add_zero] at hw
              rw [show c0 + 2 - s = k0 + s by omega, hw, wfmDiag_succ_succ]
              simp only [hlt, hev, ↓reduceIte, backDiag]
              exact (scanDiag_start _ _ s false (by omega)).symm
            exact diag_agree_of_step hb (fun u hu1 hu2 => hstep u (by omega) hu2)
              t (by omega) (by omega)
          · let s := (c0 + 2 - k0 - 1) / 2
            have hs_eq : c0 + 2 = k0 + 2 * s + 1 := by dsimp [s]; omega
            have hb : zrow (wfmRow k0 I0) s (c0 + 2 - s) = wfmDiag k0 I0 (c0 + 2) s := by
              have hw := zrow_wfmRow_west k0 I0 hk0 s 1
              rw [show c0 + 2 - s = k0 + s + 1 by omega, hw]
              unfold backDiag
              rw [hs_eq]
              exact (wfmDiag_wheel_val k0 I0 s).symm
            exact diag_agree_of_step hb (fun u hu1 hu2 => hstep u (by omega) hu2)
              t (by omega) (by omega)

/-- Exact uniqueness of the forced wheel `a(s)` and `freeWord`: across ANY
permanently white moving diagonal `zrow L t (k0 + t) = false` at even `k0 = 2*q`,
`InX L` uniquely forces every interior cell `k <= k0 + t + 1`, the adjacent
western wheel `zrow L s (k0 + s + 1) = wfmWheel k0 L s`, and
`freeWord L = wfmFree k0 L`. -/
theorem wfm_unique_wheel {L : Nat → Bool} {q : Nat} (hq : 1 ≤ q)
    (hX : InX L) (hw : ∀ t, zrow L t (2 * q + t) = false) :
    (∀ c t, t ≤ c → c ≤ 2 * q + 2 * t + 1 → zrow L t (c - t) = wfmDiag (2 * q) L c t) ∧
    (∀ s, zrow L s (2 * q + s + 1) = wfmWheel (2 * q) L s) ∧
    (∀ r, freeWord L r = wfmFree (2 * q) L r) := by
  have hmain : ∀ c t, t ≤ c → c ≤ 2 * q + 2 * t + 1 →
      zrow L t (c - t) = wfmDiag (2 * q) L c t := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro t ht1 ht2
      by_cases he : t = c
      · subst he; rw [Nat.sub_self, zrow_wall, wfmDiag_end]
      · match c with
        | 0 => omega
        | 1 =>
          have ht0 : t = 0 := by omega
          subst ht0
          rw [Nat.sub_zero, zrow_zero_of_pos _ (by omega)]
          simp [wfmDiag]
        | c0 + 2 =>
          have hstep0 : ∀ u, c0 + 2 ≤ 2 * q + 2 * u + 1 → u + 1 < c0 + 2 →
              zrow L (u + 1) (c0 + 2 - (u + 1)) =
                xor (zrow L u (c0 + 2 - u))
                  (wfmDiag (2 * q) L (c0 + 1) u || wfmDiag (2 * q) L c0 u) := by
            intro u hu1 hu2
            rw [zrow_antidiag_step L hu2,
                show c0 + 2 - 1 - u = c0 + 1 - u by omega,
                show c0 + 2 - 2 - u = c0 - u by omega,
                ih (c0 + 1) (by omega) u (by omega) (by omega),
                ih c0 (by omega) u (by omega) (by omega)]
          have hstep : ∀ u, c0 + 2 ≤ 2 * q + 2 * u + 1 → u + 1 < c0 + 2 →
              zrow L u (c0 + 2 - u) = wfmDiag (2 * q) L (c0 + 2) u →
              zrow L (u + 1) (c0 + 2 - (u + 1)) = wfmDiag (2 * q) L (c0 + 2) (u + 1) := by
            intro u hu1 hu2 heq
            rw [hstep0 u hu1 hu2, wfmDiag_step_aux L (by omega) hu1 hu2,
                show c0 + 2 - 1 = c0 + 1 by omega, show c0 + 2 - 2 = c0 by omega, heq]
          by_cases hlt : c0 + 2 < 2 * q
          · have hb : zrow L 0 (c0 + 2 - 0) = wfmDiag (2 * q) L (c0 + 2) 0 := by
              rw [Nat.sub_zero, zrow_zero_of_pos _ (by omega), wfmDiag_succ_succ]
              simp only [hlt, ↓reduceIte]
              exact (scanDiag_start _ _ 0 _ (by omega)).symm
            exact diag_agree_of_step hb (fun u _ hu2 => hstep u (by omega) hu2)
              t (Nat.zero_le t) (by omega)
          · by_cases hev : (c0 + 2 - 2 * q) % 2 = 0
            · let s := (c0 + 2 - 2 * q) / 2
              have hs_eq : c0 + 2 = 2 * q + 2 * s := by dsimp [s]; omega
              have hb : zrow L s (c0 + 2 - s) = wfmDiag (2 * q) L (c0 + 2) s := by
                rw [show c0 + 2 - s = 2 * q + s by omega, hw s, wfmDiag_succ_succ]
                simp only [hlt, hev, ↓reduceIte]
                exact (scanDiag_start _ _ s false (by omega)).symm
              exact diag_agree_of_step hb (fun u hu1 hu2 => hstep u (by omega) hu2)
                t (by omega) (by omega)
            · let s := (c0 + 2 - 2 * q - 1) / 2
              have hs_eq : c0 + 2 = 2 * q + 2 * s + 1 := by dsimp [s]; omega
              have hscan := scanDiag_eq_of_rec
                (f := fun u => zrow L u (c0 + 2 - u))
                (p1 := wfmDiag (2 * q) L (c0 + 1)) (p2 := wfmDiag (2 * q) L c0)
                (tMin := s) (c := c0 + 2)
                (fun u hu1 hu2 => hstep0 u (by omega) hu2)
                (by rw [Nat.sub_self, zrow_wall])
              have hend1 : zrow L (c0 + 1) 1 = true := by
                rw [show c0 + 1 = 2 * (q + s) by omega]; exact hX (q + s)
              have hv0 : zrow L s (c0 + 2 - s) =
                  !(scanDiag (wfmDiag (2 * q) L (c0 + 1)) (wfmDiag (2 * q) L c0)
                    s false (c0 + 2) (c0 + 1)) := by
                have h := hscan (c0 + 1) (by omega) (by omega)
                rw [show c0 + 2 - (c0 + 1) = 1 by omega, hend1,
                    scanDiag_xor _ _ s _ (by omega) (by omega)] at h
                cases a : zrow L s (c0 + 2 - s) <;>
                  cases b : scanDiag (wfmDiag (2 * q) L (c0 + 1)) (wfmDiag (2 * q) L c0)
                    s false (c0 + 2) (c0 + 1) <;> simp [a, b] at h ⊢
              rw [hscan t (by omega) ht1, hv0, wfmDiag_succ_succ]
              simp only [hlt, hev, ↓reduceIte]
              rfl
  refine ⟨hmain, fun s => ?_, fun r => ?_⟩
  · have h := hmain (2 * q + 2 * s + 1) s (by omega) (by omega)
    rwa [show 2 * q + 2 * s + 1 - s = 2 * q + s + 1 by omega] at h
  · have h := hmain (2 * r + 2) (2 * r + 1) (by omega) (by omega)
    rwa [show 2 * r + 2 - (2 * r + 1) = 1 by omega] at h

/-- Eternal existence of a white-wheel `InX` solution: for EVERY even `k0 = 2 * q`
(`q >= 1`) and EVERY interior `I0` passing the initial `q` even checks, the
explicit row `L := wfmRow (2 * q) I0` agrees with `I0` on `1 .. 2 * q - 1`,
keeps the moving diagonal `2 * q + t` permanently white, satisfies `InX L` for
all time, latches wheel `w + 2` permanently black once `w + 1` turns black, and
realizes `wfmWheel` and `wfmFree`. -/
theorem wfm_eternal_white_wheel {q : Nat} (hq : 1 ≤ q) {I0 : Nat → Bool}
    (hinit : ∀ r, r < q → zrow I0 (2 * r) 1 = true) :
    let L := wfmRow (2 * q) I0
    (∀ k, 1 ≤ k → k < 2 * q → L k = I0 k) ∧
    (∀ t, zrow L t (2 * q + t) = false) ∧
    InX L ∧
    (∀ s, zrow L s (2 * q + s + 1) = wfmWheel (2 * q) I0 s) ∧
    (∀ r, freeWord L r = wfmFree (2 * q) I0 r) ∧
    (∀ t0, zrow L t0 (2 * q + t0 - 1) = true →
      ∀ t, t0 + 1 ≤ t → zrow L t (2 * q + t - 2) = true) := by
  let L := wfmRow (2 * q) I0
  have hagree : ∀ k, 1 ≤ k → k < 2 * q → L k = I0 k := by
    intro k hk1 hk2
    unfold L wfmRow
    simp only [show ¬(k = 0) by omega, hk2, ↓reduceIte]
  have hwhite : ∀ t, zrow L t (2 * q + t) = false := fun t => by
    simpa [Nat.add_zero, backDiag] using zrow_wfmRow_west (2 * q) I0 (by omega) t 0
  have hwheel : ∀ s, zrow L s (2 * q + s + 1) = wfmWheel (2 * q) I0 s := fun s => by
    simpa [backDiag] using zrow_wfmRow_west (2 * q) I0 (by omega) s 1
  have hdiag := zrow_wfmRow_eq_wfmDiag (k0 := 2 * q) (by omega) (by omega) I0
  have hInX : InX L := by
    intro r
    by_cases hr : r < q
    · have hcone : ∀ t k, 1 ≤ k → t + k < 2 * q → zrow L t k = zrow I0 t k := by
        intro t
        induction t with
        | zero =>
          intro k hk1 hk2
          rw [zrow_zero_of_pos _ hk1, zrow_zero_of_pos _ hk1]
          exact hagree k hk1 (by omega)
        | succ t ih =>
          intro k hk1 hk2
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [zrow_succ, zrow_succ, ih (j + 2) (by omega) (by omega),
              ih (j + 1) (by omega) (by omega)]
          cases j with
          | zero => rw [zrow_wall, zrow_wall]
          | succ j => rw [ih (j + 1) (by omega) (by omega)]
      rw [hcone (2 * r) 1 (by omega) (by omega)]
      exact hinit r hr
    · let s := r - q
      have h1 := hdiag (2 * q + 2 * s + 1) (2 * q + 2 * s) (by omega) (by omega)
      rw [show 2 * q + 2 * s + 1 - (2 * q + 2 * s) = 1 by omega,
          show 2 * q + 2 * s = 2 * r by omega] at h1
      rw [h1]
      have h2 := wfmDiag_odd_check (k0 := 2 * q) (by omega) (by omega) I0 (s := s)
      rwa [show 2 * q + 2 * s = 2 * r by omega] at h2
  have hfree : ∀ r, freeWord L r = wfmFree (2 * q) I0 r := fun r => by
    have h := hdiag (2 * r + 2) (2 * r + 1) (by omega) (by omega)
    rwa [show 2 * r + 2 - (2 * r + 1) = 1 by omega] at h
  have hlatch : ∀ t0, zrow L t0 (2 * q + t0 - 1) = true →
      ∀ t, t0 + 1 ≤ t → zrow L t (2 * q + t - 2) = true := by
    intro t0 ht0 t ht
    obtain ⟨d, rfl⟩ : ∃ d, t = t0 + 1 + d := ⟨t - (t0 + 1), by omega⟩
    clear ht
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hs := zrow_succ L t0 (2 * q + t0 - 2)
      rw [show 2 * q + t0 - 2 + 1 = 2 * q + (t0 + 1) - 2 by omega,
          show 2 * q + t0 - 2 + 2 = 2 * q + t0 by omega, hwhite t0] at hs
      rw [hs, show 2 * q + (t0 + 1) - 2 = 2 * q + t0 - 1 by omega, ht0]
      rfl
    | succ d ih =>
      have hs := zrow_succ L (t0 + 1 + d) (2 * q + (t0 + 1 + d) - 2)
      rw [show 2 * q + (t0 + 1 + d) - 2 + 1 = 2 * q + (t0 + 1 + d + 1) - 2 by omega,
          show 2 * q + (t0 + 1 + d) - 2 + 2 = 2 * q + (t0 + 1 + d) by omega,
          hwhite (t0 + 1 + d)] at hs
      rw [show t0 + 1 + (d + 1) = t0 + 1 + d + 1 by omega, hs, ih]
      simp
  exact ⟨hagree, hwhite, hInX, hwheel, hfree, hlatch⟩

private theorem wfmDiag_congr {k0 : Nat} (hk0 : 2 ≤ k0) {I1 I2 : Nat → Bool}
    (h : ∀ k, 1 ≤ k → k < k0 → I1 k = I2 k) :
    ∀ c t, wfmDiag k0 I1 c t = wfmDiag k0 I2 c t := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro t
    match c with
    | 0 => rfl
    | 1 =>
      unfold wfmDiag
      rw [h 1 (Nat.le_refl 1) (by omega)]
    | c0 + 2 =>
      have hp1 : wfmDiag k0 I1 (c0 + 1) = wfmDiag k0 I2 (c0 + 1) := funext (ih (c0 + 1) (by omega))
      have hp2 : wfmDiag k0 I1 c0 = wfmDiag k0 I2 c0 := funext (ih c0 (by omega))
      rw [wfmDiag_succ_succ, wfmDiag_succ_succ, hp1, hp2]
      by_cases hlt : c0 + 2 < k0
      · simp only [hlt, ↓reduceIte, h (c0 + 2) (by omega) hlt]
      · simp only [hlt, ↓reduceIte]

private theorem wfm_k2_cert :
    wfmFree 2 (fun k => k == 1) 3 = false ∧ wfmFree 2 (fun k => k == 1) 4 = false := by
  decide +kernel

private theorem wfm_k4_cert :
    (wfmFree 4 (fun k => (3 : Nat).testBit (k - 1)) 2 = false ∧
      wfmFree 4 (fun k => (3 : Nat).testBit (k - 1)) 3 = false) ∧
    (wfmFree 4 (fun k => (5 : Nat).testBit (k - 1)) 2 = false ∧
      wfmFree 4 (fun k => (5 : Nat).testBit (k - 1)) 3 = false) := by
  decide +kernel

/-- At `k0 = 2`, NO `InX` row with a permanently white diagonal `2 + t` can avoid
`00` in `freeWord` (it fails `golden` at `r = 3, 4`, ticks `7, 9`, regardless of
what lies west of `2 + t`). -/
theorem wfm_k2_golden_fails {L : Nat → Bool} (hX : InX L)
    (hw : ∀ t, zrow L t (2 + t) = false) :
    freeWord L 3 = false ∧ freeWord L 4 = false := by
  have h1 : L 1 = true := hX 0
  have hu := (wfm_unique_wheel (q := 1) (by decide) hX hw).2.2
  have hc : ∀ r, wfmFree 2 L r = wfmFree 2 (fun k => k == 1) r := fun r =>
    wfmDiag_congr (by decide) (fun k hk1 hk2 => by
      have hk : k = 1 := by omega
      subst hk; exact h1) _ _
  rw [hu 3, hu 4, hc 3, hc 4]
  exact wfm_k2_cert

/-- At `k0 = 4`, NO `InX` row with a permanently white diagonal `4 + t` can avoid
`00` in `freeWord` (both valid interiors fail `golden` at `r = 2, 3`, ticks `5, 7`). -/
theorem wfm_k4_golden_fails {L : Nat → Bool} (hX : InX L)
    (hw : ∀ t, zrow L t (4 + t) = false) :
    freeWord L 2 = false ∧ freeWord L 3 = false := by
  have h1 : L 1 = true := hX 0
  have h23 : L 2 ≠ L 3 := (Rule30ZeroBoundary.survive_iff L h1).mp (hX 1)
  have hu := (wfm_unique_wheel (q := 2) (by decide) hX hw).2.2
  cases hl2 : L 2 <;> cases hl3 : L 3
  · exact absurd (hl2.trans hl3.symm) h23
  · have hc : ∀ r, wfmFree 4 L r = wfmFree 4 (fun k => (5 : Nat).testBit (k - 1)) r := fun r =>
      wfmDiag_congr (by decide) (fun k hk1 hk2 => by
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
        · exact h1
        · exact hl2
        · exact hl3) _ _
    rw [hu 2, hu 3, hc 2, hc 3]
    exact wfm_k4_cert.2
  · have hc : ∀ r, wfmFree 4 L r = wfmFree 4 (fun k => (3 : Nat).testBit (k - 1)) r := fun r =>
      wfmDiag_congr (by decide) (fun k hk1 hk2 => by
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
        · exact h1
        · exact hl2
        · exact hl3) _ _
    rw [hu 2, hu 3, hc 2, hc 3]
    exact wfm_k4_cert.1
  · exact absurd (hl2.trans hl3.symm) h23

/-- Single-white-wheel golden mortality hypothesis: for every even separation
`2 * q` (`q >= 1`) and every valid interior `I0`, the deterministic white-wheel
feedback machine `WFM(2 * q, I0)` eventually emits `00` in its `freeWord`. -/
def WFMGolden : Prop :=
  ∀ (q : Nat), 1 ≤ q → ∀ (I0 : Nat → Bool),
    (∀ r, r < q → zrow I0 (2 * r) 1 = true) →
    ∃ r, wfmFree (2 * q) I0 r = false ∧ wfmFree (2 * q) I0 (r + 1) = false

/-- `WFMGolden` excludes eventual period 2 of the single seed's centre column:
every finite-west period-2 evolution forms a same-parity permanently white
western wheel (`w = 2` for even onset, `w = 7` for odd onset), which locks its
centre into `WFM(2 * q, I0)` and forces `00` in `freeWord`, contradicting
`Rule30PeriodTwo.golden`. -/
theorem not_eventually_period_two_of_wfm_golden (hW : WFMGolden) :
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
    rw [hL (2 * k) 1 (Nat.le_refl 1)]
    exact m1_even halt k
  -- Shift by an even time `t0 = 10` so both `w = 2` and `w = 7` are already white
  let L' := zrow (leftRow m) 10
  have hInX' : InX L' := fun k => by
    dsimp [L']
    rw [← zrow_shift, show 10 + 2 * k = 2 * (5 + k) by omega]
    exact hInX (5 + k)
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
  -- Pick white wheel `w = 2` if `m` is even, `w = 7` if `m` is odd -> even separation `2 * q`!
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · let q := (m + 10 - 2) / 2
    have hq2 : 2 * q = m + 10 - 2 := by dsimp [q, m]; omega
    have hw : ∀ t, zrow L' t (2 * q + t) = false := fun t => by
      dsimp [L']
      rw [← zrow_shift, hq2, show m + 10 - 2 + t = m + (10 + t) - 2 by dsimp [m]; omega]
      exact E_two_white (by dsimp [m]; omega) hedge hfin (10 + t) (by omega)
    obtain ⟨r, hr0, hr1⟩ := hW q (by dsimp [q, m]; omega) L' (fun u _ => hInX' u)
    have hu := (wfm_unique_wheel (q := q) (by dsimp [q, m]; omega) hInX' hw).2.2
    exact hgold' r ⟨(hu r).trans hr0, (hu (r + 1)).trans hr1⟩
  · let q := (m + 10 - 7) / 2
    have hq2 : 2 * q = m + 10 - 7 := by dsimp [q, m]; omega
    have hw : ∀ t, zrow L' t (2 * q + t) = false := fun t => by
      dsimp [L']
      rw [← zrow_shift, hq2, show m + 10 - 7 + t = m + (10 + t) - 7 by dsimp [m]; omega]
      exact E_seven_white (by dsimp [m]; omega) hedge hfin (10 + t) (by omega)
    obtain ⟨r, hr0, hr1⟩ := hW q (by dsimp [q, m]; omega) L' (fun u _ => hInX' u)
    have hu := (wfm_unique_wheel (q := q) (by dsimp [q, m]; omega) hInX' hw).2.2
    exact hgold' r ⟨(hu r).trans hr0, (hu (r + 1)).trans hr1⟩

end Ruliology.CellularAutomata.Rule30Wall1Wheels
