import CodeClock

/-!
# Least code periods through seven extra letters

These are the prefix maxima of the opening right-diagonal periods from
Rule30UniversalStart. We check the small values directly here. The general
upper bound handles five of the seven widths. At width four we check the
six-bit odd edge at eight ticks. The single odd unit attains all seven maxima.
-/
namespace SplitForecast.CodeClock
open Ruliology.CellularAutomata
open Rule30GateClocks (orbit col prefixExp prefix_period_iff)

private def bits6 (a b c d e : Bool) : Row
  | 0 => true
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => e

private theorem check6 : ∀ a b c d e : Bool, prefixExp gates (bits6 a b c d e) 6 ≤ 3 := by
  decide +kernel

private theorem width4 (z : Row) (hz : z 0 = true) : prefixExp gates z 6 ≤ 3 := by
  let u := bits6 (z 1) (z 2) (z 3) (z 4) (z 5)
  have eq (t : Nat) : ∀ i < 6, orbit gates z t i = orbit gates u t i := by
    induction t with
    | zero =>
      intro i hi
      match i with
      | 0 => exact hz
      | 1 | 2 | 3 | 4 | 5 => rfl
      | _+6 => omega
    | succ t ih =>
      intro i hi
      match i with
      | 0 => simp only [orbit,Rule30GateClocks.step,ih 0 (by decide)]
      | 1 => simp only [orbit,Rule30GateClocks.step,ih 0 (by decide),ih 1 (by decide)]
      | j+2 =>
        simp only [orbit,Rule30GateClocks.step,ih (j+2) hi,ih (j+1) (by omega),ih j (by omega)]
  have v := (prefix_period_iff gates u 6 (2^3)).mpr
    (Nat.pow_dvd_pow 2 (check6 _ _ _ _ _))
  have div : 2 ^ prefixExp gates z 6 ∣ 2^3 := by
    apply (prefix_period_iff _ _ _ _).mp
    intro i hi t
    cases i with
    | zero => rfl
    | succ j =>
      change orbit gates z (t+2^3) j = orbit gates z t j
      rw [eq _ _ (by omega),eq _ _ (by omega)]
      exact v _ hi _
  by_cases small : prefixExp gates z 6 ≤ 3
  · exact small
  have l : 2^4 ∣ 2^3 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4 ≤ prefixExp gates z 6 by omega)) div
  exact False.elim ((by decide : ¬ (2:Nat)^4 ∣ 2^3) l)

def startExp : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 | 4 => 3
  | 5 => 4
  | _ => 5

private theorem example_start : ∀ i : Fin 7,
    prefixExp gates (fun j => decide (j=0)) (i.val+1+2) = startExp (i.val+1) := by
  decide +kernel

private theorem short_upper (z : Row) (hz : z 0 = true) (h : Nat) (lo : 1 ≤ h) (hi : h ≤ 7) :
    prefixExp gates z (h+2) ≤ startExp h := by
  by_cases four : h = 4
  · subst h; exact width4 z hz
  by_cases two : h = 2
  · subst h
    have u := upper z hz 1
    have v := Rule30GateClocks.prefixExp_succ_cases gates z 3
    change prefixExp gates z 3 ≤ 1 at u
    change prefixExp gates z (3+1) ≤ 2
    omega
  apply Nat.le_trans (upper z hz h)
  obtain rfl | rfl | rfl | rfl | rfl : h=1 ∨ h=3 ∨ h=5 ∨ h=6 ∨ h=7 := by omega
  all_goals decide +kernel

/-- Least positive periods in the length of the stripe, for h from one
through seven, are 2, 4, 8, 8, 16, 32, 32 respectively. -/
theorem short_periods {K m h p : Nat} (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (lo : 1 ≤ h) (hi : h ≤ 7) : Repeats K h p ↔ 2 ^ startExp h ∣ p := by
  rw [divides_iff wide short lo]
  constructor
  · intro u
    have w := u (fun j => decide (j=0)) rfl
    have r := example_start ⟨h-1,by omega⟩
    simp only [Nat.sub_add_cancel lo] at r
    rwa [r] at w
  intro v z hz
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (short_upper z hz h lo hi)) v

end SplitForecast.CodeClock
