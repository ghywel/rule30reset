import Init

/-!
# Single seed, age 64

Bit zero is the right edge. At age t physical coordinate i is bit t-i.
The rising centre index in trace compensates for the extra rightmost cell.
All masks below are relative to the actual seed row.
-/

namespace SplitForecast.Spot

def grow (x : Nat) : Nat := x ^^^ ((x <<< 1) ||| (x <<< 2))

def seed : Nat → Nat
  | 0 => 1
  | t+1 => grow (seed t)

/-- Read n centre cells, earliest most significant, on a row of age t. -/
def trace : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, t, x => (((x >>> t) &&& 1) <<< n) ||| trace n (t+1) (grow x)

/-- Toggle any subset of sites +3 through +13 on the actual row at 64.
The low bit of the mask is site +13. -/
def changed (m : Nat) := seed 64 ^^^ (m <<< (64-13))

def flip (x i : Nat) := x ^^^ (1 <<< (64-i))

theorem pin_east :
    (seed 64).testBit 64 = true ∧ (seed 64).testBit 63 = false ∧
    (seed 64).testBit 62 = true := by decide +kernel

theorem original : trace 13 64 (seed 64) = 0b1111000011110 := by decide +kernel

/-- For every eastern completion in the 13-step cone the centre agrees
through tick 76, including all three changes of colour. -/
theorem through_76 (m : Nat) (hm : m < 2^11) :
    trace 13 64 (changed m) = 0b1111000011110 := by
  have h : ((List.range (2^11)).all fun y =>
    trace 13 64 (changed y) == 0b1111000011110) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h m (List.mem_range.mpr hm))

/-- None of the eleven single flips can affect even the next bit. -/
theorem singles_through_77 (i : Nat) (lo : 3 ≤ i) (hi : i ≤ 13) :
    trace 14 64 (flip (seed 64) i) = trace 14 64 (seed 64) := by
  have h : ((List.range 14).all fun j =>
    decide (j < 3) || (trace 14 64 (flip (seed 64) j) == trace 14 64 (seed 64))) = true := by
    decide +kernel
  have a := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  rw [decide_eq_false (show ¬i < 3 by omega), Bool.false_or] at a
  exact eq_of_beq a

/-- The two flips together change only tick 77 of the fourteen readings. -/
theorem double_at_77 :
    trace 14 64 (flip (flip (seed 64) 3) 7) = (trace 14 64 (seed 64) ^^^ 1) := by
  decide +kernel

end SplitForecast.Spot
