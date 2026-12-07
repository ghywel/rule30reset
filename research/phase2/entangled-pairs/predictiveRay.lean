/-! Exact finite truth tables for Rule 30's light-speed pair forecasts.
Bit j in the initial word is the physical site i+j. At age u, bit j in
the ray coordinates is the physical site i+j+u. -/
namespace PairRay

def rule (a b c : Bool) := xor a (b || c)

def ray (f : Nat → Bool) : Nat → Nat → Bool
  | 0, j => f j
  | u+1, j => rule (ray f u j) (ray f u (j+1)) (ray f u (j+2))

/-- This recurrence reads the actual spacetime history along an eastern ray. -/
theorem ray_spec {H : Nat → Int → Bool}
    (law : ∀ t x, H (t+1) x = rule (H t (x-1)) (H t x) (H t (x+1)))
    (t : Nat) (i : Int) (u j : Nat) :
    ray (fun k => H t (i+k)) u j = H (t+u) (i+j+u) := by
  induction u generalizing j with
  | zero => simp [ray]
  | succ u ih =>
    rw [ray, ih, ih, ih, show t+(u+1) = (t+u)+1 by omega, law]
    congr 1 <;> congr 1 <;> omega

/-- Any assignment outside the first 2u+1 cells has no effect on the ray at u. -/
theorem ray_cone (f g : Nat → Bool) (u j : Nat)
    (h : ∀ k, j ≤ k → k ≤ j+2*u → f k = g k) : ray f u j = ray g u j := by
  induction u generalizing j with
  | zero => exact h j (by omega) (by omega)
  | succ u ih =>
    simp only [ray]
    congr 1 <;> apply ih <;> intro k lo hi <;> apply h <;> omega

def changes (f : Nat → Bool) (d : Nat) :=
  xor (ray f (d+1) 0) (ray f d 1)

def hits (gapMinusOne : Nat) (complement : Bool) :=
  ((List.range (2^(2*(gapMinusOne+1)+1))).countP fun w =>
    changes w.testBit gapMinusOne == xor (w.testBit 0) complement)

theorem one_step_change : hits 0 false = 6 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem four_step_change : hits 3 true = 288 := by decide

private def packedStep (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))

private def packed (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => packedStep (packed w n)

theorem packed_spec (w t j : Nat) : (packed w t).testBit j = ray w.testBit t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp [packed, packedStep, ray, rule, Nat.testBit_xor, Nat.testBit_or,
      Nat.testBit_shiftRight, Nat.add_comm, ih]

/-- Bit w gives the predicted eastern colour after the paired five-symbol
past w, with 2*western+eastern and the newest symbol least significant.
It is exactly the set of byte-2 positions of predictive-adjacent-table.bin. -/
def fiveDecoder : Nat :=
  0x30601020020402000000000000000000200412200204322000041220000432600000102000040200303000040200000020400001020000000004122000043260000000000000000030300004020000000000000000000000000402000000303030601020020402003030000402000000201412240204322

def fivePast (w : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => let row := packed w t
           4*fivePast w t + 2*(row.testBit (4-t)).toNat + (row.testBit (5-t)).toNat

def fiveSuccess (w : Nat) : Bool :=
  fiveDecoder.testBit (fivePast w 5) == (packed w 5).testBit 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
/-- Sites 4 and 5 are observed from ticks 0 to 4; the target site 5 at
tick 5 is at moving index zero. -/
theorem five_decoder_correct_count : (List.range 2048).countP fiveSuccess = 1856 := by decide

end PairRay
