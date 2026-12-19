module
public import Excess
public import FourLog

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen
namespace Full

/-- A variable memory with arbitrary excess above four logarithms.
Only the average excess on opposing white dates is charged. -/
theorem fourExcess {D N H : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F)
    {target : Nat → Bool} {price memory : Nat → Nat}
    (keep : Kept F N memory target)
    (cost : ∀ t ≥ N, cell t 0 = false → F (aligned D t) ≠ target t →
      memory t ≤ 4*t.log2 + H + price t)
    (small : Small price)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬EventuallyPeriodic target := by
  apply blockExcess (b:=391) (C:=24) hd loss (by decide) (by decide) _ keep cost small ep
  intro A P _ _ per
  refine ⟨A,Nat.le_refl _,fun m _ => sevenCap per ?_⟩
  change 24 * 63^(1564*m) ≤ 24 * 2^(390*m) * 53^(1564*m)
  rw [Nat.mul_assoc 24,Nat.pow_mul 63,Nat.pow_mul 2,Nat.pow_mul 53,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left block1564 _)

end Full
end Ruliology.CellularAutomata.Rule30DiagonalReversal
