import Ruliology.CellularAutomata.Rule30Prize

namespace PrizePartner
open Ruliology.CellularAutomata
open Rule30Jen (cell EventuallyPeriodic common_period periodic_column_unique)

/-- An eventually periodic disagreement rhythm with one fixed, distinct
partner of the prize column would suffice for Problem 1. The two samples
may have different fixed time offsets. -/
theorem problem1_of_partner {j : Int} (distinct : j ≠ 0) (u v : Nat)
    (mask : EventuallyPeriodic (fun t => xor (cell (t+u) 0) (cell (t+v) j))) :
    Rule30Prize.Problem1 := by
  intro per
  obtain ⟨a,p,hp,centre⟩ := per
  have shifted : EventuallyPeriodic (fun t => cell (t+u) 0) := by
    refine ⟨a,p,hp,?_⟩
    intro t ht
    change cell (t+p+u) 0 = _
    rw [show t+p+u=t+u+p by omega]
    exact centre (t+u) (by omega)
  obtain ⟨T,P,positive,hc,hm⟩ := common_period shifted mask
  have other : EventuallyPeriodic (fun t => cell t j) := by
    refine ⟨T+v,P,positive,?_⟩
    intro t ht
    let s := t-v
    have old : T ≤ s := by dsimp [s]; omega
    have maskStep := hm s old
    change xor (cell (s+P+u) 0) (cell (s+P+v) j) = xor (cell (s+u) 0) (cell (s+v) j) at maskStep
    have same := hc s old
    change cell (s+P+u) 0 = cell (s+u) 0 at same
    rw [same, show s+P+v=t+P by dsimp [s]; omega, show s+v=t by dsimp [s]; omega] at maskStep
    exact Bool.xor_right_inj.mp maskStep
  exact distinct (periodic_column_unique j 0 other ⟨a,p,hp,centre⟩)

end PrizePartner
