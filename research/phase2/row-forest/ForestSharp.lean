import TransitionPackets
import ForestFiniteCheck

namespace RowForest.Transition
open Ruliology.CellularAutomata.Rule30RowForest RowForest.FiniteCheck

/-- This root still carries the 105 centre ticks [130265,130370). -/
theorem last_packet : clearance 91808 = 130265 ∧ clearance 91809 = 130370 :=
  ⟨clearance_91808, clearance_91809⟩

/-- Exact singleton replay below the uniform final-wheel transfer. Five
constant blocks of clearances cover these sixteen sources. -/
theorem finite_bridge (s : Nat) (lo : 91841 ≤ s) (hi : s ≤ 92321) (phase : s%32=1) :
    clearance (s-1) = clearance s := by
  by_cases h₁ : s ≤ 92097
  · exact same_plateau (by omega) h₁ (clearance_91840.trans clearance_92097.symm)
  by_cases h₂ : s ≤ 92129
  · exact same_plateau (by omega) h₂ (clearance_92128.trans clearance_92129.symm)
  by_cases h₃ : s ≤ 92193
  · exact same_plateau (by omega) h₃ (clearance_92160.trans clearance_92193.symm)
  by_cases h₄ : s ≤ 92257
  · exact same_plateau (by omega) h₄ (clearance_92224.trans clearance_92257.symm)
  exact same_plateau (by omega) hi (clearance_92288.trans clearance_92321.symm)

#print axioms last_packet
#print axioms finite_bridge
end RowForest.Transition
