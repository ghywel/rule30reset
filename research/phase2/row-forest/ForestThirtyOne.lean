import Ruliology.CellularAutomata.Rule30CompletePacket

namespace RowForest.PacketBridge
open Ruliology.CellularAutomata Rule30RowForest Rule30CompletePacket

/-- If the middle pair has joined, the boundary ages in Galindo’s two
successive clock-sixteen groups all reduce to a single centre clearance. -/
theorem thirty_one_empty_of_middle {s : Nat} (late : 1025 ≤ s) (phase : s%32 = 17)
    (middle : clearance (s+15) = clearance (s+16)) (j : Nat) (hj : j ≤ 31) :
    clearance (s+j) = clearance s := by
  by_cases early : j ≤ 15
  · exact fifteen_empty s late (by omega) j early
  have west := fifteen_empty s late (by omega) 15 (by decide)
  have east := fifteen_empty (s+16) (by omega) (by omega) (j-16) (by omega)
  rw [show s+16+(j-16) = s+j by omega] at east
  exact east.trans (middle.symm.trans west)

/-- An entire surviving group starts at 17 modulo 32. Its next 31
root slots are empty, once that group's middle join falls past onset T. -/
theorem thirty_one_empty {T : Nat}
    (extra : ∀ m ≥ T, m%32 = 1 → clearance (m-1) = clearance m)
    (s : Nat) (late : 1025 ≤ s) (onset : T ≤ s+16) (phase : s%32=17)
    (j : Nat) (hj : j ≤ 31) : clearance (s+j) = clearance s := by
  apply thirty_one_empty_of_middle late phase _ j hj
  simpa only [show s+16-1 = s+15 by omega] using extra (s+16) onset (by omega)

#print axioms thirty_one_empty
end RowForest.PacketBridge
