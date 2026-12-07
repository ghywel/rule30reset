import ForestCutoff
import ForestSharp

namespace M269.Carrier
open Ruliology.CellularAutomata.Rule30RowForest RowForest.Transition

private theorem boundary_verified : boundaryClears := by
  refine ⟨last_packet.1, last_packet.2, ?_⟩
  intro m lo hi phase
  exact finite_bridge m (by omega) (by omega) phase

/-- The final exception is root 91,809 and its packet contains exactly 105 ticks. -/
theorem last_exception_interval (t : Nat) :
    carries 91809 t ↔ 130265 ≤ t ∧ t < 130370 :=
  (last_exception boundary_verified).1 t

theorem only_phase_seventeen {m t : Nat} (later : 91809 < m) (h : carries m t) :
    m%32 = 17 := (last_exception boundary_verified).2.1 m t later h

/-- From the group beginning at 91,825 each following group of 32 has
31 empty slots. The preceding group contains the nonempty root 91,809. -/
theorem sharp_thirty_one {s j : Nat} (late : 91825 ≤ s) (phase : s%32 = 17) (hj : j ≤ 31) :
    clearance (s+j) = clearance s := by
  apply RowForest.PacketBridge.thirty_one_empty (T := 91841) _ s (by omega) (by omega) phase j hj
  intro m hm hp
  by_cases large : 92353 ≤ m
  · exact late_empty large hp
  · exact finite_bridge m hm (by omega) hp

/-- Each centre tick from 130,370 has a unique carrying root. Its residue is 17. -/
theorem sharp_tick_class {t : Nat} (late : 130370 ≤ t) :
    ∃ m, carries m t ∧ m%32 = 17 ∧ ∀ n, carries n t → n=m := by
  obtain ⟨m,hm⟩ := every_tick_has_root t
  exact ⟨m,hm,(last_exception boundary_verified).2.2 m t late hm, fun _ hn => root_unique hn hm⟩

/-- The preceding tick belongs to a root in the other formerly free phase. -/
theorem preceding_tick : carries 91809 130369 ∧ 91809%32 = 1 :=
  ⟨(last_exception_interval _).2 (by decide), by decide⟩

#print axioms sharp_tick_class
#print axioms preceding_tick
end M269.Carrier
