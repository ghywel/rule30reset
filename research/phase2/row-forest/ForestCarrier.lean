import ForestItineraries
import ForestThirtyOne
import Physical32

/-! A late source in phase 1 modulo 32 meets its predecessor before either sweep
has crossed the centre. Galindo's fifteen empty slots then leave only phase 17. -/
namespace M269.Carrier

open Ruliology.CellularAutomata Rule30Diagonals Rule30RowForest
open RowForest.Clock RowForest.PacketBridge M269.Physical32 M269.Trace

private theorem clock_mul {w t : Nat} (h : covered w t = true) (q : Nat) :
    singletonWheel w (t+q*32) = singletonWheel w t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ←Nat.add_assoc]
    exact (physical_clock (covered_mono h (show t ≤ t+q*32 by omega))).trans ih

private theorem read_agrees {w t : Nat} (h : covered w t = true) (q : Nat) :
    singletonWheel w (t+q*32) = model w t := by
  have width_ok := covered_width h
  have late : covered w (epoch+t%32) = true := by simp [covered,epoch]; omega
  have sync := clock_mul late (t/32)
  rw [show epoch+t%32+t/32*32=t+3704*32 by unfold epoch; omega] at sync
  exact ((clock_mul h q).trans (clock_mul h 3704).symm).trans
    (sync.trans (sample width_ok t))

private theorem transfer {r d k : Nat} (cert : trace covered r d = ⟨d,k,true⟩) (q : Nat) :
    waits singletonWheel (r+q*32) d = k := by
  obtain ⟨_,delay,zone⟩ := trace_sound covered r d
  rw [cert] at delay zone
  have trace_eq := translated_waits (delta := q*32) (r := r) (d := d)
    (F := model) (G := singletonWheel) (fun i hi => read_agrees (zone rfl i hi) q)
  exact trace_eq.trans delay.symm

/-- After s has crossed 62,579 columns both sweeps are at age s+26,177,
at the common next site 62,579−s. -/
theorem late_meeting {s : Nat} (late : 92353 ≤ s) (phase : s%32=1) :
    cut (s-1) (-((s-1:Nat):Int)) 62578 = s+26177 ∧
    cut s (-(s:Int)) 62579 = s+26177 := by
  let q := (s-92353)/32
  have e : s = 92353+q*32 := by dsimp [q]; omega
  have lo := transfer older_trace q
  have hi := transfer younger_trace q
  rw [show 92352+q*32 = s-1 by omega] at lo
  rw [←e] at hi
  rw [cut_eq_waits,cut_eq_waits,lo,hi]
  omega

/-- One column earlier the two ages still differ. A meeting before this cut
would persist to it, so 62,579 is the first meeting depth. -/
theorem penultimate_cut {s : Nat} (late : 92353 ≤ s) (phase : s%32=1) :
    cut (s-1) (-((s-1:Nat):Int)) 62577 + 1 = cut s (-(s:Int)) 62578 := by
  let q := (s-92353)/32
  have e : s = 92353+q*32 := by dsimp [q]; omega
  have lo := transfer older_previous q
  have hi := transfer younger_previous q
  rw [show 92352+q*32 = s-1 by omega] at lo
  rw [←e] at hi
  rw [cut_eq_waits,cut_eq_waits,lo,hi]
  omega

theorem no_earlier_meeting {s d : Nat} (late : 92353 ≤ s) (phase : s%32=1) (early : d < 62578) :
    cut (s-1) (-((s-1:Nat):Int)) d ≠ cut s (-(s:Int)) (d+1) := by
  intro together
  have site : -((s-1:Nat):Int)+(d:Int) = -(s:Int)+((d+1:Nat):Int) := by omega
  have still := cut_continue site together (62577-d)
  rw [show d+(62577-d) = 62577 by omega,
      show d+1+(62577-d) = 62578 by omega] at still
  have := penultimate_cut late phase
  omega

theorem late_empty {s : Nat} (late : 92353 ≤ s) (phase : s%32=1) :
    clearance (s-1) = clearance s := by
  obtain ⟨lo,hi⟩ := late_meeting late phase
  have e : s-1+1=s := by omega
  have result := clearance_eq_of_meeting (r := s-1) (d := 62578) (by omega)
    (by rw [e]; exact lo.trans hi.symm)
  rwa [e] at result

/-- Thirty-one of every 32 late packet slots are empty. -/
theorem late_thirty_one {s j : Nat} (late : 92337 ≤ s) (phase : s%32=17) (hj : j≤31) :
    clearance (s+j) = clearance s :=
  thirty_one_empty (fun _ a b => late_empty a b) s (by omega) (by omega) phase j hj

#print axioms late_meeting
#print axioms late_thirty_one
end M269.Carrier
