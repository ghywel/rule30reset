module
public import FalseLimit

/-! A separate finite row that attains the 2p+2 deadline for p=2. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPass
open Rule30Realization Rule30EntryStreams Rule30FalseLimit

def start (x : Int) := decide (x = -3 ∨ x = -1)
def trial (t : Nat) := decide (t % 2 = 0)
def accepted (t : Nat) :=
  reading (trial (t+2)) (evol start t) = (trial t ^^ trial (t+1))

theorem eligible :
    (∀ t, trial (t+2) = trial t) ∧
    (∀ t, trial t = true → trial (t+1) = true → trial (t+2) = false) ∧
    Marker trial 1 := by
  refine ⟨?_,?_,?_⟩
  · intro t
    simp [trial]
  · intro t
    simp [trial]
    omega
  · unfold Marker
    decide

set_option maxHeartbeats 2000000 in
theorem six :
    evol start 0 0 ≠ trial 0 ∧ (∀ t : Fin 6, accepted t.val) ∧ ¬ accepted 6 := by
  unfold accepted
  decide +kernel

end Ruliology.CellularAutomata.Rule30SharpPass
