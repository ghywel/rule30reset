module

public import Ruliology.CellularAutomata.Rule30SparsePhase
public import Ruliology.CellularAutomata.Rule30DiagonalReversal

/-!
# From a unique changing phase to simultaneous reversal

A separate application for the single seed. Neither the sparse proof
nor the general diagonal observation theorem imports this module.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseBridge
open Rule30Jen Rule30Realization Rule30FivePairRelay Rule30SparsePhase Rule30DiagonalReversal

/-- One phase, selected before the start and lag, serves all prescribed
positive multiples of p. Each reversal is simultaneous through depth 2p. -/
theorem prescribedAtSparsePhase {T p : Nat} (hp : 0 < p) (clock : Clock T p)
    (no : NoSplit (count (fun t => cell t 0) T p) p) :
    ∃ r < p, ∀ S ≥ T+p, ∀ h > 0, p ∣ h → Reversal T p r S h := by
  have per : ∀ t ≥ T, evol seed (t+p) 0 = evol seed t 0 := by
    intro t ht
    rw [evol_seed,evol_seed]
    exact clock _ _ (by omega) ht (by
      rw [show t+p-T=t-T+p by omega, Nat.add_mod_right])
  obtain ⟨r,hr,fixed⟩ := single hp per (by simpa only [evol_seed] using no)
  have one : OneFree T (T+p) p r := by
    intro a b ha hb eq ne
    change cell a (0-1) = cell b (0-1)
    simpa only [evol_seed] using fixed a b ha hb eq ne
  exact ⟨r,hr,fun _ a _ b c => prescribed hp clock one (by omega) a b c⟩

end Ruliology.CellularAutomata.Rule30SparseBridge
