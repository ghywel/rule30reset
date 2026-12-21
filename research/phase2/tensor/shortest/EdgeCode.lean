module

public import East

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30EasternRuns (Patch)
open Rule30ZeroBoundaryBarriers (evol_restart)

/-- One suffix works wherever this diagonal appears, at any starting tick,
even in a history with no preceding black run. -/
theorem code_edge (target : Row) (j : Nat) :
    ∃ v : Nat → Bool, ∀ (K : Nat) (x : Row), Edge x K j →
      ((∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) ↔ Patch x (K+j) j target) := by
  obtain ⟨v, hv⟩ := force target j
  refine ⟨v, fun K x ex => ?_⟩
  let w := fun t => if t < K+pre j then true else v (t-(K+pre j))
  let y := conf (fun _ => false) w
  have trace (s : Nat) : evol y s 0 = w s := (realize _ _).2 s
  have hit : Patch y (K+pre j+j) j target := by
    apply hv y K
    intro i _
    rw [trace]
    simp [w, word, show K+i-(K+pre j)=i-pre j by omega]
  have ey : Edge (evol y (pre j)) K j := by
    intro t ht
    have dark : ∀ n, n < K+pre j → evol y n 0 = true := by
      intro n hn
      rw [trace]
      simp [w,hn]
    have b := boundary y (m:=(j+1)/2) dark (by unfold pre; omega) t (by omega)
    simp only [evol_restart,show pre j+(K+t)=K+pre j+t by omega]
    exact ⟨fun _ => b.1,b.2⟩
  have read (i : Nat) : evol (evol y (pre j)) (K+i) 0 = v i := by
    rw [evol_restart,trace]
    simp [w,show ¬pre j+(K+i)<K+pre j by omega,show pre j+(K+i)-(K+pre j)=i by omega]
  have e := agree_edge ex ey
  simp only [read,evol_restart,show pre j+(K+j)=K+pre j+j by omega] at e
  rw [e]
  exact forall_congr' fun p => forall_congr' fun lo => forall_congr' fun hi => by rw [hit p lo hi]

end Ruliology.CellularAutomata.Rule30SharpPrefix
