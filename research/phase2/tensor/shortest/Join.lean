module

public import Speed

/-!
# Persistence and extremal histories under perpetual black drive
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30PulseRelay.EchoGeometry (WBAt)

def Driven (x : Row) : Prop := ∀ s, evol x s 0 = true

/-- A finished wall persists for as long as the drive continues. -/
theorem persist {x : Row} {k t u : Nat} (h : Driven x) (a : WBAt x t 0 k)
    (le : t ≤ u) : WBAt x u 0 k := by
  induction le with
  | refl => exact a
  | @step s _ ih =>
    intro i lo hi
    have b := ih i lo hi
    have west : evol x s (0+2*(i:Int)-1-1) = true := by
      by_cases e : i = 1
      · rw [show 0+2*(i:Int)-1-1 = 0 by omega]
        exact h s
      rw [show 0+2*(i:Int)-1-1=0+2*((i-1:Nat):Int) by omega]
      exact (ih (i-1) (by omega) (by omega)).2
    rw [evol,evol,show 0+2*(i:Int)-1+1=0+2*i by omega,west,b.1,b.2]
    exact ⟨rfl,rfl⟩

/-- Any already finished k pairs can be extended by b pairs in H b ticks. -/
theorem append_H {x : Row} {k t : Nat} (h : Driven x) (a : WBAt x t 0 k)
    (b : Nat) : WBAt x (t + H b) 0 (k+b) := by
  intro i lo hi
  by_cases small : i ≤ k
  · exact persist h a (by omega) i lo small
  have run : ∀ s, s < H b → evol x (t+s) (2*(k:Int)) = true := by
    intro s _
    by_cases e : k=0
    · rw [show 2*(k:Int) = 0 by omega]
      exact h _
    have q := (persist h a (u:=t+s) (by omega) k (by omega) (by omega)).2
    rwa [Int.zero_add] at q
  have p := builds_H x _ _ _ run (i-k) (by omega) (by omega)
  rwa [show 2*(k:Int)+2*((i-k:Nat):Int)=0+2*i by omega] at p

/-- The worst build time for n pairs is attained by a perpetually driven history. -/
theorem H_witness (n : Nat) : ∃ x : Row, Driven x ∧ ∀ t, WBAt x t 0 n → H n ≤ t := by
  by_cases z : H n = 0
  · exact ⟨conf (fun _ => false) (fun _ => true), (realize _ _).2,fun _ _ => by omega⟩
  apply Classical.byContradiction
  intro no
  have wall : Wall n (H n-1) := by
    intro x hx
    let y := conf x (fun _ => true)
    have hy : Driven y := (realize x _).2
    have py : WBAt y (H n-1) 0 n := by
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨y,hy,?_⟩
      intro t a
      exact Nat.le_of_not_gt (fun h => bad (persist hy a (by omega)))
    have eq (p : Int) (hp : 1 ≤ p) : evol y (H n-1) p = evol x (H n-1) p :=
      ahead (K:=H n-1) (fun i hi => (realize x _).1 i hi)
        (fun s hs => (hy s).trans (hx s hs).symm) _ _ (by omega) (by omega)
    intro i lo hi
    rw [← eq _ (by omega),← eq _ (by omega)]
    exact py i lo hi
  have := (H_le_iff _ _).mpr wall
  omega

end Ruliology.CellularAutomata.Rule30SharpPrefix
