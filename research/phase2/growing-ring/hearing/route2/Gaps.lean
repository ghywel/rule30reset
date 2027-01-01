module

public import Genesis
public import Unfrozen

/-! Two other ways to observe the same short-period histories. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Hearing
variable {x : Space} {a c : Int} {S T p : Nat}

/-- Leaving the middle column unobserved costs a transient but no period factor. -/
theorem gap_two (hx : Full x) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c)
    (f : ∀ t, S ≤ t → x (t+p) (c-2) = x t (c-2)) :
    ∃ u, S ≤ u ∧ Pair x c (u+1) p := by
  have ex : ∃ u, S ≤ u ∧ x u c = true := by
    apply Classical.byContradiction
    intro no
    exact full_unfrozen hx black c S false (fun t ht => by
      cases b : x t c
      · rfl
      · exact False.elim (no ⟨t,ht,b⟩))
  obtain ⟨u,hu,g⟩ := ex
  refine ⟨u,hu,fun t ht => e t (by omega),?_⟩
  intro t ht
  induction ht with
  | refl =>
    rw [show u+1+p=u+p+1 by omega,hx,hx,show c-1-1=c-2 by omega,show c-1+1=c by omega,
      e _ hu,f _ hu,g]; simp [rule]
  | @step t ht ih =>
    change u+1 ≤ t at ht
    rw [show t+1+p=t+p+1 by omega,hx,hx,show c-1-1=c-2 by omega,show c-1+1=c by omega,
      e _ (by omega),f _ (by omega),ih]

theorem gap_two_short (hx : Full x) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true)
    (hp : 0 < p) (lt : p < 36) (e : ∀ t, S ≤ t → x (t+p) c = x t c)
    (f : ∀ t, S ≤ t → x (t+p) (c-2) = x t (c-2)) :
    (p=14 ∨ p=28) ∧ ∃ z, Copies x z := by
  obtain ⟨u,_,h⟩ := gap_two hx black e f
  exact ⟨(full_rigidity hx hp lt h.1 h.2 black).1,
    genesis hx ⟨⟨a,T,black⟩,c,u+1,p,hp,lt,h⟩⟩

/-- It suffices to see the eastern neighbour at white ticks of the western one. -/
theorem masked_short (hx : Full x) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true)
    (hp : 0 < p) (lt : p < 36) (e : ∀ t, S ≤ t → x (t+p) c = x t c)
    (f : ∀ t, S ≤ t → x t c = false → x (t+p) (c+1) = x t (c+1)) :
    (p=14 ∨ p=28) ∧ ∃ z, Copies x z := by
  have g : Pair x c S p := by
    refine ⟨e,?_⟩
    intro t ht
    have h := e (t+1) (by omega)
    rw [show t+1+p=t+p+1 by omega,hx,hx,e _ ht,rule,rule] at h
    have m : (x t c || x (t+p) (c+1)) = (x t c || x t (c+1)) := by
      cases j : x t c
      · rw [f _ ht j]
      · rfl
    rw [m] at h
    exact (show ∀ u v w : Bool, xor u w = xor v w → u = v by decide) _ _ _ h
  exact ⟨(full_rigidity hx hp lt g.1 g.2 black).1,
    genesis hx ⟨⟨a,T,black⟩,c,S,p,hp,lt,g⟩⟩

end Ruliology.CellularAutomata.Rule30ShortPair
