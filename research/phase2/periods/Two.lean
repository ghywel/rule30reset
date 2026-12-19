module
public import Packing
public import Ruliology.CellularAutomata.Rule30PeriodTwo

/-!
# Depth six for an alternating centre

Start on black. Over five ticks the three black centre positions force
the western bits. The two remaining positions cannot both be white by
the kit's golden constraint. Hence K = 3 suffices. Any three distinct
cycle offsets contain a difference giving depth six arbitrarily late.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SmallReversals
open Rule30Jen Rule30PeriodTwo Rule30ReversalPacking

private theorem duplicate : ∀ a b c d : Bool × Bool,
    a ≠ (false,false) → b ≠ (false,false) → c ≠ (false,false) → d ≠ (false,false) →
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by
  intro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ ⟨g,h⟩
  revert a b c d e f g h
  decide

variable {T : Nat} (h : ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false)
include h

/-- Five-tick western histories on the black phase have at most three values. -/
theorem goldenCap : Cap T 2 5 3 2 := by
  intro S hs mul a
  obtain ⟨k,hk⟩ := mul
  let u (i : Nat) := S+a i*2
  let f (i : Nat) := (cell (u i+1) (-1), cell (u i+3) (-1))
  have nz (i : Nat) : f i ≠ (false,false) := by
    intro no
    have e := congrArg Prod.fst no
    have g := congrArg Prod.snd no
    change cell (u i+1) (-1) = false at e
    change cell (u i+3) (-1) = false at g
    rw [show u i=T+2*(k+a i) by unfold u; omega] at e g
    exact Bool.noConfusion (g.symm.trans (golden h _ e))
  have dup : ∃ i j, i<j ∧ j≤3 ∧ f i=f j := by
    rcases duplicate (f 0) (f 1) (f 2) (f 3) (nz 0) (nz 1) (nz 2) (nz 3)
      with e|e|e|e|e|e
    · exact ⟨0,1,by decide,by decide,e⟩
    · exact ⟨0,2,by decide,by decide,e⟩
    · exact ⟨0,3,by decide,by decide,e⟩
    · exact ⟨1,2,by decide,by decide,e⟩
    · exact ⟨1,3,by decide,by decide,e⟩
    · exact ⟨2,3,by decide,by decide,e⟩
  obtain ⟨i,j,lt,le,e⟩ := dup
  have same (n : Nat) : cell (u i+2*n) (-1) = cell (u j+2*n) (-1) := by
    rw [show u i+2*n=T+2*(k+a i+n) by unfold u; omega,
        show u j+2*n=T+2*(k+a j+n) by unfold u; omega,m1_even h,m1_even h]
  refine ⟨i,j,lt,le,fun v hv => ?_⟩
  rcases (show v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact same 0
  · exact congrArg Prod.fst e
  · exact same 1
  · exact congrArg Prod.snd e
  · exact same 2

/-- Choose a in advance. At least one fixed lag of 2a and 4a works
arbitrarily late. The choice need not be the same for different a. -/
theorem deepTwo (a : Nat) (ha : 0 < a) : Good 6 (2*a) ∨ Good 6 (4*a) := by
  have per : ∀ t ≥ T, cell (t+2) 0 = cell t 0 := by
    intro t ht
    let k := (t-T)/2
    rcases (show t=T+2*k ∨ t=T+2*k+1 by unfold k; omega) with e|e
    · rw [show t+2=T+2*(k+1) by omega,e,(h k).1,(h (k+1)).1]
    · rw [show t+2=T+2*(k+1)+1 by omega,e,(h k).2,(h (k+1)).2]
  obtain ⟨i,j,lt,le,g⟩ := everyDifferenceSet (by decide) per (by decide) (by decide) (by decide)
    (goldenCap h) (fun i => i*a) (fun _ _ lt _ => Nat.mul_lt_mul_of_pos_right lt ha)
  change Good 6 ((j*a-i*a)*2) at g
  rw [← Nat.sub_mul] at g
  rcases (show j-i=1 ∨ j-i=2 by omega) with e|e
  · exact Or.inl (by rwa [show (j-i)*a*2=2*a by rw [e]; omega] at g)
  · exact Or.inr (by rwa [show (j-i)*a*2=4*a by rw [e]; omega] at g)

end Ruliology.CellularAutomata.Rule30SmallReversals
