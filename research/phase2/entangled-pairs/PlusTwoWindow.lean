import Ruliology.CellularAutomata.Rule30Realization

/-! Recover the hidden cell +1 in a fixed three-update window. The physical
recurrence one site beyond the +2 observer supplies the extra constraint. -/
namespace PlusTwoWindow

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)

private theorem local_step (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t+1) p = rule (evol x t (p-1)) (evol x t p) (evol x t (p+1)) :=
  rfl

/-- Two successive white outputs at +2, from a white +2 start and black centre.
The first forces the old +3 to match +1. At the second, +3 cannot have fallen
through a white +2, while +1 has toggled through the black centre. -/
private theorem white_gate : ∀ e g h : Bool,
    rule e false g = false →
    rule (rule true e false) false (rule false g h) = false →
    e = false := by decide

private theorem masked_prefix : ∀ c₀ c₁ c₂ f₀ f₁ f₂ a b : Bool,
    (f₀=false → f₁=false → f₂=false → a=b) →
    rule c₂ (rule c₁ (rule c₀ a f₀) f₁) f₂ =
      rule c₂ (rule c₁ (rule c₀ b f₀) f₁) f₂ := by decide

def initial (west centre nextCentre : Bool) : Bool :=
  if centre then false else xor west nextCentre

/-- The predictor of +1 at age s+3 uses −1 at s, 0 at s,s+1,s+2,
and +2 at s,s+1,s+2. -/
def eastFrom (west : Bool) (C F : Nat → Bool) (s : Nat) : Bool :=
  let e := initial west (C s) (C (s+1))
  rule (C (s+2)) (rule (C (s+1)) (rule (C s) e (F s)) (F (s+1))) (F (s+2))

theorem east_exact (x : Int → Bool) (s : Nat) :
    eastFrom (evol x s (-1)) (fun t => evol x t 0) (fun t => evol x t 2) s =
      evol x (s+3) 1 := by
  have e0 := local_step x s 1
  have e1 := local_step x (s+1) 1
  have e2 := local_step x (s+2) 1
  change evol x (s+2) 1 = rule (evol x (s+1) 0) (evol x (s+1) 1) (evol x (s+1) 2) at e1
  change evol x (s+3) 1 = rule (evol x (s+2) 0) (evol x (s+2) 1) (evol x (s+2) 2) at e2
  rw [e2,e1,e0]
  unfold eastFrom
  apply masked_prefix
  intro f0 f1 f2
  change evol x s 2 = false at f0
  change evol x (s+1) 2 = false at f1
  change evol x (s+2) 2 = false at f2
  cases c : evol x s 0
  · have h := local_step x s 0
    simp only [show (0:Int)-1 = -1 by decide, Int.zero_add] at h
    rw [c] at h
    unfold initial
    simp only [c, Bool.false_eq_true, ↓reduceIte]
    simp only [rule, Bool.false_or] at h
    rw [h]
    cases evol x s (-1) <;> cases evol x s 1 <;> rfl
  · have g := local_step x s 3
    have ff0 := local_step x s 2
    have ff1 := local_step x (s+1) 2
    change evol x (s+2) 2 =
      rule (evol x (s+1) 1) (evol x (s+1) 2) (evol x (s+1) 3) at ff1
    change evol x (s+1) 3 = rule (evol x s 2) (evol x s 3) (evol x s 4) at g
    change evol x (s+1) 2 = rule (evol x s 1) (evol x s 2) (evol x s 3) at ff0
    change evol x (s+1) 1 = rule (evol x s 0) (evol x s 1) (evol x s 2) at e0
    rw [c,f0] at e0
    rw [f0] at g
    rw [f1,f0] at ff0
    rw [f2,e0,g,f1] at ff1
    have eq := white_gate _ _ _ ff0.symm ff1.symm
    simp [initial,c,eq]

/-- Forecast the centre at s+4, before that reading. The recovered west
is only read at s and s+3. -/
def centreFrom (W C F : Nat → Bool) (s : Nat) : Bool :=
  rule (W (s+3)) (C (s+3)) (eastFrom (W s) C F s)

theorem centre_exact (x : Int → Bool) (s : Nat) :
    centreFrom (fun t => evol x t (-1)) (fun t => evol x t 0) (fun t => evol x t 2) s =
      evol x (s+4) 0 := by
  unfold centreFrom
  rw [east_exact]
  rfl

private def singleton (i : Int) : Bool := decide (i = 0)
private def altered (i : Int) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 3)

private theorem shared_west_at_zero (i : Int) (hi : i ≤ 0) : evol singleton 0 i = evol altered 0 i := by
  simp only [evol, singleton, altered]
  have h₁ : i ≠ 1 := by omega
  have h₃ : i ≠ 3 := by omega
  simp [h₁,h₃]

private theorem carry_west {t : Nat} (black : evol singleton t 0 = true)
    (west : ∀ i ≤ 0, evol singleton t i = evol altered t i) :
    ∀ i ≤ 0, evol singleton (t+1) i = evol altered (t+1) i := by
  intro i hi
  rw [local_step,local_step,west _ (by omega),west _ hi]
  by_cases edge : i = 0
  · subst i
    rw [←west 0 (by omega), black]
    simp [rule]
  · rw [west _ (by omega)]

/-- Even the whole closed western half and +2 through age two do not give
a universal forecast. The finite witness uses the singleton itself and a
second initial row, black exactly at {0,1,3}. -/
theorem two_updates_insufficient :
    (∀ t ≤ 2, (∀ i ≤ 0, evol singleton t i = evol altered t i) ∧
      evol singleton t 2 = evol altered t 2) ∧
    evol singleton 3 0 = true ∧ evol altered 3 0 = false := by
  have h0 := shared_west_at_zero
  have h1 := carry_west (t := 0) (by decide) h0
  have h2 := carry_west (t := 1) (by decide) h1
  refine ⟨?_, by decide, by decide⟩
  intro t ht
  have casesT : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases casesT with rfl | rfl | rfl
  · exact ⟨h0,by decide⟩
  · exact ⟨h1,by decide⟩
  · exact ⟨h2,by decide⟩

end PlusTwoWindow
