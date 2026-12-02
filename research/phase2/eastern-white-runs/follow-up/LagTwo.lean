import PhaseCover

/-! Two neighbouring two-tick agreements force a one-tick agreement just
west of them. Both eastern observations are necessary, for either colour of flip.
The two-tick windows below refer to the same unshifted physical coordinates. -/
namespace LagTwo
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private def twice (a b c d e : Bool) := rule (rule a b c) (rule b c d) (rule c d e)

private theorem local_rule : ∀ b c d e f g : Bool,
    twice b c d e f = d → twice c d e f g = e →
    rule b c d = c := by decide

private theorem two_steps (x : Int → Bool) (t : Nat) (i : Int) :
    evol x (t+2) i =
      twice (evol x t (i-2)) (evol x t (i-1)) (evol x t i)
        (evol x t (i+1)) (evol x t (i+2)) := by
  simp only [evol,twice,show i-1-1=i-2 by omega,show i-1+1=i by omega,
    show i+1-1=i by omega,show i+1+1=i+2 by omega]

/-- A lag-two recurrence on an eastern pair determines that its immediate
western neighbour kept its colour at the first step; its second step is free. -/
theorem eastern_pair_agreement (x : Int → Bool) (t : Nat) (i : Int)
    (h1 : evol x (t+2) (i+1)=evol x t (i+1))
    (h2 : evol x (t+2) (i+2)=evol x t (i+2)) :
    evol x (t+1) i=evol x t i := by
  rw [two_steps] at h1 h2
  simp only [show i+1-2=i-1 by omega,show i+1-1=i by omega,show i+1+1=i+2 by omega,
    show i+1+2=i+3 by omega] at h1
  simp only [show i+2-2=i by omega,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega,
    show i+2+2=i+4 by omega] at h2
  exact local_rule _ _ _ _ _ _ h1 h2

/-- Two agreements alone allow either colour to flip. The local tuple runs
from i-2 to i+3, and can be extended arbitrarily to a whole configuration. -/
theorem first_east_alone_fails (v : Bool) :
    ∃ a b c d e f : Bool, c=v ∧ twice a b c d e=c ∧ twice b c d e f=d ∧ rule b c d ≠ c := by
  cases v with
  | false => exact ⟨false,true,false,false,false,true,rfl,rfl,rfl,by decide⟩
  | true => exact ⟨false,true,true,true,false,false,rfl,rfl,rfl,by decide⟩

/-- Dropping the nearer observation also allows either colour to flip. -/
theorem second_east_alone_fails (v : Bool) :
    ∃ b c d e f g : Bool, c=v ∧ twice c d e f g=e ∧ rule b c d ≠ c := by
  cases v with
  | false => exact ⟨false,false,true,false,true,false,rfl,rfl,by decide⟩
  | true => exact ⟨true,true,false,true,false,true,rfl,rfl,by decide⟩

/-- A genuine temporal two-cycle of whole configurations is impossible. -/
theorem fixed_two_iff_one (x : Int → Bool) : evol x 2=x ↔ evol x 1=x := by
  constructor
  · intro p
    funext i
    exact eastern_pair_agreement x 0 i (congrFun p (i+1)) (congrFun p (i+2))
  · intro p
    funext i
    change rule (evol x 1 (i-1)) (evol x 1 i) (evol x 1 (i+1)) = x i
    rw [p]
    exact congrFun p i

def TwoWindow (x : Int → Bool) (a r : Nat) : Prop :=
  ∀ i : Int, -(r:Int) ≤ i → i ≤ (r:Int) → evol x (a+2) i = evol x a i

theorem eastern_iff_two_window (x : Int → Bool) :
    EasternRuns.Eastern x ↔ ∀ T r, ∃ a, T≤a ∧ TwoWindow x a r := by
  rw [EasternRuns.eastern_iff_still]
  constructor
  · intro h T r
    obtain ⟨a,late,st⟩ := h T (r+1)
    refine ⟨a,late,fun i lo hi => ?_⟩
    change rule (evol x (a+1) (i-1)) (evol x (a+1) i) (evol x (a+1) (i+1)) = _
    rw [←st (i-1) (by omega) (by omega),←st i (by omega) (by omega),
      ←st (i+1) (by omega) (by omega)]
    exact (st i (by omega) (by omega)).symm
  · intro h T r
    obtain ⟨a,late,w⟩ := h T (r+2)
    refine ⟨a,late,fun i lo hi => ?_⟩
    exact (eastern_pair_agreement x a i (w (i+1) (by omega) (by omega))
      (w (i+2) (by omega) (by omega))).symm

/-- Two neighbouring eastern bits alone witness failure of eventual period
two at a prescribed singleton site, if they return together cofinally. -/
theorem no_seed_period_two_of_pair_returns (i : Int)
    (returns : ∀ T : Nat, ∃ a, T≤a ∧ cell (a+2) (i+1)=cell a (i+1) ∧
      cell (a+2) (i+2)=cell a (i+2)) :
    ¬ ∃ T : Nat, ∀ t, T≤t → cell (t+2) i=cell t i := by
  rintro ⟨T,p⟩
  obtain ⟨a,late,h1,h2⟩ := returns T
  have localHit := eastern_pair_agreement seed a i
    (by simpa only [evol_seed] using h1) (by simpa only [evol_seed] using h2)
  simp only [evol_seed] at localHit
  have stays (k : Nat) : cell (a+k) i=cell a i ∧ cell (a+k+1) i=cell a i := by
    induction k with
    | zero => exact ⟨rfl,localHit⟩
    | succ k ih =>
      exact ⟨ih.2, (p (a+k) (by omega)).trans ih.1⟩
  apply Rule30Prize.no_column_eventually_constant i
  refine ⟨a,cell a i,fun t ht => ?_⟩
  simpa only [show a+(t-a)=t by omega] using (stays (t-a)).1

/-- One phase of each candidate may be omitted. Every other phase carries
one equal edge, and together these edges connect the entire cyclic word. -/
theorem problem1_of_pair_phases (hits : ∀ T p : Nat, 0<p → ∃ r, r<p ∧
    ∀ q, q<p → q≠r → ∃ t, T≤t ∧ t%p=q ∧
      cell (t+2) 1=cell t 1 ∧ cell (t+2) 2=cell t 2) : Rule30Prize.Problem1 := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨r,hr,all⟩ := hits T p hp
  apply EasternPhaseCover.excludes_candidate_of_equalities (i:=0) (T:=T) hr _ per
  intro q hq ne
  obtain ⟨t,late,phase,y,z⟩ := all q hq ne
  have eq := eastern_pair_agreement seed t 0 (by simpa only [evol_seed,Int.zero_add] using y)
    (by simpa only [evol_seed,Int.zero_add] using z)
  exact ⟨t,late,phase,by simpa only [evol_seed] using eq.symm⟩

end LagTwo
