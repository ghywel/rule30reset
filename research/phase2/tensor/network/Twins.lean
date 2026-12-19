module
public import Pivotal

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
open Rule30Jen Rule30Realization

/-- The two nonzero eastern starts have black sites of residue 1 or 2. -/
def twin (r : Nat) : East := fun i => decide ((i+1)%3=r)

theorem atOne {r : Nat} (lo : 1 ≤ r) (hi : r ≤ 2) (j : Int) :
    evol (launch (twin r)) 1 j = decide (j = -1 ∨ j = 0 ∨ 2 ≤ j) := by
  have pos (k : Int) (h : 0 < k) :
      launch (twin r) k = decide (k.toNat%3=r) := by
    simp [launch,h,twin,show k.toNat-1+1=k.toNat by omega]
  by_cases east : 2 ≤ j
  · rw [evol,evol,evol,evol,pos _ (by omega),pos _ (by omega),pos _ (by omega)]
    have a : ∀ i l m : Bool, (i = true ↔ (l = false ∧ m = false)) →
        rule i l m = true := by decide
    rw [decide_eq_true (by omega : j = -1 ∨ j = 0 ∨ 2 ≤ j)]
    apply a
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have rk : r=1 ∨ r=2 := by omega
  by_cases far : j < -1
  · simp [evol,launch,cell,show ¬1<j by omega,show ¬0<j+1 by omega,show ¬0<j by omega,
       show j-1≠0 by omega,show j+1≠0 by omega,show j≠0 by omega,show j≠-1 by omega,east,rule]
  have edges : j= -1 ∨ j=0 ∨ j=1 := by omega
  rcases edges with rfl|rfl|rfl <;> rcases rk with rfl|rfl <;> decide

private theorem atTwo {r : Nat} (lo : 1 ≤ r) (hi : r ≤ 2) (j : Int) :
    evol (launch (twin r)) 2 j = cell 2 j := by
  change rule (evol (launch (twin r)) 1 (j-1)) (evol (launch (twin r)) 1 j)
    (evol (launch (twin r)) 1 (j+1)) = cell 2 j
  rw [atOne lo hi,atOne lo hi,atOne lo hi]
  by_cases e : -2 ≤ j ∧ j ≤ 2
  · have c : j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl <;> decide
  have z (k : Int) (h : k < -1 ∨ 1 < k) : cell 1 k = false := by
    simp [cell,rule,show k-1≠0 by omega,show k≠0 by omega,show k+1≠0 by omega]
  rw [cell,z (j-1) (by omega),z j (by omega),z (j+1) (by omega)]
  by_cases ll : j < -2
  · rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_true (by omega)]
    rfl

theorem coalesce {r : Nat} (lo : 1 ≤ r) (hi : r ≤ 2) (t : Nat) (j : Int) :
    evol (launch (twin r)) (t+2) j = cell (t+2) j := by
  induction t generalizing j with
  | zero => exact atTwo lo hi j
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega,evol,cell,ih,ih,ih]

theorem twin_companion {r : Nat} (lo : 1 ≤ r) (hi : r ≤ 2) : Companion (twin r) := by
  intro t
  match t with
  | 0 => rfl
  | 1 => rw [atOne lo hi]; decide
  | t+2 => exact coalesce lo hi t 0

theorem hit_two (x : East) : Hit x 2 ↔ x 0 = true ∧ (x 1 = true ∨ x 2 = true) := by
  have ok : ∀ t ≤ 2, evol (launch x) t 0 = cell t 0 := by
    intro t l
    have c : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases c with rfl|rfl|rfl <;> simp [evol, launch, rule, cell]
  rw [Hit,and_iff_right ok]
  simp [evol, launch, rule, cell]
  cases a : x 0 <;> cases b : x 1 <;> cases c : x 2 <;> decide

theorem strictly_more :
    Hit (flip (twin 1) 1) 2 ∧ Hit (flip (twin 2) 0) 2 ∧
    ∀ j, ¬Hit (flip (fun _ => false) j) 2 := by
  simp only [hit_two]
  refine ⟨by decide,by decide,?_⟩
  intro j
  simp [flip]
  omega

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
