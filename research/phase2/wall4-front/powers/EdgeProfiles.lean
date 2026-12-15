import Ruliology.CellularAutomata.Rule30Diagonals
import Ruliology.CellularAutomata.Rule30Realization

/-! Prefix recurrence and separation of the actual eastern column traces
    after dropping the leading whites. -/
namespace PhaseTwo.EdgeProfiles
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30Realization

def profile (j u : Nat) := cell (j+u) j

theorem first (j : Nat) : profile j 0 = true := by
  simpa [profile, R] using R_zero j

theorem return_prefix (j N q u : Nat) (hu : u ≤ N) :
    profile (j+q*2^N) u = profile j u := by
  have p (s : Nat) : profile (s+2^u) u = profile s u := by
    have h := R_periodic u (s+u)
    unfold R at h
    rw [show ((s+u+2^u : Nat):Int)-u = ((s+2^u:Nat):Int) by omega,
      show ((s+u:Nat):Int)-u = (s:Int) by omega, Nat.add_right_comm] at h
    exact h
  suffices h : ∀ k, profile (j+k*2^u) u = profile j u by
    rw [show N=N-u+u by omega,Nat.pow_add,← Nat.mul_assoc]
    exact h _
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,p,ih]

def start (j : Nat) (p : Int) := cell j ((j:Int)+p)

private theorem shift (j t : Nat) (p : Int) :
    evol (start j) t p = cell (j+t) ((j:Int)+p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [evol,← Nat.add_assoc,cell,ih,ih,ih,
      show (j:Int)+(p-1) = j+p-1 by omega,show (j:Int)+(p+1) = j+p+1 by omega]

/-- A whole profile cannot repeat, even on a subsequence. -/
theorem separate {j k : Nat} (lt : j < k) :
    ∃ u, profile j u ≠ profile k u := by
  apply Classical.byContradiction
  intro h
  have eq : start j = start k := by
    apply Rule30Realization.unique
    · intro p hp
      unfold start
      rw [cell_eq_false_of_gt _ _ (by omega),cell_eq_false_of_gt _ _ (by omega)]
    · intro t
      rw [shift,shift,Int.add_zero,Int.add_zero]
      exact Classical.byContradiction (fun ne => h ⟨t,ne⟩)
  have edge := congrFun eq (-2*(k:Int))
  change start j _ = start k _ at edge
  unfold start at edge
  rw [cell_eq_false_of_lt _ _ (by omega),show (k:Int)+ -2*k = -k by omega,cell_left_edge] at edge
  contradiction

end PhaseTwo.EdgeProfiles
