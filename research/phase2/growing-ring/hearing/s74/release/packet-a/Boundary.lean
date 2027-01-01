import Ruliology.CellularAutomata.Rule30BlackDiagonal

/- R551, separate from S74. Encode any bit stream at the wall and read it one
tick later in column 1, without changing a single cell of columns 2 onward. -/
namespace ReviewBoundary
open Ruliology.CellularAutomata.Rule30BlackDiagonal

def row (b : Nat → Bool) (t j : Nat) : Bool :=
  xor (Q (j + 6*(t:Int))) (decide (j < 2 ∧ t%14 = j) && b (t/14))

theorem interior (b : Nat → Bool) (t j : Nat) (h : 2 ≤ j) :
    row b t j = Q (j + 6*(t:Int)) := by simp [row, Nat.not_lt.mpr h]

theorem valid (b : Nat → Bool) : West (row b) := by
  intro t j
  by_cases hj : j < 2
  · have tab : ∀ r : Nat, r < 14 → ∀ i : Nat, i < 2 → ∀ v w : Bool,
        (r ≠ 13 → v = w) →
        row (fun _ => w) (r+1) (i+1) = xor (row (fun _ => v) r (i+2))
          (row (fun _ => v) r (i+1) || row (fun _ => v) r i) := by decide +kernel
    have h := tab (t%14) (by omega) j hj (b (t/14)) (b ((t+1)/14))
      (fun ne => congrArg b (by omega))
    have rep (u v i : Nat) (e : u%14 = v%14) :
        row b u i = row (fun _ => b (u/14)) v i := by
      unfold row
      rw [e,Q_congr (i := i+6*(u:Int)) (j := i+6*(v:Int)) (by omega)]
    rw [rep (t+1) (t%14+1) _ (by omega),rep t (t%14) (j+2) (by omega),
        rep t (t%14) (j+1) (by omega),rep t (t%14) j (by omega)]
    exact h
  · rw [interior _ _ _ (by omega),interior _ _ _ (by omega),
        interior _ _ _ (by omega),interior _ _ _ (by omega)]
    rw [Q_congr (j := j+6*(t:Int)+7) (by omega), Q_rule,
        Q_congr (i := ((j+2:Nat):Int)+6*(t:Int)) (j := j+6*(t:Int)+2) (by omega),
        Q_congr (i := ((j+1:Nat):Int)+6*(t:Int)) (j := j+6*(t:Int)+1) (by omega)]

theorem diagonal (b : Nat → Bool) (t : Nat) : row b t (7+t) = true := by
  rw [interior _ _ _ (by omega), Q_congr (j := 7*((t+1)%4:Nat)) (by omega)]
  exact (by decide +kernel : ∀ i : Nat, i < 4 → Q (7*(i:Int)) = true) _ (by omega)

theorem read (b : Nat → Bool) (n : Nat) :
    row b (14*n) 0 = !b n ∧ row b (14*n+1) 1 = !b n := by
  unfold row
  rw [Q_congr (j := 0) (by omega), Q_congr (i := ((1:Nat):Int)+6*((14*n+1:Nat):Int)) (j := 7) (by omega)]
  rw [show 14*n%14 = 0 by omega,show (14*n+1)%14 = 1 by omega,
      show 14*n/14 = n by omega,show (14*n+1)/14 = n by omega]
  cases b n <;> decide

theorem fourteen (b : Nat → Bool) (j S : Nat) (h : 2 ≤ j) : Pair (row b) j S 14 := by
  intro t _
  rw [interior _ _ _ h, interior _ _ _ h, interior _ _ _ (by omega), interior _ _ _ (by omega)]
  exact ⟨Q_congr (by omega), Q_congr (by omega)⟩

/-- Even the pair at 1,2 can repeat from tick zero with no tile phase at 1. -/
theorem exception :
    ∃ s, West s ∧ (∀ t, s t (7+t) = true) ∧ Pair s 1 0 14 ∧
      ¬ ∃ z : Int, ∀ t : Nat, s t 1 = Q (z+1+6*t) := by
  refine ⟨row (fun _ => true), valid _, diagonal _, ?_, ?_⟩
  · intro t _
    refine ⟨?_, (fourteen (fun _ => true) 2 0 (by decide) t (by omega)).1⟩
    unfold row
    rw [Q_congr (j := ((1:Nat):Int)+6*(t:Int)) (by omega),show (t+14)%14 = t%14 by omega]
  · have tab : ∀ i : Nat, i < 28 → ∃ r : Fin 14,
        row (fun _ => true) r.val 1 ≠ Q ((i:Int)+1+6*r.val) := by decide +kernel
    rintro ⟨z,h⟩
    obtain ⟨r,ne⟩ := tab (z%28).toNat (by omega)
    exact ne ((h r.val).trans (Q_congr (by omega)))

#print axioms fourteen
#print axioms exception
#print axioms valid
#print axioms diagonal
#print axioms read
end ReviewBoundary
