import WhiteRepeats

/-! The period-five window forced by avoiding consecutive whites collides with
the moving left edge by an explicit age. -/

namespace PhaseTwo.WhiteRepeats

open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

/-- From age T a repeat of white begins at one of i, i+1, i+2 by this
deadline. The choice of site may depend on T. -/
theorem white_pair_deadline (i : Int) (T : Nat) :
    ∃ (t : Nat) (j : Fin 3), T≤t ∧ t≤T+7+(i+T+6).toNat ∧
      cell t (i+j.val)=false ∧ cell (t+1) (i+j.val)=false := by
  let m := (i+T+6).toNat
  by_cases nonneg : 0 ≤ i+T+6
  · have leftEdge : i-(m:Int) = -((T+6:Nat):Int) := by dsimp [m]; omega
    apply Classical.byContradiction
    intro miss
    have agree (s : Nat) (hs : s≤m) (j : Fin 3) :
        cell (T+6+s) (i+j.val) = cell (T+1+s) (i+j.val) := by
      have noWW (n : Nat) (hn : n<8) (k : Fin 3) :
          (cell (T+s+n) (i+k.val) || cell (T+s+n+1) (i+k.val))=true := by
        cases h : cell (T+s+n) (i+k.val) <;> cases h' : cell (T+s+n+1) (i+k.val) <;> try rfl
        exact (miss ⟨T+s+n,k,by omega,by change _≤T+7+m; omega,h,h'⟩).elim
      simpa only [show T+s+6=T+6+s by omega,show T+s+1=T+1+s by omega] using
        eight_steps (T+s) i noWW j
    have atWest (s : Nat) (hs : s≤m) : cell (T+1+s) i = cell (T+6+s) i := by
      simpa using (agree s hs 0).symm
    apply window_jen_col (t₁:=T+1) (t₂:=T+6) m (by omega) leftEdge atWest
    intro s hs
    have atEast : cell (T+1+s) (i+1) = cell (T+6+s) (i+1) := by
      simpa using (agree s (by omega) 1).symm
    simp only [orCol,atWest s (by omega),atEast]
  · refine ⟨T,0,by omega,by omega,?_,?_⟩
    · simpa using cell_eq_false_of_lt T i (by omega)
    · simpa using cell_eq_false_of_lt (T+1) i (by omega)

/-- At the prize column and its two eastern neighbours the deadline is 2T+13. -/
theorem centre_white_pair_deadline (T : Nat) :
    ∃ (t : Nat) (j : Fin 3), T≤t ∧ t≤2*T+13 ∧
      cell t j.val=false ∧ cell (t+1) j.val=false := by
  obtain ⟨t,j,lo,hi,first,second⟩ := white_pair_deadline 0 T
  exact ⟨t,j,lo,by omega,by simpa using first,by simpa using second⟩

end PhaseTwo.WhiteRepeats
