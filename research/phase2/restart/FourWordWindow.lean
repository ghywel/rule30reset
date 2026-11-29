import Ruliology.CellularAutomata.Rule30CenterRuns

/-! Put a white reading on each side of a black pair to locate both changes
of colour within the same finite observation window. -/
namespace PhaseTwo.FourWordWindow

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

def whiteEnd (i : Int) (T : Nat) := 2 * max (max T 1) (1-i).toNat + (i+5).toNat

private theorem white_by {x : Int → Bool} {lo : Int}
    (edge : x lo=true) (white : ∀ p : Int, p<lo → x p=false)
    (i : Int) (j : Fin 6) (T : Nat) :
    ∃ t, T≤t ∧ t≤whiteEnd (i-lo) T ∧ evol x t (i+j.val)=false := by
  let a := max (max T 1) (1-(i-lo)).toNat
  let L := a+(i-lo+5).toNat+1
  have hj := j.isLt
  apply Classical.byContradiction
  intro no
  have run (k : Nat) (hk : k<L) : evol x (a+k) (i+j.val)=true := by
    cases h : evol x (a+k) (i+j.val)
    · exact (no ⟨a+k,by dsimp [a]; omega,by dsimp [a,L,whiteEnd] at *; omega,h⟩).elim
    · rfl
  have bound := Rule30CenterRuns.black_run_le_evol edge white (i+j.val) a L (by dsimp [a]; omega)
    (by dsimp [a]; omega) run
  dsimp [L] at bound
  omega

private theorem switch_inside {g : Nat → Bool} {s u : Nat} {b : Bool}
    (order : s≤u) (first : g s=b) (last : g u=(!b)) :
    ∃ t, s≤t ∧ t<u ∧ g t=b ∧ g (t+1)=(!b) := by
  apply Classical.byContradiction
  intro none
  have stays (n : Nat) (len : s+n≤u) : g (s+n)=b := by
    induction n with
    | zero => exact first
    | succ k ih =>
      have now := ih (by omega)
      by_cases h : g (s+k+1)=b
      · exact h
      · have opp : ∀ a b : Bool, a≠b → a=(!b) := by decide
        exact (none ⟨s+k,by omega,by omega,now,opp _ _ h⟩).elim
  have eq := stays (u-s) (by omega)
  rw [Nat.add_sub_of_le order,last] at eq
  cases b <;> contradiction

/-- If both double colours return somewhere among six sites by `stop`, the
same site sees all four temporal words in a window bounded in terms of it. -/
theorem bracket_left_edge {x : Int → Bool} {lo : Int} {w : Nat} (fits : w≤6)
    (edge : x lo=true) (white : ∀ p : Int, p<lo → x p=false)
    (i : Int) (T stop : Nat) (hit : ∃ j : Fin w, ∀ b : Bool, ∃ t,
      whiteEnd (i-lo) T≤t ∧ t<stop ∧ evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b) :
    ∃ j : Fin w, ∀ a b : Bool, ∃ t, T≤t ∧ t<whiteEnd (i-lo) stop ∧
      evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b := by
  obtain ⟨j, both⟩ := hit
  let k : Fin 6 := ⟨j.val,Nat.lt_of_lt_of_le j.isLt fits⟩
  obtain ⟨s,hs,small,initial⟩ := white_by edge white i k T
  obtain ⟨u,hu,large,final⟩ := white_by edge white i k stop
  obtain ⟨m,hm,hm',black,_⟩ := both true
  have up := switch_inside (g:=fun t => evol x t (i+j.val)) (by omega : s≤m) initial black
  have down := switch_inside (g:=fun t => evol x t (i+j.val)) (by omega : m≤u) black final
  refine ⟨j,fun a b => ?_⟩
  by_cases e : a=b
  · subst b
    obtain ⟨t,lower,upper,first,second⟩ := both a
    exact ⟨t,by omega,by omega,first,second⟩
  · cases a <;> cases b <;> try contradiction
    · obtain ⟨t,h,h',first,second⟩ := up
      exact ⟨t,by omega,by omega,first,second⟩
    · obtain ⟨t,h,h',first,second⟩ := down
      exact ⟨t,by omega,by omega,first,second⟩

theorem bracket_six_left_edge {x : Int → Bool} {lo : Int}
    (edge : x lo=true) (white : ∀ p : Int, p<lo → x p=false)
    (i : Int) (T stop : Nat) (hit : ∃ j : Fin 6, ∀ b : Bool, ∃ t,
      whiteEnd (i-lo) T≤t ∧ t<stop ∧ evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b) :
    ∃ j : Fin 6, ∀ a b : Bool, ∃ t, T≤t ∧ t<whiteEnd (i-lo) stop ∧
      evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b :=
  bracket_left_edge (Nat.le_refl _) edge white i T stop hit

/-- Singleton specialization, with the leftmost black cell initially at zero. -/
theorem bracket_six (i : Int) (T stop : Nat) (hit : ∃ j : Fin 6, ∀ b : Bool, ∃ t,
      whiteEnd i T≤t ∧ t<stop ∧ cell t (i+j.val)=b ∧ cell (t+1) (i+j.val)=b) :
    ∃ j : Fin 6, ∀ a b : Bool, ∃ t, T≤t ∧ t<whiteEnd i stop ∧
      cell t (i+j.val)=a ∧ cell (t+1) (i+j.val)=b := by
  simpa only [Int.sub_zero,evol_seed] using bracket_six_left_edge (x:=seed) (lo:=0)
    rfl (fun p hp => by simp [seed]; omega) i T stop (by simpa only [Int.sub_zero,evol_seed] using hit)

end PhaseTwo.FourWordWindow
