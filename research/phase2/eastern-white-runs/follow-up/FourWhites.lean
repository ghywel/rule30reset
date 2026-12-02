import PhaseCover
import Ruliology.CellularAutomata.Rule30PeriodTwo

/-! What a short alternating centre interval already supplies on its eastern side. -/
namespace FourWhites
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30PeriodTwo Rule30Realization

/-- Two ticks after a white-to-black rise, the +1 bit detects three initial
eastern whites. No restriction is imposed on the more distant right half. -/
theorem four_white_readout (a : Nat) (white : cell a 0=false) (black : cell (a+1) 0=true) :
    cell (a+2) 1=true ↔ cell a 1=false ∧ cell a 2=false ∧ cell a 3=false := by
  change rule (cell (a+1) 0) (rule (cell a 0) (cell a 1) (cell a 2))
    (rule (cell a 1) (cell a 2) (cell a 3))=true ↔ _
  rw [white,black]
  cases cell a 1 <;> cases cell a 2 <;> cases cell a 3 <;> decide

private def Alt (a n : Nat) := ∀ u, u<n → center (a+u)=(u%2==1)

private theorem shifted {a n : Nat} (h : Alt a n) (k m : Nat) (fits : 2*k+m≤n) :
    Alt (a+2*k) m := by
  intro u hu
  rw [Nat.add_assoc,h _ (by omega),show (2*k+u)%2=u%2 by omega]

/-- The old forbidden +1 words AA, BB and ABAB force a black reading
on at least one of five successive white phases. -/
private theorem on_white_phase {a : Nat} (h : Alt a 10) :
    ∃ k, k<5 ∧ cell (a+2*k) 1=true := by
  apply Classical.byContradiction
  intro no
  have off (k : Nat) (hk : k<5) : cell (a+2*k) 1=false :=
    Bool.eq_false_iff.mpr (fun on => no ⟨k,hk,on⟩)
  let b := fun k => cell (a+2*k+1) 1
  have flip (k : Nat) (hk : k<4) : b k ≠ b (k+1) := by
    have A := no_AA (a+2*k) (shifted h k 4 (by omega))
    have B := no_BB (a+2*k) (shifted h k 4 (by omega))
    rw [show a+2*k+2=a+2*(k+1) by omega,show a+2*k+3=a+2*(k+1)+1 by omega] at A B
    change ¬ (_ ∧ b k=false ∧ _ ∧ b (k+1)=false) at A
    change ¬ (_ ∧ b k=true ∧ _ ∧ b (k+1)=true) at B
    cases hb : b k
    · intro same
      exact A ⟨off _ (by omega),hb,off _ (by omega),same.symm⟩
    · intro same
      exact B ⟨off _ (by omega),hb,off _ (by omega),same.symm⟩
  have start : ∃ k, k≤1 ∧ b k=false := by
    cases z : b 0
    · exact ⟨0,by decide,z⟩
    · exact ⟨1,by decide,Bool.eq_false_iff.mpr (fun e => flip 0 (by decide) (z.trans e.symm))⟩
  obtain ⟨k,small,z⟩ := start
  have z1 : b (k+1)=true := by
    cases v : b (k+1)
    · exact False.elim (flip k (by omega) (z.trans v.symm))
    · rfl
  have z2 : b (k+2)=false := Bool.eq_false_iff.mpr (fun e => flip (k+1) (by omega) (z1.trans e.symm))
  have z3 : b (k+3)=true := by cases v : b (k+3); exact False.elim (flip (k+2) (by omega) (z2.trans v.symm)); rfl
  have ban := no_ABAB (a+2*k) (shifted h k 8 (by omega))
  apply ban
  refine ⟨off k (by omega),z,?_,?_,?_,?_,?_,?_⟩
  · simpa only [show a+2*k+2=a+2*(k+1) by omega] using off (k+1) (by omega)
  · simpa only [b,show a+2*k+3=a+2*(k+1)+1 by omega] using z1
  · simpa only [show a+2*k+4=a+2*(k+2) by omega] using off (k+2) (by omega)
  · simpa only [b,show a+2*k+5=a+2*(k+2)+1 by omega] using z2
  · simpa only [show a+2*k+6=a+2*(k+3) by omega] using off (k+3) (by omega)
  · simpa only [b,show a+2*k+7=a+2*(k+3)+1 by omega] using z3

/-- Twelve alternating ticks, white first, force 10000 at sites -1 through
+3 on one of the first five white phases. That row also registers a short
eastern mark at zero, with white at sites 1 and 2 on the next tick. -/
theorem five_rises (a : Nat) (h : ∀ u, u<12 → center (a+u)=(u%2==1)) :
    ∃ k, k<5 ∧ let t:=a+2*k
      cell t (-1)=true ∧ cell t 0=false ∧ cell t 1=false ∧ cell t 2=false ∧ cell t 3=false ∧
      cell (t+1) 1=false ∧ cell (t+1) 2=false ∧ EasternPhaseCover.Mark seed 0 t := by
  obtain ⟨k,hk,on⟩ := on_white_phase (shifted (a:=a) (n:=12) h 1 10 (by decide))
  let t := a+2*k
  have w : cell t 0=false := by
    have f:=h (2*k) (by omega)
    rw [show (2*k)%2=0 by omega] at f; exact f
  have b : cell (t+1) 0=true := by
    have f:=h (2*k+1) (by omega)
    rw [show (2*k+1)%2=1 by omega] at f
    change cell (a+2*k+1) 0=true
    rw [Nat.add_assoc]; exact f
  have on' : cell (t+2) 1=true := by
    simpa only [show a+2*1+2*k=t+2 by dsimp [t]; omega] using on
  obtain ⟨y,z,v⟩ := (four_white_readout t w b).mp on'
  have left := cell_left t 0
  have y' : cell (t+1) 1=false := by change rule (cell t 0) (cell t 1) (cell t 2)=false; rw [w,y,z]; rfl
  have z' : cell (t+1) 2=false := by change rule (cell t 1) (cell t 2) (cell t 3)=false; rw [y,z,v]; rfl
  refine ⟨k,hk,?_,w,y,z,v,y',z',Or.inr ?_⟩
  · change cell t (-1)=xor (cell (t+1) 0) (cell t 0 || cell t 1) at left
    rw [b,w,y] at left
    exact left
  · change evol seed t 2=false ∧ evol seed t 1=evol seed (t+1) 1
    simpa only [evol_seed] using And.intro z (y.trans y'.symm)

/-- Unconditional at every age of the singleton. In thirteen centre ticks
there is either a doublet, or a marked rise carrying the four-white row.
Under an alternating tail the latter therefore occurs with bounded gaps. -/
theorem doublet_or_marked_row (T : Nat) :
    (∃ u, u<12 ∧ center (T+u)=center (T+u+1)) ∨
    (∃ t, T≤t ∧ t≤T+9 ∧ cell t (-1)=true ∧
      (∀ i : Nat, i≤3 → cell t i=false) ∧ EasternPhaseCover.Mark seed 0 t) := by
  by_cases early : ∃ u, u<12 ∧ center (T+u)=center (T+u+1)
  · exact Or.inl early
  right
  have flip (u : Nat) (hu : u<12) : center (T+u+1)=!center (T+u) := by
    have diff : center (T+u)≠center (T+u+1) := fun e => early ⟨u,hu,e⟩
    generalize center (T+u+1)=v at diff ⊢
    generalize center (T+u)=b at diff ⊢
    cases b <;> cases v <;> simp_all
  have start : ∃ d, d≤1 ∧ center (T+d)=false := by
    cases first : center T
    · exact ⟨0,by decide,by simpa using first⟩
    · have next := flip 0 (by decide)
      exact ⟨1,by decide,by simpa [first] using next⟩
  obtain ⟨d,hd,w⟩ := start
  have alternating : Alt (T+d) 12 := by
    intro u
    induction u with
    | zero => intro _; simpa using w
    | succ u ih =>
      intro hu
      rw [←Nat.add_assoc,show T+d+u+1=T+(d+u)+1 by omega,flip _ (by omega),
        ←Nat.add_assoc,ih (by omega)]
      by_cases b : u%2=1
      · simp [b,show (u+1)%2=0 by omega]
      · simp [show u%2=0 by omega,show (u+1)%2=1 by omega]
  obtain ⟨k,hk,flank,c,y,z,v,_,_,mark⟩ := five_rises (T+d) alternating
  refine ⟨T+d+2*k,by omega,by omega,flank,?_,mark⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with e|e|e|e <;> subst i <;> assumption

end FourWhites
