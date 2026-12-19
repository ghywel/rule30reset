module

public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-!
# Copies within the 0001 clock

We use only that +1 is white at phase zero. At phases one and two
the western neighbour can be modelled by two disjoint bits per block.
The inverse recurrence is the analogue of Rule30WesternTrace.reconstruct.
The stronger eventual skeleton in Rule30PeriodFourSkeleton makes the
second of those bits eventually zero for the singleton.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FourClock
open Rule30Jen

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def west (r v : Nat → Bool) : Nat → Nat → Bool
  | 0, j => decide (j%4 = 3)
  | 1, j => match j%4 with
    | 0 => false
    | 1 => r (j/4)
    | 2 => v (j/4)
    | _ => true
  | d+2, j => rule (west r v (d+1) (j+1)) (west r v (d+1) j) (west r v d j)

private theorem bits (r v : Nat → Bool) (ok : ∀ k, r k = true → v k = false) :
    west r v 7 3 = !r 2 ∧ west r v 6 4 = r 2 ∧
    west r v 3 7 = !r 2 ∧ west r v 3 9 = !r 2 ∧ west r v 2 8 = r 2 ∧
    west r v 5 7 = v 2 ∧ west r v 4 7 = !v 2 ∧ west r v 4 8 = !v 2 ∧
    west r v 3 8 = v 2 ∧ west r v 2 10 = !v 2 := by
  have a := ok 0
  have b := ok 1
  have c := ok 2
  have d := ok 3
  simp only [west, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
    decide_true, decide_false]
  revert a b c d
  generalize r 0 = a₀, r 1 = a₁, r 2 = a₂, r 3 = a₃, v 0 = b₀, v 1 = b₁,
    v 2 = b₂, v 3 = b₃
  revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  decide +kernel

def Clock (T : Nat) := ∀ j, cell (T+j) 0 = decide (j%4=3)
def Entry (T : Nat) := ∀ k, cell (T+4*k) 1 = false
def r (T k : Nat) := cell (T+4*k+1) (-1)
def v (T k : Nat) := cell (T+4*k+2) (-1)

/-- At a block start the eastern two sites read out both bits. -/
private theorem east (t : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = false)
    (c : cell (t+2) 0 = false) (d : cell (t+3) 0 = true) (e : cell t 1 = false) :
    cell (t+1) 1 = cell (t+1) (-1) ∧ cell t 2 = cell (t+1) (-1) ∧
    cell (t+2) 1 = !cell (t+2) (-1) ∧ cell (t+1) 2 = !cell (t+2) (-1) ∧
    (cell (t+1) (-1) = true → cell (t+2) (-1) = false) := by
  have z : cell (t+1) 1 = cell t 2 := by
    change rule (cell t 0) (cell t 1) (cell t 2) = _
    rw [a,e]; cases cell t 2 <;> rfl
  have w : cell (t+1) 2 = (cell t 2 || cell t 3) := by
    change rule (cell t 1) (cell t 2) (cell t 3) = _
    rw [e]; cases cell t 2 <;> cases cell t 3 <;> rfl
  have u : cell (t+2) 1 = cell (t+1) 2 := by
    change rule (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2) = _
    rw [b,z,w]
    cases cell t 2 <;> cases cell t 3 <;> rfl
  have l : cell (t+1) (-1) = cell t 2 := by
    change cell (t+1) (0-1) = _
    rw [cell_left,c,b,show (0:Int)+1 = 1 by decide,z]; cases cell t 2 <;> rfl
  have m : cell (t+2) (-1) = !cell (t+1) 2 := by
    change cell (t+2) (0-1) = _
    rw [cell_left,d,c,show (0:Int)+1 = 1 by decide,u]
    cases cell (t+1) 2 <;> rfl
  rw [z,l,u,m,w]
  cases cell t 2 <;> cases cell t 3 <;> decide

private theorem phases {T : Nat} (h : Clock T) (e : Entry T) (k : Nat) :
    cell (T+4*k+1) 1 = r T k ∧ cell (T+4*k) 2 = r T k ∧
    cell (T+4*k+2) 1 = !v T k ∧ cell (T+4*k+1) 2 = !v T k ∧
    (r T k = true → v T k = false) := by
  apply east (T+4*k) _ _ _ _ (e k)
  · rw [h]; simp
  · rw [Nat.add_assoc,h]; simp
  · rw [Nat.add_assoc,h]; simp
  · rw [Nat.add_assoc,h]; simp

private theorem reconstruct {T : Nat} (h : Clock T) (e : Entry T) :
    ∀ d j : Nat, cell (T+j) (-(d:Int)) = west (r T) (v T) d j
  | 0,j => h j
  | 1,j => by
    have eq : j=4*(j/4)+j%4 := by omega
    match c : j%4 with
    | 0 =>
      have z : cell (T+j) 1 = false := by rw [show j=4*(j/4) by omega]; exact e _
      change cell (T+j) (0-1) = _
      rw [cell_left, Nat.add_assoc,h,h,show (0:Int)+1 = 1 by decide,z,c, show (j+1)%4=1 by omega,west,c]
      rfl
    | 1 =>
      rw [west,c]
      change cell (T+j) (-1) = cell (T+4*(j/4)+1) (-1)
      rw [show T+j=T+4*(j/4)+1 by omega]
    | 2 =>
      rw [west,c]
      change cell (T+j) (-1) = cell (T+4*(j/4)+2) (-1)
      rw [show T+j=T+4*(j/4)+2 by omega]
    | n+3 =>
      have c3 : j%4 = 3 := by omega
      change cell (T+j) (0-1) = _
      rw [cell_left,Nat.add_assoc,h,h,c3,show (j+1)%4=0 by omega,west,c3]
      rfl
  | d+2,j => by
    rw [show -((d+2:Nat):Int) = -((d+1:Nat):Int)-1 by omega, cell_left,
        show -((d+1:Nat):Int)+1 = -(d:Int) by omega, Nat.add_assoc,
        reconstruct h e (d+1) (j+1),reconstruct h e (d+1) j,reconstruct h e d j]
    rfl

/-- At block start t+8, the second white has seven sites and an
additional reading at −3. The third has an additional reading at −4. -/
def Copies (t : Nat) : Prop :=
  let a := cell (t+9) (-1)
  let b := cell (t+10) (-1)
  (cell (t+3) (-7) = !a ∧ cell (t+4) (-6) = a ∧ cell (t+7) (-3) = !a ∧
   cell (t+9) (-3) = !a ∧ cell (t+8) (-2) = a ∧ cell (t+9) 1 = a ∧ cell (t+8) 2 = a) ∧
  (cell (t+7) (-5) = b ∧ cell (t+7) (-4) = !b ∧ cell (t+8) (-4) = !b ∧
   cell (t+8) (-3) = b ∧ cell (t+10) (-2) = !b ∧ cell (t+10) 1 = !b ∧ cell (t+9) 2 = !b)

private theorem shift {T : Nat} (h : Clock T) (k : Nat) : Clock (T+4*k) := by
  intro j
  rw [Nat.add_assoc,h]
  simp

theorem copies {T : Nat} (h : Clock T) (e : Entry T) (k : Nat) : Copies (T+4*k) := by
  let t := T+4*k
  have c : Clock t := shift h k
  have l : Entry t := by
    intro j
    unfold t
    rw [Nat.add_assoc,← Nat.mul_add]
    exact e _
  obtain ⟨e₁,e₂,e₃,e₄,_⟩ := phases c l 2
  obtain ⟨a,b,x,y,z,p,q,w,m,n⟩ := bits (r t) (v t) (fun j => (phases c l j).2.2.2.2)
  exact ⟨⟨(reconstruct c l 7 3).trans a,(reconstruct c l 6 4).trans b,
    (reconstruct c l 3 7).trans x,(reconstruct c l 3 9).trans y,
    (reconstruct c l 2 8).trans z,e₁,e₂⟩,
    ⟨(reconstruct c l 5 7).trans p,(reconstruct c l 4 7).trans q,
    (reconstruct c l 4 8).trans w,(reconstruct c l 3 8).trans m,
    (reconstruct c l 2 10).trans n,e₃,e₄⟩⟩

theorem live {T : Nat} (h : Clock T) (e : Entry T) (zero : ∀ k, v T k = false) :
    ¬ EventuallyPeriodic (r T) := by
  rintro ⟨K,q,hq,p⟩
  have y : EventuallyPeriodic (fun t => cell t 0) := by
    refine ⟨T,4,by decide,fun t ht => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    dsimp only
    rw [Nat.add_assoc,h,h]; simp
  have b : EventuallyPeriodic (fun t => cell t (-1)) := by
    refine ⟨T+4*K,4*q,by omega,fun t ht => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
    change cell (T+j+4*q) (-(1:Nat):Int) = cell (T+j) (-(1:Nat):Int)
    rw [Nat.add_assoc,reconstruct h e 1,reconstruct h e 1,west,west,
      show (j+4*q)%4 = j%4 by omega,show (j+4*q)/4=j/4+q by omega,
      p _ (by omega), zero,zero]
  exact (by decide : (-1:Int) ≠ 0) (periodic_column_unique _ _ b y)

/-- For a 0001 centre alone, pass to the aligned onset of the kit skeleton.
The second white carries the aperiodic signal. The third is frozen. -/
theorem eventual {T : Nat} (h : Clock T) :
    ∃ U ≥ T, (U-T)%4 = 0 ∧ Clock U ∧ Entry U ∧ (∀ k, cell (U+4*k) 3 = true) ∧
      (∀ k, Copies (U+4*k)) ∧
      (∀ k, v U k = false) ∧ ¬ EventuallyPeriodic (r U) := by
  obtain ⟨S,_,sk⟩ := Rule30PeriodFourSkeleton.skeleton_0001_explicit T (by
    intro t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [h,Nat.add_sub_cancel_left])
  let U := T+4*S
  have c : Clock U := shift h S
  have e : Entry U := fun k => ((sk _ (by unfold U; omega : S ≤ U+4*k)).1
    (by unfold U; omega)).1
  have zero : ∀ k, v U k = false := fun k => ((sk _ (by unfold U; omega : S ≤ U+4*k+2)).2.2.1
    (by unfold U; omega)).2
  have black : ∀ k, cell (U+4*k) 3 = true := fun k => ((sk _ (by unfold U; omega : S ≤ U+4*k)).1
    (by unfold U; omega)).2.1
  exact ⟨U,by unfold U; omega,by unfold U; omega,c,e,black,copies c e,zero,live c e zero⟩

/-- Vanishing of the third-phase bit simplifies the deeper formulas. -/
private theorem outer (a b : Nat → Bool) (zero : ∀ j, b j = false) :
    west a b 8 6 = a 3 ∧ west a b 9 6 = !a 3 ∧
    west a b 10 4 = a 3 ∧ west a b 11 3 = !a 3 ∧
    west a b 4 10 = a 3 ∧ west a b 5 9 = !a 3 := by
  simp only [west, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
    decide_true, decide_false, zero]
  generalize a 0 = a₀, a 1 = a₁, a 2 = a₂, a 3 = a₃
  revert a₀ a₁ a₂ a₃
  decide +kernel

/-- Thirteen different sites carry the bit at (t+13,−1). -/
def Thirteen (t : Nat) : Prop :=
  let a := cell (t+13) (-1)
  cell (t+3) (-11) = !a ∧ cell (t+4) (-10) = a ∧
  cell (t+6) (-9) = !a ∧ cell (t+6) (-8) = a ∧
  cell (t+7) (-7) = !a ∧ cell (t+8) (-6) = a ∧
  cell (t+9) (-5) = !a ∧ cell (t+10) (-4) = a ∧
  cell (t+11) (-3) = !a ∧ cell (t+12) (-2) = a ∧
  cell (t+13) 1 = a ∧ cell (t+12) 2 = a

theorem thirteen {T : Nat} (h : Clock T) (e : Entry T) (zero : ∀ k, v T k = false)
    (k : Nat) : Thirteen (T+4*k) := by
  let t := T+4*k
  have c : Clock t := shift h k
  have l : Entry t := by
    intro j
    unfold t
    rw [Nat.add_assoc,← Nat.mul_add]
    exact e _
  have z : ∀ j, v t j = false := by
    intro j
    unfold v t
    rw [Nat.add_assoc T (4*k) (4*j),← Nat.mul_add]
    exact zero _
  obtain ⟨a,b,d,f,g,o⟩ := outer (r t) (v t) z
  have m := copies c l 1
  obtain ⟨u,w,x,_,y,i,j⟩ := m.1
  exact ⟨(reconstruct c l 11 3).trans f,(reconstruct c l 10 4).trans d,
    (reconstruct c l 9 6).trans b,(reconstruct c l 8 6).trans a,u,w,
    (reconstruct c l 5 9).trans o,(reconstruct c l 4 10).trans g,x,y,i,j⟩

open Rule30WhitePhaseComplexity Rule30BerlekampMassey

/-- Once the third eastern cell is black on each block start, it also
contributes at the very next tick. -/
def Fourteen (t : Nat) : Prop := Thirteen t ∧ cell (t+13) 3 = !cell (t+13) (-1)

theorem fourteen {T : Nat} (h : Clock T) (e : Entry T) (zero : ∀ k, v T k = false)
    (black : ∀ k, cell (T+4*k) 3 = true) (k : Nat) : Fourteen (T+4*k) := by
  refine ⟨thirteen h e zero k,?_⟩
  have p := (phases h e (k+3)).2.1
  have b := black (k+3)
  unfold r at p
  rw [show T+4*(k+3)=T+4*k+12 by omega] at p b
  let t := T+4*k+12
  change rule (cell t 2) (cell t 3) (cell t 4) = !cell (t+1) (-1)
  change cell t 3 = true at b
  change cell t 2 = cell (t+1) (-1) at p
  rw [p,b]
  cases cell (t+1) (-1) <;> rfl


/-- The clock alone suffices. Any fixed finite prefix deletion and any
nonempty chain of positive-lag differences remove all signs and yield a
common stream of complexity above half at arbitrarily large lengths. -/
theorem fourteen_high {T : Nat} (h : Clock T) :
    ∃ U ≥ T, (U-T)%4 = 0 ∧ (∀ k, Fourteen (U+4*k)) ∧
      ¬ EventuallyPeriodic (r U) ∧
      ∀ s d ds M, ∃ n ≥ M,
        n < 2 * linComp (differences (d::ds) (dropSamples (s+3) (r U))) n := by
  obtain ⟨U,a,b,c,e,black,_,z,g⟩ := eventual h
  refine ⟨U,a,b,fourteen c e z black,g,fun s d ds M => ?_⟩
  apply Classical.byContradiction
  intro bad
  apply g
  exact (low_iff _).1 ⟨s+3,d,ds,M,fun n hn => Nat.le_of_not_gt
    (fun hi => bad ⟨n,hn,hi⟩)⟩

end Ruliology.CellularAutomata.Rule30FourClock
