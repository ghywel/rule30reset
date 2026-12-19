module
public import Phases
public import FifthLocal

/-!
# Five staggered copies of one aperiodic signal

Assuming an eventual singleton centre clock, choose a live phase of the
west neighbour. Four other columns read the very same stream, up to fixed
complements, with delays at most four. See fifth.md for a short proof.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30Prize Rule30WhitePhaseComplexity Rule30BerlekampMassey

/-- Read site i at offset d in a five-date sample. The reference point is
the west neighbour at the last date. -/
def Copy (a P : Nat) (i : Int) (d : Nat) : Prop :=
  ∃ z : Bool, ∀ k, cell (a+P*k+d) i = (z ^^ cell (a+P*k+4) (-1))

def Five (a P : Nat) : Prop :=
  Live (a+4) P ∧ (∀ k, cell (a+P*k+4) 0 = false) ∧ Copy a P 1 4 ∧ Copy a P (-3) 2 ∧
    ((Copy a P (-2) 3 ∧ (Copy a P 2 3 ∨ Copy a P (-4) 1 ∨ Copy a P (-5) 2)) ∨
      (Copy a P (-4) 1 ∧ Copy a P (-5) 0))

def Found (T p : Nat) := ∃ a ≥ T, ∃ q > 0, Five a (p*q)

private theorem white {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (k : Nat) : cell (a+p*k+4) 0 = false :=
  (fix cl ha k 4).trans (liveWhite cl (by omega) l)

private theorem nearEast {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) : Copy a p 1 4 := by
  refine ⟨cell (a+5) 0,fun k => ?_⟩
  rw [← fix cl ha k 5]
  change _ = (rule (cell (a+p*k+4) (-1)) (cell (a+p*k+4) 0)
    (cell (a+p*k+4) 1) ^^ _)
  rw [white cl ha l k]
  cases cell (a+p*k+4) (-1) <;> cases cell (a+p*k+4) 1 <;> rfl

private theorem four {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (ready : ∀ k, cell (a+p*k+3) (-1) = cell (a+p*k+3) 0)
    (fifth : Copy a p 2 3 ∨ Copy a p (-4) 1 ∨ Copy a p (-5) 2) :
    Five a p := by
  have e (k : Nat) := entry (a+p*k+2) (white cl ha l k) (ready k)
  refine ⟨l,white cl ha l,nearEast cl ha l,⟨cell (a+2) 0,?_⟩,
    Or.inl ⟨⟨cell (a+3) 0,?_⟩,fifth⟩⟩
  · intro k
    rw [← fix cl ha k 2]
    exact (e k).2.2
  · intro k
    rw [← fix cl ha k 3]
    exact (e k).2.1

private theorem blackReady {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (b : cell (a+3) 0 = true) (k : Nat) :
    cell (a+p*k+3) (-1) = cell (a+p*k+3) 0 := by
  change cell (a+p*k+3) (0-1) = _
  rw [cell_left _ 0, white cl ha l k, fix cl ha k 3, b, Bool.true_or]
  rfl

private theorem refineAux {T p a j : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (r : EventuallyPeriodic (west (a+j) p)) :
    ∃ b ≥ T, ∃ q > 0, Clock T (p*q) ∧ Live (b+4) (p*q) ∧
      (∀ i, cell (b+i) 0 = cell (a+i) 0) ∧
      ∀ k, cell (b+p*q*k+j) (-1) = cell (b+j) (-1) := by
  obtain ⟨u,q,hq,h,f⟩ := refineLive l r
  refine ⟨a+p*u,by omega,q,hq,?_,?_,fix cl ha u,?_⟩
  · intro t ht
    rw [Nat.mul_comm]
    exact periodic_mul (f:=fun i => cell i 0) cl q t ht
  · rwa [show a+p*u+4 = a+4+p*u by omega]
  · intro k
    have e := f k
    simp only [west,sampleAt,Nat.mul_add,Nat.mul_assoc] at e ⊢
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at e ⊢
    exact e

private theorem inside {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (r : EventuallyPeriodic (west (a+3) p)) (c : cell (a+3) 0 = false) :
    Found T p := by
  obtain ⟨b,hb,q,hq,g,v,e,f⟩ := refineAux (j:=3) cl ha l r
  have pre (k : Nat) : cell (b+p*q*k+3) 0 = false := (fix g hb k 3).trans ((e 3).trans c)
  have ready (k : Nat) : cell (b+p*q*k+3) (-1) = cell (b+p*q*k+3) 0 := by
    rw [f,pre]
    apply Classical.byContradiction
    intro bad
    have forced (i : Nat) : west (b+4) (p*q) i = !cell (b+5) 0 := by
      have t := stuck (b+p*q*i+2) (white g hb v i) (by
        change cell (b+p*q*i+3) (-1) ≠ cell (b+p*q*i+3) 0
        rw [f,pre]
        exact bad)
      change cell (b+4+p*q*i) (-1) = _
      rw [show b+4+p*q*i=b+p*q*i+4 by omega,← fix g hb i 5]
      exact t
    exact v ⟨0,1,by decide,fun _ _ => (forced _).trans (forced _).symm⟩
  refine ⟨b,hb,q,hq,four g hb v ready (Or.inl ?_)⟩
  obtain ⟨z,t⟩ := nearEast g hb v
  exact ⟨z,fun k => (fifthEast (b+p*q*k+2) (white g hb v k) (ready k) (pre k)).trans (t k)⟩

private theorem fourthWest {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (l : Live (a+4) p) (b : cell (a+3) 0 = true)
    (r : cell (a+2) 0 = false ∨ cell (a+1) 0 = true ∨
      ∀ k, cell (a+p*k+1) (-1) = cell (a+1) (-1)) : Five a p := by
  apply four cl ha l (blackReady cl ha l b)
  refine Or.inr (Or.inl ⟨cell (a+2) 0 ^^ ((!cell (a+2) 0) || cell (a+1) 0 ||
    cell (a+1) (-1)), fun k => ?_⟩)
  have v := fifthWest (a+p*k+1) ((fix cl ha k 3).trans b) (white cl ha l k)
  change cell (a+p*k+1) (-4) = (cell (a+p*k+2) 0 ^^ cell (a+p*k+4) (-1) ^^
    ((!cell (a+p*k+2) 0) || cell (a+p*k+1) 0 || cell (a+p*k+1) (-1))) at v
  rw [v,fix cl ha k 2,fix cl ha k 1]
  rcases r with f|f|f
  · simp [f,Bool.xor_comm]
  · simp [f,Bool.xor_comm]
  · rw [f k,Bool.xor_assoc,Bool.xor_assoc]
    rw [Bool.xor_comm (cell _ (-1))]

/-- If an entry does not already give the conclusion, its suffix is 0110,
and the earlier white phase is itself live. -/
private theorem exceptional {a T p : Nat} (cl : Clock T p) (ha : T ≤ a)
    (reg : EventuallyPeriodic (west (a+3) p)) (l : Live (a+4) p)
    (no : ¬ Found T p) : Live (a+1) p ∧ cell (a+2) 0 = true ∧ cell (a+3) 0 = true := by
  have black : cell (a+3) 0 = true := by
    cases c : cell (a+3) 0 with
    | true => rfl
    | false => exact (no (inside cl ha l reg c)).elim
  have b : cell (a+2) 0 = true := by
    cases c : cell (a+2) 0 with
    | true => rfl
    | false =>
      apply False.elim
      apply no
      refine ⟨a,ha,1,by decide,?_⟩
      rw [Nat.mul_one]
      exact fourthWest cl ha l black (Or.inl c)
  refine ⟨?_,b,black⟩
  intro e
  obtain ⟨s,hs,q,hq,g,v,t,f⟩ := refineAux (j:=1) cl ha l e
  exact no ⟨s,hs,q,hq,fourthWest g hs v ((t 3).trans black) (Or.inr (Or.inr f))⟩

/-- A run between two pairs of black ticks. Either the first, or the third,
white tick supplies all five readings. -/
private theorem run {a T p z : Nat} (cl : Clock T p) (ha : T ≤ a)
    (b : cell (a+2) 0 = true) (c : cell (a+3) 0 = true)
    (hz : a+4 ≤ z) (live : ∀ i, a+4 ≤ i → i ≤ z → Live i p)
    (d : cell (z+1) 0 = true) (e : cell (z+2) 0 = true) : Found T p := by
  have l := live _ (Nat.le_refl _) hz
  have f (k : Nat) := fix cl ha k
  have u (k : Nat) := (f k 2).trans b
  have v (k : Nat) := (f k 3).trans c
  have w := white cl ha l
  by_cases one : z = a+4
  · subst z
    refine ⟨a,ha,1,by decide,?_⟩
    rw [Nat.mul_one]
    apply four cl ha l (blackReady cl ha l c)
    refine Or.inr (Or.inr ⟨cell (a+7) 0,fun k => ?_⟩)
    rw [← f k 7]
    exact fifthOne (a+p*k+2) (u k) (v k) (w k) ((f k 5).trans d) ((f k 6).trans e)
  have j := live (a+5) (by omega) (by omega)
  have w' (k : Nat) := (f k 5).trans (liveWhite cl (by omega) j)
  by_cases two : z = a+5
  · subst z
    refine ⟨a,ha,1,by decide,?_⟩
    rw [Nat.mul_one]
    apply four cl ha l (blackReady cl ha l c)
    refine Or.inr (Or.inr ⟨false,fun k => ?_⟩)
    rw [Bool.false_xor]
    exact fifthTwo (a+p*k+2) (u k) (v k) (w k) (w' k) ((f k 6).trans d) ((f k 7).trans e)
  have m := live (a+6) (by omega) (by omega)
  have s : T ≤ a+2 := by omega
  have g (k : Nat) := fifthThree (a+p*k+2) (u k) (v k) (w k) (w' k)
    ((f k 6).trans (liveWhite cl (by omega) m))
  refine ⟨a+2,s,1,by decide,?_⟩
  rw [Nat.mul_one]
  refine ⟨m,white cl s m,nearEast cl s m,⟨false,?_⟩,Or.inr ⟨⟨true,?_⟩,⟨false,?_⟩⟩⟩
  · intro k
    rw [Bool.false_xor,show a+2+p*k=a+p*k+2 by omega]
    exact (g k).1
  · intro k
    rw [Bool.true_xor,show a+2+p*k=a+p*k+2 by omega]
    exact (g k).2.1
  · intro k
    rw [Bool.false_xor,show a+2+p*k=a+p*k+2 by omega]
    exact (g k).2.2

/-- The five physical sites come from just four possible templates.
One progression and one set of XOR constants work for the infinite tail. -/
theorem five {T p : Nat} (hp : 0 < p) (cl : Clock T p) : Found T p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ht,r,l⟩ := firstRun cl hp (T+6+3*p)
  obtain ⟨a,rfl⟩ : ∃ a, t = a+3 := ⟨t-3,by omega⟩
  obtain ⟨live,d,e⟩ := exceptional (a:=a) cl (by omega) r l no
  -- Find a preceding regular date far enough inside the periodic tail.
  let b := a+3-3*p
  have hb : T+3 ≤ b := by unfold b; omega
  have prev : b ≤ a+1 := by unfold b; omega
  have black : cell b 0 = true := by
    have q := periodic_mul (f:=fun i => cell i 0) cl 3 b (by omega)
    rw [show b+3*p=a+3 by unfold b; omega] at q
    exact q.symm.trans e
  have reg : EventuallyPeriodic (west b p) := by
    apply Classical.byContradiction
    intro bad
    have z := liveWhite cl (s:=b) (by omega) bad
    simp [black] at z
  obtain ⟨u,hu,hi,w,all⟩ := enter prev reg live
  obtain ⟨s,rfl⟩ : ∃ s, u = s+3 := ⟨u-3,by omega⟩
  obtain ⟨_,x,y⟩ := exceptional (a:=s) cl (by omega) w (all _ (by omega) hi) no
  exact no (run (a:=s) (z:=a+1) cl (by omega) x y hi (fun i h => all i (by omega)) d e)

end Ruliology.CellularAutomata.Rule30Entry
