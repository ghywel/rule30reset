module
public import Branches
public import FourLog

/-!
# How to make the first difference audible

A stretch of dispensable observations can settle an as yet unknown future.
It suffices to revisit one context inside that stretch. If a centre clock
exists, every interval contains a compulsory date paired to another actual
seed date. The second date has a finite deadline.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches
open Rule30Jen Rule30MaskedJen Rule30DiagonalReversal

def Skip (r v : Nat) : Prop := C v = true ∨ Determined r cell v

private theorem launch {n v w : Nat} (h : Past true n v w) :
    EastAgree n cell v (fun t => cell (w-n+t)) := by
  have le := h.2.1
  have lv := h.1
  constructor
  · intro s hs
    dsimp only
    rw [show w-n+(n-s)=w-s by omega]
    exact (h.2.2.1 s hs).symm
  · intro s hs j z
    dsimp only
    rw [show w-n+(n-s)=w-s by omega]
    have zw : cell (w-s) 0 = false := (h.2.2.1 s j).symm.trans z
    have d := h.2.2.2 rfl s hs j
    have e := h.2.2.1 (s-1) (by omega)
    rw [show v-(s-1)=v-s+1 by omega,show w-(s-1)=w-s+1 by omega] at e
    change cell (v-s) (0-1) = cell (w-s) (0-1) at d
    rw [left_of_white _ 0 z, left_of_white _ 0 zw] at d
    unfold C at e
    rw [e] at d
    exact (by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → c=b) _ _ _ d

private theorem cutOrbit (t : Nat) : Orbit (fun i => cell (t+i)) := by
  intro i j
  dsimp only
  rw [← Nat.add_assoc]
  rfl

/-- When the earlier date is resolved the later date cannot hide a change
by changing the eastern input. The next centre has not been used. -/
theorem skipSame {n v w : Nat} (h : Past true n v w) (free : Skip n v) :
    Y v = Y w := by
  have c : C v = C w := h.2.2.1 0 (by omega)
  change (C v || cell v 1) = (C w || cell w 1)
  rcases free with b|g
  · simp [← c,b]
  have self : Past true n v v := ⟨h.1,h.1,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  have a := (g.eastFixed orbit_cell).2.2 _ _ (cutOrbit (v-n)) (cutOrbit (w-n))
    (launch self) (launch h)
  rw [Nat.sub_add_cancel h.1,Nat.sub_add_cancel h.2.1] at a
  rw [a,c]

private theorem heard {n v w : Nat} (h : Past true n v w)
    (d : face v ≠ face w) (y : Y v = Y w) :
    W v ≠ W w ∧ out (face v) ≠ out (face w) := by
  have c : C v = C w := h.2.2.1 0 (by omega)
  have ne : W v ≠ W w := fun e => d (by simp only [face,c,e,y])
  refine ⟨ne,?_⟩
  change (W v ^^ Y v) ≠ (W w ^^ Y w)
  rw [y]
  exact (by decide : ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c)) _ _ _ ne

/-- No clock, no predicted phase. Only the dates between the two matching
contexts have to be resolved. -/
theorem escape {n t u : Nat} (lt : t < u)
    (c : ∀ i ≤ n, C (t+i) = C (u+i)) (x : ∀ i < n, W (t+i) = W (u+i))
    (free : ∀ v, t+n ≤ v → v < u+n → Skip n v) :
    ∃ v w, t+n ≤ v ∧ v < u+n ∧ u+n ≤ w ∧ w < 2*u ∧
      Past true n v w ∧ Y v = Y w ∧ W v ≠ W w ∧ C (v+1) ≠ C (w+1) := by
  obtain ⟨v,w,a,b,k,l,_,h,e⟩ := anchor (p:=1) lt (by omega) c x
  have y := skipSame h (free v a b)
  exact ⟨v,w,a,b,k,l,h,y,heard h e y⟩

/-- The repeated contexts can have different memories in different tests.
No asymptotic growth rate for their length is required. -/
theorem loops (loop : ∀ m, ∃ n t u : Nat, m ≤ n ∧ t < u ∧
    (∀ i ≤ n, C (t+i) = C (u+i)) ∧ (∀ i < n, W (t+i) = W (u+i)) ∧
    (∀ v, t+n ≤ v → v < u+n → Skip n v)) : ¬EventuallyPeriodic C := by
  apply clockFree.mpr
  intro m
  obtain ⟨n,t,u,l,h,c,x,f⟩ := loop m
  obtain ⟨v,w,a,b,k,_,g,_,_,d⟩ := escape h c x f
  exact ⟨v,w,by omega,⟨by omega,by omega,fun j i => g.2.2.1 j (by omega),by simp⟩,d⟩

/-- Long runs at one fixed memory give a literal west-only change after
arbitrarily long joint pasts, on every clock. -/
theorem longRuns {r : Nat} (runs : ∀ L N, ∃ v ≥ N, ∀ t, v ≤ t → t < v+L → Skip r t) :
    ∃ a b, a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2 ∧ out a ≠ out b ∧ Survives true a b := by
  have g : Often true (fun v w => (face v).2.1 ≠ (face w).2.1 ∧
      (face v).2.2 = (face w).2.2 ∧ out (face v) ≠ out (face w)) := by
    intro m p N hp
    let n := m+r
    obtain ⟨s,k,z⟩ := runs (n+2^(n+1+n)*p) N
    obtain ⟨v,w,t,u,l,_,e,h,d⟩ := finiteFork n p s hp
    have mr : m ≤ n := by unfold n; omega
    have rn : r ≤ n := by unfold n; omega
    have a : Skip n v := by
      rcases z v (by omega) (by omega) with b|b
      · exact Or.inl b
      · exact Or.inr (b.mono rn h.1)
    have y := skipSame h a
    exact ⟨v,w,by omega,l,e,⟨by omega,by omega,fun i j => h.2.2.1 i (by omega),
      fun _ i j b => h.2.2.2 rfl i j (by omega)⟩,(heard h d y).1,y,(heard h d y).2⟩
  obtain ⟨a,b,⟨i,j,k⟩,l⟩ := fixedFaces
    (A:=fun a b => a.2.1 ≠ b.2.1 ∧ a.2.2=b.2.2 ∧ out a ≠ out b) g
  exact ⟨a,b,i,j,k,l⟩

/-- Neither the period nor a growth rate for the intervals appears in
the hypothesis. Skips are tested on the actual seed, at one lookback. -/
theorem noClockOfRuns {r : Nat}
    (runs : ∀ L N, ∃ v ≥ N, ∀ t, v ≤ t → t < v+L → Skip r t) :
    ¬EventuallyPeriodic C := by
  obtain ⟨a,b,_,_,d,g⟩ := longRuns runs
  apply exactPair.mpr
  refine ⟨a,b,d,?_⟩
  intro n p N hp
  obtain ⟨v,w,t,e,f,h,k⟩ := g n p N hp
  exact ⟨v,w,t,e,f,⟨h.1,h.2.1,h.2.2.1,by simp⟩,k⟩

private theorem same {T p v w : Nat} (per : ∀ t ≥ T, C (t+p) = C t)
    (a : T ≤ v) (b : T ≤ w) (e : v%p=w%p) : C v = C w := by
  obtain ⟨k,j,g⟩ := Nat.mod_eq_mod_iff.mp e
  rw [← periodic_mul per k v a,g,periodic_mul per j w b]

/-- At fixed memory, a proposed centre clock forces genuine paired readings
at bounded gaps. The first occurs within Kp ticks, the second by twice the
upper bound for the later start. -/
theorem compulsoryGap {p T n K : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, C (t+p) = C t)
    (cap : 24*63^n ≤ K*53^n) (S : Nat) (late : T ≤ S) :
    ∃ v w, S+n ≤ v ∧ v < S+n+K*p ∧ v < w ∧ w < 2*(S+K*p) ∧
      v%p=w%p ∧ Past true n v w ∧ W v ≠ W w ∧ Y v ≠ Y w ∧
      ¬Skip n v ∧ ¬Skip n w := by
  obtain ⟨i,j,g,l,x⟩ := sevenCap (d:=1) per cap S late (Nat.one_dvd _) id
  change ∀ q < n, W (S+i*p+q) = W (S+j*p+q) at x
  have lt := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right g hp) S
  have le := Nat.add_le_add_left (Nat.mul_le_mul_right p l) S
  have e : (S+i*p)%p = (S+j*p)%p := by simp
  have c (q : Nat) (_ : q ≤ n) : C (S+i*p+q) = C (S+j*p+q) :=
    same per (by omega) (by omega) (phase e q)
  obtain ⟨v,w,a,b,k,m,u,h,d⟩ := anchor lt e c x
  have next := same per (by omega : T ≤ v+1) (by omega : T ≤ w+1) (phase u 1)
  have y : Y v ≠ Y w := fun eq => (heard h d eq).2 next
  have diff : W v ≠ W w := by
    change (W v ^^ Y v) = (W w ^^ Y w) at next
    intro r
    rw [r] at next
    exact y ((by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c) _ _ _ next)
  have rev : Past true n w v :=
    ⟨h.2.1,h.1,fun s hs => (h.2.2.1 s hs).symm,fun z s i j => (h.2.2.2 z s i j).symm⟩
  exact ⟨v,w,by omega,by omega,by omega,by omega,u,h,diff,y,
    fun f => y (skipSame h f),fun f => y (skipSame rev f).symm⟩

/-- A sequence of gaps growing faster than the seven-cell bound
also suffices when the lookback varies between intervals. -/
theorem noClockOfRatios
    (runs : ∀ B N, ∃ n K S, N ≤ S ∧ 24*63^n ≤ K*53^n ∧
       ∀ v, S+n ≤ v → v < S+n+K*B → Skip n v) :
    ¬EventuallyPeriodic C := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨n,K,S,late,b,h⟩ := runs p T
  obtain ⟨v,_,a,c,_,_,_,_,_,_,bad,_⟩ := compulsoryGap hp per b S late
  exact bad (h v a c)

end Ruliology.CellularAutomata.Rule30Branches
