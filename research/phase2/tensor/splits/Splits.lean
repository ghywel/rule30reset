module
public import Gaps

/-!
# Where a return first splits

When two dates share a joint past, the first later difference happens at one
date. Only that date has to be resolved for the difference to reach the centre.
The other dates between two returns do not matter, so the two dates may be
arbitrarily far apart. Under a centre clock, every late pair of starts on a
common phase first differs by a cancellation at a white centre, at a date that
is compulsory with the whole common past.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches
open Rule30Jen Rule30MaskedJen

/-- A western change after a matching joint past reaches the centre when the
earlier date is resolved, in particular when its centre is black. -/
theorem resolvedHeard {n x y : Nat} (h : Past true n x y) (s : Skip n x)
    (d : W x ≠ W y) : C (x+1) ≠ C (y+1) := by
  have e := skipSame h s
  rw [← output x, ← output y]
  change (W x ^^ Y x) ≠ (W y ^^ Y y)
  rw [e]
  exact (by decide : ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c)) _ _ _ d

/-- One resolved date per pair suffices, at unbounded joint memory. -/
theorem resolvedSplits
    (h : ∀ m, ∃ n x y, m ≤ n ∧ x < y ∧ Past true n x y ∧ Skip n x ∧ W x ≠ W y) :
    ¬EventuallyPeriodic C := by
  apply clockFree.mpr
  intro m
  obtain ⟨n,x,y,l,lt,p,s,d⟩ := h m
  exact ⟨x,y,lt,⟨by have := p.1; omega,by have := p.2.1; omega,
    fun j i => p.2.2.1 j (by omega),by simp⟩,resolvedHeard p s d⟩

/-- The hypothesis of `loops` supplies such pairs, through `escape`. -/
theorem loopsSplits (loop : ∀ m, ∃ n t u : Nat, m ≤ n ∧ t < u ∧
    (∀ i ≤ n, C (t+i) = C (u+i)) ∧ (∀ i < n, W (t+i) = W (u+i)) ∧
    (∀ v, t+n ≤ v → v < u+n → Skip n v)) :
    ∀ m, ∃ n x y, m ≤ n ∧ x < y ∧ Past true n x y ∧ Skip n x ∧ W x ≠ W y := by
  intro m
  obtain ⟨n,t,u,l,h,c,x,f⟩ := loop m
  obtain ⟨v,w,a,b,k,_,g,_,d,_⟩ := escape h c x f
  exact ⟨n,v,w,l,by omega,g,f v a b,d⟩

private theorem sameC {T p v w : Nat} (per : ∀ t ≥ T, C (t+p) = C t)
    (a : T ≤ v) (b : T ≤ w) (e : v%p=w%p) : C v = C w := by
  obtain ⟨k,j,g⟩ := Nat.mod_eq_mod_iff.mp e
  rw [← periodic_mul per k v a,g,periodic_mul per j w b]

private theorem nextY {x y : Nat} (w : W x = W y) (c : C (x+1) = C (y+1)) : Y x = Y y := by
  rw [← output x, ← output y] at c
  change (W x ^^ Y x) = (W y ^^ Y y) at c
  rw [w] at c
  exact (by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c) _ _ _ c

/-- Under a centre clock, a western difference between two late dates on a common
phase is always cancelled: the centre is white and the effective east differs too. -/
theorem clockCancels {T p x y : Nat} (per : ∀ s ≥ T, C (s+p) = C s)
    (a : T ≤ x) (b : T ≤ y) (ph : x%p = y%p) (split : W x ≠ W y) :
    C x = false ∧ Y x ≠ Y y := by
  have c : C (x+1) = C (y+1) := sameC per (by omega) (by omega) (phase ph 1)
  have yd : Y x ≠ Y y := fun e => split (by
    rw [← output x, ← output y] at c
    change (W x ^^ Y x) = (W y ^^ Y y) at c
    rw [e] at c
    exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b) _ _ _ c)
  refine ⟨?_,yd⟩
  cases z : C x
  · rfl
  · exfalso
    apply yd
    have z' : C y = true := (sameC per a b ph).symm.trans z
    change (C x || cell x 1) = (C y || cell y 1)
    rw [z,z']
    rfl

/-- **Late returns under a clock first split by a cancellation.** Suppose the
centre has period p from T. Any two starts T ≤ t < u on a common phase first
differ at some offset i < u. There the centre is white, the western and the
effective eastern inputs both change, and both dates are compulsory with
their whole common past of length i. -/
theorem periodicCancel {T p t u : Nat} (per : ∀ s ≥ T, C (s+p) = C s)
    (late : T ≤ t) (lt : t < u) (ph : t%p = u%p) :
    ∃ i, i < u ∧ Past true i (t+i) (u+i) ∧ C (t+i) = false ∧
      W (t+i) ≠ W (u+i) ∧ Y (t+i) ≠ Y (u+i) ∧ ¬Skip i (t+i) ∧ ¬Skip i (u+i) := by
  have cc (j : Nat) : C (t+j) = C (u+j) := sameC per (by omega) (by omega) (phase ph j)
  have cn (j : Nat) : C (t+j+1) = C (u+j+1) := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact cc (j+1)
  have ex : ∃ i, W (t+i) ≠ W (u+i) := by
    apply Classical.byContradiction
    intro no
    have all (i : Nat) : W (t+i) = W (u+i) :=
      Classical.byContradiction fun ne => no ⟨i,ne⟩
    exact window_jen lt (fun s _ => cc s) (fun s _ => nextY (all s) (cn s))
  have least : ∃ i, W (t+i) ≠ W (u+i) ∧ ∀ j < i, W (t+j) = W (u+j) := by
    obtain ⟨k,hk⟩ := ex
    revert hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases h : ∃ j, j < k ∧ W (t+j) ≠ W (u+j)
      · obtain ⟨j,hj,ne⟩ := h
        exact ih j hj ne
      · exact ⟨k,hk,fun j hj => Classical.byContradiction fun ne => h ⟨j,hj,ne⟩⟩
  obtain ⟨i,hi,before⟩ := least
  have small : i < u := by
    apply Classical.byContradiction
    intro big
    exact window_jen lt (fun s _ => cc s)
      (fun s hs => nextY (before s (by omega)) (cn s))
  have past : Past true i (t+i) (u+i) := by
    refine ⟨by omega,by omega,?_,?_⟩
    · intro j _
      rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
      exact cc _
    · intro _ j a b
      rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
      exact before _ (by omega)
  have rev : Past true i (u+i) (t+i) :=
    ⟨past.2.1,past.1,fun s hs => (past.2.2.1 s hs).symm,
     fun z s a b => (past.2.2.2 z s a b).symm⟩
  obtain ⟨white,yd⟩ := clockCancels per (by omega : T ≤ t+i) (by omega : T ≤ u+i) (phase ph i) hi
  exact ⟨i,small,past,white,hi,yd,fun s => yd (skipSame past s),
    fun s => yd (skipSame rev s).symm⟩

end Ruliology.CellularAutomata.Rule30Branches
