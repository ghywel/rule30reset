module
public import Predictor

/-!
# A predictor has only finite components of heard visits

Group the visits to one marker by the first place a centre split
is available. All pairs across this fork are heard and no heard
edge leaves this group. A prediction holds exactly when each of
these groups is finite. No recurrence of the whole orbit is used.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Components
open Payment Predictor

theorem refl (n t : Nat) : Agree n t t := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem symm {n t u : Nat} (a : Agree n t u) : Agree n u t :=
  ⟨fun j l => (a.1 j l).symm, fun j l => (a.2 j l).symm⟩

theorem trans {n t u v : Nat} (a : Agree n t u) (b : Agree n u v) : Agree n t v :=
  ⟨fun j l => (a.1 j l).trans (b.1 j l), fun j l => (a.2 j l).trans (b.2 j l)⟩

theorem shorter {n m t u : Nat} (a : Agree m t u) (b : n ≤ m) : Agree n t u :=
  ⟨fun j l => a.1 j (by omega),fun j l => a.2 j (by omega)⟩

theorem hears {m t u : Nat} (a : Agree m t u)
    (e : C (t+m+1) ≠ C (u+m+1)) : Heard t u := by
  refine ⟨m+1,?_,fun j l => a.1 j (by omega), fun j l => a.2 j (by omega)⟩
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact e

theorem fork {k t u : Nat} (a : Agree k t u) (e : Heard t u) :
    ∃ m ≥ k, Agree m t u ∧ C (t+m+1) ≠ C (u+m+1) := by
  obtain ⟨i,d,c,w⟩ := e
  have big := Nat.lt_of_not_ge (show ¬i ≤ k from fun l => d (a.1 i l))
  cases i with
  | zero => omega
  | succ i =>
    rw [← Nat.add_assoc,← Nat.add_assoc] at d
    exact ⟨i,by omega,⟨fun j l => c j (by omega),fun j l => w j (by omega)⟩,d⟩

def ForkAt (t m : Nat) := ∃ u, Agree m t u ∧ C (t+m+1) ≠ C (u+m+1)

private theorem least {Q : Nat → Prop} {n} (a : Q n) :
    ∃ m, Q m ∧ ∀ j < m, ¬Q j := by
  revert a
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a
    by_cases f : ∃ j < n, Q j
    · obtain ⟨j,h,q⟩ := f
      exact ih _ h q
    exact ⟨n,a,fun j h q => f ⟨j,h,q⟩⟩

def Closed (s k t m : Nat) : Prop :=
  ∀ u v, Agree m t u → Agree k s v → Heard u v → Agree m t v

def Joined (t m : Nat) : Prop :=
  ∀ u v, Agree m t u → Agree m t v →
    Heard u v ∨ ∃ w, Agree m t w ∧ Heard u w ∧ Heard w v

/-- The first available fork singles out the entire component.
Every two members are joined by at most two edges. -/
theorem component {s k t u : Nat} (a : Agree k s t) (b : Agree k s u)
    (h : Heard t u) :
    ∃ m ≥ k, ForkAt t m ∧ Closed s k t m ∧ Joined t m := by
  obtain ⟨j,l,r,d⟩ := fork (trans (symm a) b) h
  obtain ⟨m,⟨e,g⟩,low⟩ := least (Q:=fun n => k ≤ n ∧ ForkAt t n) (n:=j) ⟨l,u,r,d⟩
  refine ⟨m,e,g,?_,?_⟩
  · intro x y ax ay ed
    obtain ⟨i,z,p,f⟩ := fork (trans (symm (shorter ax e)) (trans (symm a) ay)) ed
    by_cases small : i < m
    · have c := ax.1 (i+1) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at c
      exact False.elim (low i small ⟨z,y,trans (shorter ax (by omega)) p,fun q =>
        f (c.symm.trans q)⟩)
    exact trans ax (shorter p (by omega))
  · intro x y ax ay
    by_cases diff : C (x+m+1) ≠ C (y+m+1)
    · exact Or.inl (hears (trans (symm ax) ay) diff)
    obtain ⟨v,av,ne⟩ := g
    have eq : C (x+m+1) = C (y+m+1) := Classical.byContradiction diff
    have alt : ∃ w, Agree m t w ∧ C (x+m+1) ≠ C (w+m+1) := by
      by_cases same : C (x+m+1) = C (t+m+1)
      · exact ⟨v,av,fun z => ne (same.symm.trans z)⟩
      exact ⟨t,refl _ _,same⟩
    obtain ⟨w,aw,n⟩ := alt
    exact Or.inr ⟨w,aw,hears (trans (symm ax) aw) n,
      hears (trans (symm aw) ay) (fun l => n (eq.trans l.symm))⟩

/-- Each fixed visit has only finitely many partners it can hear. -/
def FiniteNeighbours (s k : Nat) :=
  ∀ t, Agree k s t → ∃ N, ∀ u ≥ N, Agree k s u → ¬Heard t u

theorem finiteBlock {s k t u : Nat} (pr : Predictor.Predictor s k)
    (a : Agree k s t) (b : Agree k s u) (h : Heard t u) :
    ∃ m ≥ k, (∃ N, ∀ x, Agree m t x → x < N) ∧ Closed s k t m ∧ Joined t m := by
  obtain ⟨m,l,⟨v,p,q⟩,z,j⟩ := component a b h
  refine ⟨m,l,?_,z,j⟩
  apply Classical.byContradiction
  intro no
  have recur : Rec t m := by
    intro N
    apply Classical.byContradiction
    intro bad
    exact no ⟨N,fun x r => Nat.lt_of_not_ge fun e => bad ⟨x,e,r⟩⟩
  exact q (pr.2 t m l a recur v p).symm

theorem criterion {s k : Nat} :
    Predictor.Predictor s k ↔ Rec s k ∧ FiniteNeighbours s k := by
  constructor
  · intro pr
    refine ⟨pr.1,?_⟩
    intro t a
    by_cases f : ∃ u, Agree k s u ∧ Heard t u
    · obtain ⟨u,b,h⟩ := f
      obtain ⟨m,_,⟨N,bound⟩,z,_⟩ := finiteBlock pr a b h
      exact ⟨N,fun v e c g => Nat.not_lt_of_ge e (bound v (z t v (refl _ _) c g))⟩
    exact ⟨0,fun v _ c g => f ⟨v,c,g⟩⟩
  · rintro ⟨r,fn⟩
    refine ⟨r,?_⟩
    intro t m l a g u h
    obtain ⟨N,p⟩ := fn t a
    obtain ⟨M,q⟩ := fn u (trans a (shorter h l))
    obtain ⟨v,e,f⟩ := g (N+M)
    have b := trans a (shorter f l)
    have x : C (t+m+1) = C (v+m+1) :=
      Classical.byContradiction fun n => p v (by omega) b (hears f n)
    have y : C (u+m+1) = C (v+m+1) :=
      Classical.byContradiction fun n => q v (by omega) b (hears (trans (symm h) f) n)
    exact y.trans x.symm

/-- Two fixed early visits together hear every visit, irrespective
of how late the third launch is. They also hear each other. -/
def Pair (s k a b : Nat) :=
  Agree k s a ∧ Agree k s b ∧ Heard a b ∧
    ∀ t, Agree k s t → Heard a t ∨ Heard b t

theorem direct {s k a b : Nat} (l : Agree k s a) (r : Agree k s b)
    (d : C (a+k+1) ≠ C (b+k+1)) : Pair s k a b := by
  refine ⟨l,r,hears (trans (symm l) r) d,?_⟩
  intro t z
  by_cases same : C (a+k+1) = C (t+k+1)
  · exact Or.inr (hears (trans (symm r) z) (fun e => d (same.trans e.symm)))
  exact Or.inl (hears (trans (symm l) z) same)

/-- One forced mask buys one extra step, even for a third visit
that chooses a different next centre from the two original visits. -/
theorem delayed {s k a b : Nat} (l : Agree k s a) (r : Agree k s b)
    (fixed : ∀ t, Agree k s t → Y (a+k) = Y (t+k))
    (c : C (a+k+1) = C (b+k+1))
    (d : C (a+(k+1)+1) ≠ C (b+(k+1)+1)) : Pair s k a b := by
  have step {t} (z : Agree k s t) (eq : C (a+k+1) = C (t+k+1)) : Agree (k+1) a t := by
    have g := trans (symm l) z
    constructor
    · intro j h
      by_cases e : j=k+1
      · rw [e,← Nat.add_assoc,← Nat.add_assoc]
        exact eq
      exact g.1 _ (by omega)
    · intro j h
      by_cases e : j=k
      · rw [e]
        change (W (a+k) ^^ Y (a+k)) = (W (t+k) ^^ Y (t+k)) at eq
        rw [fixed t z] at eq
        exact (by decide : ∀ x y z : Bool, (x ^^ z) = (y ^^ z) → x=y) _ _ _ eq
      exact g.2 _ (by omega)
  have p := direct (refl (k+1) a) (step r c) d
  refine ⟨l,r,p.2.2.1,?_⟩
  intro t z
  by_cases same : C (a+k+1) = C (t+k+1)
  · exact p.2.2.2 t (step z same)
  exact Or.inl (hears (trans (symm l) z) same)

theorem pairExcludes {s k a b : Nat} (pair : Pair s k a b) :
    ¬Predictor.Predictor s k := by
  intro pr
  have f := (criterion.mp pr).2
  obtain ⟨N,x⟩ := f a pair.1
  obtain ⟨M,y⟩ := f b pair.2.1
  obtain ⟨t,g,h⟩ := pr.1 (N+M)
  exact (pair.2.2.2 t h).elim (x t (by omega) h) (y t (by omega) h)

theorem fixedStar {s k : Nat} (r : Rec s k) (bad : ¬Predictor.Predictor s k) :
    ∃ a m, k ≤ m ∧ Agree k s a ∧ Rec a m ∧
      ∀ N, ∃ t ≥ N, Agree m a t ∧ C (a+m+1) ≠ C (t+m+1) := by
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨r,?_⟩
  intro u m l g h t b
  apply Classical.byContradiction
  intro d
  have many : Rec t m := by
    intro N
    obtain ⟨v,e,f⟩ := h N
    exact ⟨v,e,trans (symm b) f⟩
  by_cases either : ∀ N, ∃ v ≥ N, Agree m u v ∧ C (u+m+1) ≠ C (v+m+1)
  · exact no ⟨u,m,l,g,h,either⟩
  have cut : ∃ N, ∀ v ≥ N, Agree m u v → C (u+m+1) = C (v+m+1) := by
    apply Classical.byContradiction
    intro e
    exact either fun N => Classical.byContradiction fun q =>
      e ⟨N,fun v z a => Classical.byContradiction fun neq => q ⟨v,z,a,neq⟩⟩
  obtain ⟨M,p⟩ := cut
  refine no ⟨t,m,l,trans g (shorter b l),many,?_⟩
  intro N
  obtain ⟨v,z,a⟩ := h (M+N)
  exact ⟨v,by omega,trans (symm b) a,fun x => d (x.trans (p v (by omega) a).symm)⟩

end Ruliology.CellularAutomata.Rule30Branches.Components
