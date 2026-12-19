module
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# What can be heard at the centre?

Compare actual dates with an equally long centre past, optionally
requiring that the past western readings match too. The face is
(current centre, west, effective east). Its last two bits compute
the next centre. Only the optional, stronger test requires matching
western history. No period of the centre is prescribed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches
open Rule30Jen Rule30MaskedJen

abbrev C (v : Nat) := cell v 0
abbrev W (v : Nat) := cell v (-1)
abbrev Y := orCol 0
abbrev Face := Bool × Bool × Bool
def face (v : Nat) : Face := (C v, W v, Y v)
def out (r : Face) : Bool := r.2.1 ^^ r.2.2

theorem output (t : Nat) : out (face t) = C (t+1) := rfl

def Past (joint : Bool) (n v w : Nat) : Prop :=
  n ≤ v ∧ n ≤ w ∧ (∀ j ≤ n, C (v-j) = C (w-j)) ∧
    (joint = true → ∀ j, 0 < j → j ≤ n → W (v-j) = W (w-j))

def Often (joint : Bool) (P : Nat → Nat → Prop) : Prop :=
  ∀ n p N : Nat, 0 < p → ∃ v w, N+n ≤ v ∧ v < w ∧ v%p = w%p ∧
    Past joint n v w ∧ P v w

def Survives (joint : Bool) (r s : Face) : Prop :=
  Often joint (fun v w => face v = r ∧ face w = s)

private theorem shrink {joint : Bool} {m n v w : Nat} (h : Past joint n v w)
    (le : m ≤ n) : Past joint m v w :=
  ⟨by have := h.1; omega,by have := h.2.1; omega,
   fun j k => h.2.2.1 j (by omega),
   fun a j b k => h.2.2.2 a j b (by omega)⟩

private theorem fixBit {joint : Bool} {P : Nat → Nat → Prop} (h : Often joint P)
    (f : Nat → Nat → Bool) : ∃ b, Often joint (fun v w => P v w ∧ f v w = b) := by
  by_cases ok : Often joint (fun v w => P v w ∧ f v w = false)
  · exact ⟨false,ok⟩
  have avoid : ∃ n p N : Nat, 0 < p ∧
      ∀ v w, N+n ≤ v → v < w → v%p = w%p → Past joint n v w → P v w → f v w ≠ false := by
    apply Classical.byContradiction
    intro no
    apply ok
    intro n p N hp
    apply Classical.byContradiction
    intro bad
    exact no ⟨n,p,N,hp,fun v w a b c d e g => bad ⟨v,w,a,b,c,d,e,g⟩⟩
  obtain ⟨m,q,T,hq,a⟩ := avoid
  refine ⟨true,?_⟩
  intro n p N hp
  obtain ⟨v,w,t,b,c,d,e⟩ := h (m+n) (p*q) (T+N) (Nat.mul_pos hp hq)
  have both (k : Nat) (dv : k ∣ p*q) : v%k = w%k := by
    have g := congrArg (· % k) c
    simpa only [Nat.mod_mod_of_dvd _ dv] using g
  have ne := a v w (by omega) b (both q (Nat.dvd_mul_left _ _)) (shrink d (by omega)) e
  exact ⟨v,w,by omega,b,both p (Nat.dvd_mul_right _ _),shrink d (by omega),e,
    by cases z : f v w <;> simp_all⟩

/-- The same literal local inputs work across every suffix length, phase test and cutoff. -/
theorem fixedFaces {joint : Bool} {A : Face → Face → Prop}
    (h : Often joint (fun v w => A (face v) (face w))) :
    ∃ r s, A r s ∧ Survives joint r s := by
  obtain ⟨c,h⟩ := fixBit h (fun v _ => C v)
  obtain ⟨x,h⟩ := fixBit h (fun v _ => W v)
  obtain ⟨y,h⟩ := fixBit h (fun v _ => Y v)
  obtain ⟨b,h⟩ := fixBit h (fun _ w => C w)
  obtain ⟨z,h⟩ := fixBit h (fun _ w => W w)
  obtain ⟨a,h⟩ := fixBit h (fun _ w => Y w)
  refine ⟨(c,x,y),(b,z,a),?_,?_⟩
  · obtain ⟨v,w,_,_,_,_,⟨⟨⟨⟨⟨⟨g,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩⟩ := h 0 1 0 (by decide)
    exact g
  · intro n p N hp
    obtain ⟨v,w,t,l,e,k,⟨⟨⟨⟨⟨⟨_,g⟩,i⟩,j⟩,r⟩,s⟩,u⟩⟩ := h n p N hp
    exact ⟨v,w,t,l,e,k,by simp only [face,g,i,j],by simp only [face,r,s,u]⟩

private def start (n t : Nat) : List Bool :=
  ((List.range (n+1)).map fun i => C (t+i)) ++ ((List.range n).map fun i => W (t+i))

private theorem collision (n p N : Nat) (hp : 0 < p) :
    ∃ t u, N ≤ t ∧ t < u ∧ u ≤ N + 2^(n+1+n)*p ∧ t%p = u%p ∧
    (∀ i ≤ n, C (t+i) = C (u+i)) ∧ (∀ i < n, W (t+i) = W (u+i)) := by
  obtain ⟨a,b,h,g,e⟩ := pigeonhole (n+1+n) (fun j => start n (N+j*p))
    (by intro j; simp [start])
  have parts := (List.append_inj e (by simp))
  refine ⟨N+a*p,N+b*p,by omega,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hp) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right p g) _,by simp,?_,?_⟩
  · intro i k
    have u := congrArg (fun l => l[i]?) parts.1
    simpa [List.getElem?_eq_getElem,show i < n+1 by omega] using u
  · intro i k
    have u := congrArg (fun l => l[i]?) parts.2
    simpa [List.getElem?_eq_getElem,k] using u

private theorem pastAt {joint : Bool} {t u n i : Nat} (late : n ≤ i)
    (c : ∀ j ≤ i, C (t+j) = C (u+j))
    (w : joint = true → ∀ j < i, W (t+j) = W (u+j)) :
    Past joint n (t+i) (u+i) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j k
    rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
    exact c _ (by omega)
  · intro a j b k
    rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
    exact w a _ (by omega)

theorem phase {t u p : Nat} (e : t%p = u%p) (i : Nat) : (t+i)%p=(u+i)%p := by
  rw [Nat.add_mod t,Nat.add_mod u,e]


theorem pastTrans {joint : Bool} {n a b c : Nat}
    (e : Past joint n a b) (f : Past joint n b c) : Past joint n a c :=
  ⟨e.1,f.2.1,fun i h => (e.2.2.1 i h).trans (f.2.2.1 i h),
   fun z i j h => (e.2.2.2 z i j h).trans (f.2.2.2 z i j h)⟩

private theorem faceEq {x y : Nat} (c : C x = C y)
    (w : W x = W y) (d : C (x+1) = C (y+1)) : face x = face y := by
  have e : Y x = Y y := by
    change (W x ^^ Y x) = (W y ^^ Y y) at d
    rw [w] at d
    exact (by decide : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c) _ _ _ d
  simp only [face,c,w,e]

/-- Every late pair of matching contexts contains a branching context in the
half-open return interval itself. Rewind the earlier split by the return length. -/
theorem anchor {n p t u : Nat} (lt : t < u) (d : t%p=u%p)
    (c : ∀ i ≤ n, C (t+i) = C (u+i)) (x : ∀ i < n, W (t+i) = W (u+i)) :
    ∃ v w, t+n ≤ v ∧ v < u+n ∧ u+n ≤ w ∧ w < 2*u ∧
      v%p=w%p ∧ Past true n v w ∧ face v ≠ face w := by
  apply Classical.byContradiction
  intro no
  have go (i : Nat) (hi : i ≤ u) :
      (∀ j ≤ i, C (t+j) = C (u+j)) ∧ (∀ j < i, W (t+j) = W (u+j)) := by
    induction i with
    | zero => exact ⟨fun j h => c j (by omega),fun _ h => by omega⟩
    | succ i ih =>
      obtain ⟨f,g⟩ := ih (by omega)
      by_cases h : i < n
      · exact ⟨fun j k => c j (by omega),fun j k => x j (by omega)⟩
      have back (j : Nat) (lo : n ≤ j) (le : j ≤ i) :
          ∃ v, t+n ≤ v ∧ v < u+n ∧ v%p=(t+j)%p ∧ Past true n v (t+j) ∧
            face v = face (t+j) := by
        induction j using Nat.strongRecOn with
        | ind j ih =>
          by_cases b : t+j < u+n
          · exact ⟨t+j,by omega,b,rfl,⟨by omega,by omega,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,rfl⟩
          let k := t+j-u
          have kn : n ≤ k := by unfold k; omega
          have kj : k < j := by unfold k; omega
          have z : t+j=u+k := by unfold k; omega
          obtain ⟨v,a,b,r,s,e⟩ := ih k kj kn (by omega)
          rw [z]
          refine ⟨v,a,b,r.trans (phase d k),pastTrans s
            (pastAt kn (fun q hq => f q (by omega)) (fun _ q hq => g q (by omega))),
            e.trans (faceEq (f k (by omega)) (g k (by omega)) ?_)⟩
          rw [Nat.add_assoc,Nat.add_assoc]
          exact f _ (by omega)
      obtain ⟨v,a,b,r,s,e⟩ := back i (by omega) (by omega)
      have ne : face v = face (u+i) := Classical.byContradiction fun bad =>
        no ⟨v,u+i,a,b,by omega,by omega,r.trans (phase d i),
          pastTrans s (pastAt (by omega) f (fun _ => g)),bad⟩
      have m := e.symm.trans ne
      constructor
      · intro j k
        by_cases z : j=i+1
        · rw [z,← Nat.add_assoc,← Nat.add_assoc,← output,← output,m]
        exact f j (by omega)
      · intro j k
        by_cases z : j=i
        · rw [z]
          exact congrArg (fun s : Face => s.2.1) m
        exact g j (by omega)
  obtain ⟨f,g⟩ := go u (by omega)
  apply window_jen lt f
  intro i hi
  have z := f (i+1) hi
  rw [← Nat.add_assoc,← Nat.add_assoc] at z
  exact congrArg (fun s : Face => s.2.2) (faceEq (f i (by omega)) (g i hi) z)

/-- An actual branch in every interval, with a deadline for its other occurrence. -/
theorem finiteFork (n p N : Nat) (hp : 0 < p) :
    ∃ v w, N+n ≤ v ∧ v < N+n+2^(n+1+n)*p ∧ v < w ∧
      w < 2*(N+2^(n+1+n)*p) ∧ v%p=w%p ∧ Past true n v w ∧ face v ≠ face w := by
  obtain ⟨t,u,a,b,l,d,c,x⟩ := collision n p N hp
  obtain ⟨v,w,r,s,i,j,e,h,g⟩ := anchor b d c x
  exact ⟨v,w,by omega,by omega,by omega,by omega,e,h,g⟩

/-- A fixed changing input pair exists with no hypothesis on the centre. -/
theorem unconditional : ∃ r s, r ≠ s ∧ Survives true r s := by
  apply fixedFaces
  intro n p N hp
  obtain ⟨v,w,t,_,h,_,d,b,e⟩ := finiteFork n p N hp
  exact ⟨v,w,t,h,d,b,e⟩

/-- Aperiodicity requires a change in what emerges at the centre.
With only the centre past constrained this condition is also sufficient. -/
theorem visible (h : ¬EventuallyPeriodic C) :
    ∃ r s, out r ≠ out s ∧ Survives false r s := by
  apply fixedFaces
  intro n p N hp
  obtain ⟨t,u,a,b,_,d,c,_⟩ := collision n p N hp
  apply Classical.byContradiction
  intro no
  have go (i : Nat) : ∀ j ≤ i, C (t+j) = C (u+j) := by
    induction i with
    | zero => exact fun _ k => c _ (by omega)
    | succ i ih =>
      intro j k
      by_cases z : j ≤ i
      · exact ih j z
      by_cases late : i < n
      · exact c _ (by omega)
      rw [show j=i+1 by omega,← Nat.add_assoc,← Nat.add_assoc,← output,← output]
      exact Classical.byContradiction fun ne =>
        no ⟨t+i,u+i,by omega,by omega,phase d i,
          pastAt (by omega) ih (by simp),ne⟩
  apply h
  refine ⟨t,u-t,by omega,?_⟩
  intro v hv
  have e := go (v-t) (v-t) (by omega)
  rw [show v+(u-t)=u+(v-t) by omega, ← e, Nat.add_sub_of_le hv]

/-- This version explicitly uses neither clocks nor cutoffs, even as tests.
A single occurrence at each length suffices. -/
theorem clockFree :
    (¬EventuallyPeriodic C) ↔
      ∀ n, ∃ v w, v < w ∧ Past false n v w ∧ C (v+1) ≠ C (w+1) := by
  constructor
  · intro h n
    obtain ⟨r,s,d,g⟩ := visible h
    obtain ⟨v,w,_,l,_,k,rfl,rfl⟩ := g n 1 0 (by decide)
    exact ⟨v,w,l,k,d⟩
  · rintro a ⟨T,P,hp,e⟩
    obtain ⟨v,w,_,⟨i,j,k,_⟩,bad⟩ := a (T+P)
    apply bad
    have s := k (P-1) (by omega)
    rw [show v+1=v-(P-1)+P by omega,show w+1=w-(P-1)+P by omega,
      e _ (by omega),e _ (by omega),s]

theorem exactPair :
    (¬EventuallyPeriodic C) ↔ ∃ r s, out r ≠ out s ∧ Survives false r s := by
  refine ⟨visible,?_⟩
  rintro ⟨r,s,d,g⟩
  apply clockFree.mpr
  intro n
  obtain ⟨v,w,_,l,_,k,rfl,rfl⟩ := g n 1 0 (by decide)
  exact ⟨v,w,l,k,d⟩

/-- The only kind a repeating centre permits at unbounded scales has both inputs
reversed on white. Always use the masked east when the centre is black. -/
theorem alternatives {joint : Bool} {r s : Face}
    (h : Survives joint r s) (diff : r ≠ s) :
    (r.2.1 ≠ s.2.1 ∧ r.2.2 = s.2.2 ∧ out r ≠ out s) ∨
    (r.2.1 = s.2.1 ∧ r.2.2 ≠ s.2.2 ∧ out r ≠ out s) ∨
    (r.1 = false ∧ r.2.1 ≠ s.2.1 ∧ r.2.2 ≠ s.2.2 ∧ out r = out s) := by
  obtain ⟨v,w,_,_,_,k,rfl,rfl⟩ := h 0 1 0 (by decide)
  have common := k.2.2.1 0 (by decide)
  simp only [Nat.sub_zero] at common
  unfold face at diff ⊢
  rw [common] at diff ⊢
  have y : C w = true → Y v = true ∧ Y w = true := by
    intro z
    change (C v || cell v 1) = true ∧ (C w || cell w 1) = true
    simp [common,z]
  clear common
  generalize C w = a, W v = b, Y v = c, W w = d, Y w = e at *
  revert y diff
  revert a b c d e
  decide

end Ruliology.CellularAutomata.Rule30Branches
