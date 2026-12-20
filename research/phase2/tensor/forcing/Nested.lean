module
public import Branches
/-!
# Select one real launch with an unlimited supply of later partners

The allowed set of dates can be any unbounded subset. After the selection
the remaining set is again unbounded and can be used as the next input.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Nested
open Rule30MaskedJen

def Many (A : Nat → Prop) : Prop := ∀ n, ∃ t ≥ n, A t

private theorem thin {A : Nat → Prop} (h : Many A) (f : Nat → Nat) (k : Nat)
    (bound : ∀ t, A t → f t < k) : ∃ j, Many (fun t => A t ∧ f t = j) := by
  induction k generalizing A with
  | zero =>
    obtain ⟨t,_,u⟩ := h 0
    exact False.elim (Nat.not_lt_zero _ (bound t u))
  | succ k ih =>
    by_cases g : Many (fun t => A t ∧ f t = k)
    · exact ⟨k,g⟩
    have many : Many (fun t => A t ∧ f t < k) := by
      intro n
      apply Classical.byContradiction
      intro no
      apply g
      intro m
      obtain ⟨t,a,b⟩ := h (m+n)
      have := bound t b
      have e : ¬ f t < k := fun l => no ⟨t,by omega,b,l⟩
      exact ⟨t,by omega,b,by omega⟩
    obtain ⟨j,r⟩ := ih many (fun _ a => a.2)
    refine ⟨j,?_⟩
    intro n
    obtain ⟨t,a,b,e⟩ := r n
    exact ⟨t,a,b.1,e⟩

private theorem agree {A : Nat → Prop} (h : Many A) (n : Nat) :
    ∃ B : Nat → Prop, Many B ∧ (∀ t, B t → A t) ∧
      ∀ t u, B t → B u → ∀ i < n, face (t+i) = face (u+i) := by
  induction n with
  | zero => exact ⟨A,h,fun _ a => a,fun _ _ _ _ _ a => False.elim (Nat.not_lt_zero _ a)⟩
  | succ n ih =>
    obtain ⟨B,b,sub,old⟩ := ih
    let f : Face → Nat := fun x => 4*x.1.toNat+2*x.2.1.toNat+x.2.2.toNat
    have cap : ∀ x, f x < 8 := by
      rintro ⟨a,b,c⟩
      cases a <;> cases b <;> cases c <;> decide
    have inj : ∀ x y, f x = f y → x = y := by
      rintro ⟨a,b,c⟩ ⟨d,e,g⟩
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide
    obtain ⟨j,g⟩ := thin b (fun t => f (face (t+n))) 8 (fun _ _ => cap _)
    refine ⟨_,g,fun _ a => sub _ a.1,?_⟩
    intro t u x y i l
    by_cases eq : i=n
    · subst i
      exact inj _ _ (x.2.trans y.2.symm)
    exact old t u x.1 y.1 i (by omega)

def Split (t u i : Nat) :=
  C (t+i) = C (u+i) ∧ (∀ j < i, face (t+j) = face (u+j)) ∧
    face (t+i) ≠ face (u+i)

private theorem differ {a b : Nat} (l : a < b) :
    ∃ i ≤ b, face (a+i) ≠ face (b+i) := by
  apply Classical.byContradiction
  intro no
  have g (i) (x : i ≤ b) : face (a+i) = face (b+i) :=
    Classical.byContradiction fun ne => no ⟨i,x,ne⟩
  exact window_jen l (fun i x => congrArg Prod.fst (g i x))
    (fun i x => congrArg (fun z : Face => z.2.2) (g i (by omega)))

/-- One launch, one depth, one opponent face, arbitrarily many later
opponents matching the entire preceding joint word and the chosen phase. -/
theorem select {A : Nat → Prop} (h : Many A) (n p N : Nat) (hp : 0 < p) :
    ∃ t ≥ N, A t ∧ ∃ i ≥ n, ∃ B : Nat → Prop, Many B ∧
      (∀ u, B u → A u ∧ t < u ∧ t%p=u%p ∧ Split t u i) ∧
      (∀ u v, B u → B v → face (u+i) = face (v+i)) := by
  obtain ⟨r,g⟩ := thin h (fun t => t%p) p (fun t _ => Nat.mod_lt _ hp)
  obtain ⟨D,d,sub,common⟩ := agree g (n+1)
  obtain ⟨a,an,x⟩ := d N
  obtain ⟨b,ab,y⟩ := d (a+1)
  obtain ⟨k,kb,ne⟩ := differ ab
  obtain ⟨F,f,inside,same⟩ := agree d (b+1)
  obtain ⟨u,_,z⟩ := f (b+1)
  have pick : ∃ t ≥ N, D t ∧ ∃ j ≤ b, face (t+j) ≠ face (u+j) := by
    by_cases w : face (a+k) = face (u+k)
    · exact ⟨b,by omega,y,k,kb,fun e => ne (w.trans e.symm)⟩
    exact ⟨a,an,x,k,kb,w⟩
  obtain ⟨t,lo,q,j,le,neq⟩ := pick
  have first : ∃ i ≤ b, face (t+i) ≠ face (u+i) ∧ ∀ v < i, face (t+v) = face (u+v) := by
    revert le neq
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro e m
      by_cases w : ∃ v < j, face (t+v) ≠ face (u+v)
      · obtain ⟨v,l,o⟩ := w
        exact ih v l (by omega) o
      exact ⟨j,e,m,fun v l => Classical.byContradiction fun ne => w ⟨v,l,ne⟩⟩
  obtain ⟨i,iB,bad,earlier⟩ := first
  have large : n+1 ≤ i := Nat.le_of_not_gt fun l => bad (common t u q (inside u z) i l)
  have tail : Many (fun v => F v ∧ t < v) := by
    intro s
    obtain ⟨v,L,V⟩ := f (s+t+1)
    exact ⟨v,by omega,V,by omega⟩
  refine ⟨t,lo,(sub t q).1,i,by omega,_,tail,?_,?_⟩
  · rintro v ⟨V,l⟩
    have e := sub v (inside v V)
    have before (j) (jL : j < i) := (earlier j jL).trans (same u v z V j (by omega))
    have eq := congrArg out (before (i-1) (by omega))
    rw [output,output, Nat.add_assoc, Nat.add_assoc, Nat.sub_add_cancel (by omega)] at eq
    exact ⟨e.1,l,(sub t q).2.trans e.2.symm,eq,before,fun m =>
      bad (m.trans (same v u V z i (by omega)))⟩
  · exact fun v w l r => same v w l.1 r.1 i (by omega)

end Ruliology.CellularAutomata.Rule30Branches.Nested
