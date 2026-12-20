module
public import Components
/-!
# One coherent infinite family in a region without a predictor

Each stage selects one actual dissenting visit, and retains a longer
recurrent cylinder whose every member hears that visit at the same
contact offset. The dissenting visit itself need not recur.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Growing
open Payment Predictor Components

/-- Thin an infinite set by one bit. -/
private theorem pick {P : Nat → Prop} (f : Nat → Bool) (h : ∀ n, ∃ t ≥ n, P t) :
    ∃ b, ∀ n, ∃ t ≥ n, P t ∧ f t = b := by
  by_cases g : ∀ n, ∃ t ≥ n, P t ∧ f t = true
  · exact ⟨true,g⟩
  have cut : ∃ n, ∀ t ≥ n, P t → f t = false := by
    apply Classical.byContradiction
    intro bad
    apply g
    intro n
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨n,?_⟩
    intro t l a
    cases e : f t with
    | true => exact False.elim (no ⟨t,l,a,e⟩)
    | false => rfl
  obtain ⟨N,c⟩ := cut
  refine ⟨false,?_⟩
  intro n
  obtain ⟨t,l,a⟩ := h (n+N)
  exact ⟨t,by omega,a,c t (by omega) a⟩

def Inside (s k : Nat) := ∀ v m, k ≤ m → Agree k s v → ¬ Predictor.Predictor v m

theorem takeStep {s k : Nat} (r : Rec s k) (bad : ¬ Predictor.Predictor s k) :
    ∃ a m v, k ≤ m ∧ Agree k s a ∧ Agree m a v ∧ Rec v (m+1) ∧
      C (a+m+1) ≠ C (v+m+1) := by
  obtain ⟨a,m,l,g,_,u⟩ := fixedStar r bad
  obtain ⟨b,h⟩ := pick (P:=fun t => Agree m a t ∧ C (a+m+1) ≠ C (t+m+1))
    (fun t => W (t+m)) u
  obtain ⟨v,_,⟨av,ne⟩,x⟩ := h 0
  refine ⟨a,m,v,l,g,av,?_,ne⟩
  intro n
  obtain ⟨t,tN,⟨at',e⟩,y⟩ := h n
  have z := Components.trans (Components.symm av) at'
  refine ⟨t,tN,?_,?_⟩
  · intro j jL
    by_cases endBit : j = m+1
    · rw [endBit,← Nat.add_assoc,← Nat.add_assoc]
      exact (by decide : ∀ i q p : Bool, i ≠ q → i ≠ p → q = p) _ _ _ ne e
    exact z.1 j (by omega)
  · intro j jL
    by_cases endBit : j = m
    · rw [endBit,x,y]
    exact z.2 j (by omega)

structure Pool (s k : Nat) where
  start : Nat
  length : Nat
  large : k ≤ length
  extendsRoot : Agree k s start
  frequent : Rec start length

structure Step {s k : Nat} (x : Pool s k) where
  anchor : Nat
  contact : Nat
  late : x.length ≤ contact
  visit : Agree x.length x.start anchor
  child : Pool s k
  increase : child.length = contact+1
  shared : Agree contact anchor child.start
  change : C (anchor+contact+1) ≠ C (child.start+contact+1)

private theorem advance {s k : Nat} (bad : Inside s k) (x : Pool s k) : Nonempty (Step x) := by
  obtain ⟨a,m,v,l,g,shared,recV,d⟩ := takeStep x.frequent
    (bad x.start x.length x.large x.extendsRoot)
  have z := Components.trans x.extendsRoot (shorter g x.large)
  have b := Nat.le_trans x.large l
  exact ⟨⟨a,m,l,g,⟨v,m+1,by omega,Components.trans z (shorter shared b),recV⟩,rfl,shared,d⟩⟩

/-- An entire infinite family. Comparisons with later members all first
differ at the same centre offset (one tick beyond the contact). -/
theorem infinite {s k : Nat} (r : Rec s k) (bad : Inside s k) :
    ∃ a m : Nat → Nat, ∀ i, k ≤ m i ∧ Agree k s (a i) ∧
      ∀ j, i < j → m i < m j ∧ Agree (m i) (a i) (a j) ∧
        C (a i+m i+1) ≠ C (a j+m i+1) ∧ Heard (a i) (a j) := by
  let step (x : Pool s k) := Classical.choice (advance bad x)
  let x : Nat → Pool s k := Nat.rec ⟨s,k,Nat.le_refl _,Components.refl _ _,r⟩
    (fun _ q => (step q).child)
  let y (i : Nat) := step (x i)
  have nxt (i : Nat) : x (i+1) = (y i).child := rfl
  have link (i : Nat) :
      (x i).length < (x (i+1)).length ∧
      Agree (x i).length (x i).start (x (i+1)).start := by
    rw [nxt,(y i).increase]
    exact ⟨Nat.lt_succ_of_le (y i).late,Components.trans (y i).visit
      (shorter (y i).shared (y i).late)⟩
  have nested (i j : Nat) (l : i ≤ j) :
      (x i).length ≤ (x j).length ∧ Agree (x i).length (x i).start (x j).start := by
    induction j with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact ⟨Nat.le_refl _,Components.refl _ _⟩
    | succ j ih =>
      by_cases eq : i = j+1
      · subst i
        exact ⟨Nat.le_refl _,Components.refl _ _⟩
      have b := ih (by omega)
      exact ⟨Nat.le_trans b.1 (Nat.le_of_lt (link j).1),
        Components.trans b.2 (shorter (link j).2 b.1)⟩
  refine ⟨fun i => (y i).anchor,fun i => (y i).contact,?_⟩
  intro i
  refine ⟨Nat.le_trans (x i).large (y i).late,
    Components.trans (x i).extendsRoot (shorter (y i).visit (x i).large),?_⟩
  intro j lt
  have z := nested (i+1) j lt
  rw [nxt,(y i).increase] at z
  have w := Components.trans z.2 (shorter (y j).visit z.1)
  have ab := Components.trans (y i).shared (shorter w (Nat.le_succ _))
  have e := w.1 _ (Nat.le_refl _)
  rw [← Nat.add_assoc,← Nat.add_assoc] at e
  have d : C ((y i).anchor+(y i).contact+1) ≠ C ((y j).anchor+(y i).contact+1) :=
    fun q => (y i).change (q.trans e.symm)
  exact ⟨Nat.le_trans z.1 (y j).late,ab,d,hears ab d⟩

end Ruliology.CellularAutomata.Rule30Branches.Growing
