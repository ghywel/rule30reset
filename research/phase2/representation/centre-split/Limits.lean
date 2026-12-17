import Recurrent

/-!
# A recurrent branch is an accumulation of recurrent words

All limits are spatial. Each finite prefix occurs after every age cutoff,
possibly on a different row for each width. No topology library is needed.
-/
namespace SplitForecast.Recurrent

def Limit (W : Nat → Word) (P : Nat → Prop) (R : Word) : Prop :=
  ∀ n A, ∃ t ≥ A, P t ∧ Prefix (W t) R n

def Often (P : Nat → Prop) := ∀ A, ∃ t ≥ A, P t

variable {W : Nat → Word} {P Q : Nat → Prop} {R : Word} {d : Nat}

theorem limit_of_often (W : Nat → Word) (h : Often P) : ∃ R, Limit W P R := by
  let U := {p : Nat → Prop // Often p}
  have pick (i : Nat) (u : U) : ∃ b : Bool, Often (fun t => u.val t ∧ W t i = b) := by
    by_cases hit : Often (fun t => u.val t ∧ W t i = true)
    · exact ⟨true,hit⟩
    unfold Often at hit
    obtain ⟨B,hb⟩ := Classical.not_forall.mp hit
    refine ⟨false,fun A => ?_⟩
    obtain ⟨t,ht,p⟩ := u.property (max A B)
    exact ⟨t,by omega,p,Bool.eq_false_iff.mpr (fun e => hb ⟨t,by omega,p,e⟩)⟩
  let b := fun i u => Classical.choose (pick i u)
  let step := fun i (u : U) =>
    (⟨fun t => u.val t ∧ W t i = b i u, Classical.choose_spec (pick i u)⟩ : U)
  let chain := Nat.rec (motive := fun _ => U) ⟨P,h⟩ step
  let r : Word := fun i => b i (chain i)
  have pre (n t : Nat) : (chain n).val t → P t ∧ Prefix (W t) r n := by
    induction n with
    | zero => exact fun p => ⟨p,fun i hi => by omega⟩
    | succ n ih =>
      intro p
      change (chain n).val t ∧ W t n = r n at p
      obtain ⟨a,v⟩ := ih p.1
      refine ⟨a,fun i hi => ?_⟩
      by_cases e : i=n
      · exact e ▸ p.2
      exact v i (by omega)
  refine ⟨r,fun n A => ?_⟩
  obtain ⟨t,ht,u⟩ := (chain n).property A
  exact ⟨t,ht,pre n t u⟩

theorem small_iff_finite_limits :
    Small W P ↔ ∃ S : List Word, ∀ R, Limit W P R → R ∈ S := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S,fun R l => ?_⟩
    obtain ⟨n,sep⟩ := separate (R::S)
    obtain ⟨A,u⟩ := h n
    obtain ⟨t,ht,p,w⟩ := l n A
    obtain ⟨Y,y,v⟩ := u t ht p
    have eq := sep R (by simp) Y (by simp [y]) (fun j hj => (w j hj).symm.trans (v j hj))
    rwa [eq]
  rintro ⟨S,h⟩
  refine ⟨S,fun n => ?_⟩
  apply Classical.byContradiction
  intro fail
  have late : Often (fun t => P t ∧ ¬ ∃ Y ∈ S, Prefix (W t) Y n) := by
    intro A
    apply Classical.byContradiction
    intro none
    exact fail ⟨A,fun t ht p => Classical.byContradiction fun f => none ⟨t,ht,p,f⟩⟩
  obtain ⟨Y,l⟩ := limit_of_often W late
  have lim : Limit W P Y := by
    intro m A
    obtain ⟨t,ht,⟨p,_⟩,w⟩ := l m A
    exact ⟨t,ht,p,w⟩
  obtain ⟨_,_,⟨_,out⟩,w⟩ := l n 0
  exact out ⟨Y,h Y lim,w⟩

/-- An actual recurring first difference can be completed to an entire
second limit word. This does not require the reference itself to recur. -/
theorem sibling_iff :
    Often (fun t => P t ∧ Departure (W t) R d) ↔
      ∃ S, Limit W P S ∧ Departure S R d := by
  constructor
  · intro h
    obtain ⟨S,l⟩ := limit_of_often W h
    obtain ⟨t,_,⟨_,v⟩,p⟩ := l (d+1) 0
    refine ⟨S,?_,fun j hj => (p j (by omega)).symm.trans (v.1 j hj),
      fun eq => v.2 ((p d (by omega)).trans eq)⟩
    intro n A
    obtain ⟨u,hu,⟨q,_⟩,a⟩ := l n A
    exact ⟨u,hu,q,a⟩
  rintro ⟨S,l,v⟩ A
  obtain ⟨u,hu,q,a⟩ := l (d+1) A
  exact ⟨u,hu,q,fun j hj => (a j (by omega)).trans (v.1 j hj),
    fun eq => v.2 ((a d (by omega)).symm.trans eq)⟩

/-- The qualification on tags matters. Here they carry no information. -/
theorem branch_iff_limits :
    Branch W (fun _ _ => 0) R (fun _ => 0) P ↔
      ∀ n, ∃ d ≥ n, ∃ S, Limit W P S ∧ Departure S R d := by
  constructor
  · intro h n
    obtain ⟨d,hd,a⟩ := h n
    refine ⟨d,hd,sibling_iff.mp (fun A => ?_)⟩
    obtain ⟨t,ht,p,b,_⟩ := a A
    exact ⟨t,ht,p,b⟩
  intro h n
  obtain ⟨d,hd,a⟩ := h n
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,p,b⟩ := sibling_iff.mpr a A
  exact ⟨t,ht,p,b,fun _ _ => rfl⟩

theorem splits_of_no_cover (h : ¬ Small W (fun _ => True)) : LateSplits W := by
  obtain ⟨R,_,v⟩ := branch_of_no_cover h (fun _ _ => 0) (fun _ => ⟨1,fun _ => by decide⟩)
  intro n
  obtain ⟨d,hd,l⟩ := v n
  obtain ⟨e,he,q⟩ := v (d+1)
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,_,p,_⟩ := l A
  obtain ⟨u,hu,_,b,_⟩ := q A
  exact ⟨t,ht,u,hu,fun j hj => (p.1 j hj).trans (b.1 j (by omega)).symm,
    fun eq => p.2 (eq.trans (b.1 d (by omega)))⟩

end SplitForecast.Recurrent
