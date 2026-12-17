import Init

/-!
# A single reference with recurrent first departures

Let W t be the infinite western word of row t, nearest bit first. For every
lower bound suppose there is a split at some greater or equal depth,
witnessed by pairs of arbitrarily late rows. The depth can change with the
lower bound. We construct one infinite reference with arbitrarily deep
departures. Each selected depth has witnesses after every cutoff.

At step j an arbitrary finite colour of each row may also be prescribed.
The construction chooses one colour at each step. Departures can be
required to respect as many initial choices as desired. The argument is
noncomputable and does not prescribe the colour at the arrival tick.
-/

namespace SplitForecast.Recurrent

abbrev Word := Nat → Bool

def Prefix (X Y : Word) (n : Nat) : Prop := ∀ j < n, X j = Y j

def Departure (X Y : Word) (n : Nat) : Prop := Prefix X Y n ∧ X n ≠ Y n

def LateSplits (W : Nat → Word) : Prop :=
  ∀ n, ∃ d ≥ n, ∀ T, ∃ a ≥ T, ∃ b ≥ T, Departure (W a) (W b) d

/-- A finite list covers every fixed observation width once enough time has
elapsed. The cutoff can depend on the width but the list cannot. -/
def Small (W : Nat → Word) (P : Nat → Prop) : Prop :=
  ∃ S : List Word, ∀ n, ∃ T, ∀ t ≥ T, P t → ∃ Y ∈ S, Prefix (W t) Y n

variable {W : Nat → Word} {P Q : Nat → Prop}

private theorem finite_bound {α : Type} (S : List α) (f : α → Nat) :
    ∃ n, ∀ a ∈ S, f a ≤ n := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons a S ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (f a) n, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq | h'
    · subst b; exact Nat.le_max_left _ _
    exact Nat.le_trans (h b h') (Nat.le_max_right _ _)

/-- Once the first difference between any two distinct members of a finite
list is visible, no deeper prefix split can occur within that list. -/
private theorem separate (S : List Word) :
    ∃ n, ∀ X ∈ S, ∀ Y ∈ S, Prefix X Y n → X = Y := by
  have h : ∀ X Y : Word, ∃ n, Prefix X Y n → X = Y := by
    intro X Y
    by_cases h : X = Y
    · exact ⟨0,fun _ => h⟩
    obtain ⟨i,hi⟩ : ∃ i, X i ≠ Y i :=
      Classical.byContradiction fun no => h (funext fun i =>
        Classical.byContradiction fun ne => no ⟨i,ne⟩)
    exact ⟨i+1,fun p => False.elim (hi (p i (by omega)))⟩
  have h' : ∀ X, ∃ n, ∀ Y ∈ S, Prefix X Y n → X = Y := by
    intro X
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (h X)
    obtain ⟨n,hn⟩ := finite_bound S f
    exact ⟨n,fun Y hy p => hf Y (fun i hi => p i (Nat.lt_of_lt_of_le hi (hn Y hy)))⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h'
  obtain ⟨n,hn⟩ := finite_bound S f
  exact ⟨n,fun X hx Y hy p => hf X Y hy (fun i hi => p i (Nat.lt_of_lt_of_le hi (hn X hx)))⟩

theorem no_cover (h : LateSplits W) : ¬ Small W (fun _ => True) := by
  rintro ⟨S, cover⟩
  obtain ⟨n, separateAt⟩ := separate S
  obtain ⟨d,hd,fork⟩ := h n
  obtain ⟨T,hT⟩ := cover (d+1)
  obtain ⟨a,ha,b,hb,agree,diff⟩ := fork T
  obtain ⟨X,hX,xa⟩ := hT a ha trivial
  obtain ⟨Y,hY,yb⟩ := hT b hb trivial
  have eq := separateAt X hX Y hY (fun i hi =>
    (xa i (by omega)).symm.trans ((agree i (by omega)).trans (yb i (by omega))))
  subst Y
  exact diff ((xa d (by omega)).trans (yb d (by omega)).symm)

theorem small_union {U : Nat → Prop} (h : ∀ t, U t → P t ∨ Q t)
    (p : Small W P) (q : Small W Q) : Small W U := by
  obtain ⟨S,hs⟩ := p
  obtain ⟨L,hl⟩ := q
  refine ⟨S ++ L,fun n => ?_⟩
  obtain ⟨s,hns⟩ := hs n
  obtain ⟨l,hnl⟩ := hl n
  refine ⟨max s l,fun t ht u => ?_⟩
  rcases h t u with v | v
  · obtain ⟨X,hx,px⟩ := hns t (by omega) v
    exact ⟨X,List.mem_append_left _ hx,px⟩
  obtain ⟨X,hx,px⟩ := hnl t (by omega) v
  exact ⟨X,List.mem_append_right _ hx,px⟩

private theorem finite_colour {α : Type} (f : Nat → α) (S : List α)
    (cover : ∀ t, P t → f t ∈ S) (h : ¬ Small W P) :
    ∃ a, ¬ Small W (fun t => P t ∧ f t = a) := by
  induction S generalizing P with
  | nil =>
    exact False.elim (h ⟨[],fun n => ⟨0,fun t _ p => False.elim (List.not_mem_nil (cover t p))⟩⟩)
  | cons a S ih =>
    by_cases hu : Small W (fun t => P t ∧ f t = a)
    · have hv : ¬ Small W (fun t => P t ∧ f t ∈ S) := by
        intro hv
        apply h
        apply small_union _ hu hv
        intro t p
        rcases List.mem_cons.mp (cover t p) with eq | mem
        · exact Or.inl ⟨p,eq⟩
        exact Or.inr ⟨p,mem⟩
      obtain ⟨b,hb⟩ := ih (fun _ hp => hp.2) hv
      refine ⟨b,fun hh => hb ?_⟩
      obtain ⟨C,m⟩ := hh
      refine ⟨C,fun n => ?_⟩
      obtain ⟨T,l⟩ := m n
      exact ⟨T,fun t ht p => l t ht ⟨p.1.1,p.2⟩⟩
    exact ⟨a,hu⟩

private theorem escape (h : ¬ Small W P) (R : Word) (n : Nat)
    (agrees : ∀ t, P t → Prefix (W t) R n) :
    ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d := by
  refine Classical.byContradiction fun no => ?_
  have close : ∀ m, ∃ T, ∀ t ≥ T, P t → Prefix (W t) R m := by
    intro m
    induction m with
    | zero => exact ⟨0,fun _ _ _ _ hi => by omega⟩
    | succ m ih =>
      by_cases hmn : m < n
      · exact ⟨0,fun t _ p i hi => agrees t p i (by omega)⟩
      obtain ⟨A,ha⟩ := ih
      obtain ⟨B,hb⟩ : ∃ B, ¬ ∃ t ≥ B, P t ∧ Departure (W t) R m :=
        Classical.byContradiction fun bad => no ⟨m,by omega,fun T =>
          Classical.byContradiction fun nt => bad ⟨T,nt⟩⟩
      refine ⟨max A B, fun t ht p j hj => ?_⟩
      by_cases eq : j = m
      · subst j
        exact Classical.byContradiction fun ne => hb ⟨t,by omega,p,ha t (by omega) p,ne⟩
      exact ha t (by omega) p j (by omega)
  apply h
  refine ⟨[R],fun m => ?_⟩
  obtain ⟨T,hT⟩ := close m
  exact ⟨T,fun t ht p => ⟨R,by simp,hT t ht p⟩⟩


/-- A reference R and a sequence of selected colours q. For every n,
some departure depth d ≥ n recurs after every cutoff, among rows having
those first n colours. In particular R itself is approached arbitrarily
late at every finite width. -/
def Branch (W : Nat → Word) (tag : Nat → Nat → Nat) (R : Word) (q : Nat → Nat)
    (P : Nat → Prop := fun _ => True) : Prop :=
  ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d ∧ ∀ j < n, tag j t = q j

theorem branch_of_no_cover (h : ¬ Small W P) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch W tag R q P := by
  classical
  let U := {P : Nat → Prop // ¬ Small W P}
  let value := fun n t => (W t n, tag n t)
  have pick : ∀ n, ∀ p : U, ∃ v, ¬ Small W (fun t => p.val t ∧ value n t = v) := by
    intro n p
    obtain ⟨b,hb⟩ := bounded n
    apply finite_colour (value n)
      (((List.range b).map (fun a => (false,a))) ++ ((List.range b).map (fun a => (true,a)))) _ p.property
    intro t _
    have ht := List.mem_range.mpr (hb t)
    simp only [value,List.mem_append]
    cases W t n with
    | false => exact Or.inl (List.mem_map.mpr ⟨_,ht,rfl⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨_,ht,rfl⟩)
  let v := fun n p => Classical.choose (pick n p)
  let nextU := fun n (p : U) =>
    (⟨fun t => p.val t ∧ value n t = v n p,Classical.choose_spec (pick n p)⟩ : U)
  let chain := Nat.rec (motive := fun _ => U) ⟨P,h⟩ nextU
  let choice := fun n => v n (chain n)
  have same : ∀ n t, (chain n).val t → ∀ j < n, value j t = choice j := by
    intro n
    induction n with
    | zero => intro t _ j hj; omega
    | succ n ih =>
      intro t p j hj
      change (chain n).val t ∧ value n t = choice n at p
      by_cases eq : j = n
      · subst j; exact p.2
      exact ih t p.1 j (by omega)
  have stays : ∀ n t, (chain n).val t → P t := by
    intro n
    induction n with
    | zero => exact fun _ p => p
    | succ n ih => exact fun t p => ih t p.1
  let R : Word := fun n => (choice n).1
  refine ⟨R,fun n => (choice n).2,fun n => ?_⟩
  obtain ⟨d,hd,late⟩ := escape (chain n).property R n
    (fun t p j hj => congrArg Prod.fst (same n t p j hj))
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,p,e⟩ := late T
  exact ⟨t,ht,stays n t p,e,fun j hj => congrArg Prod.snd (same n t p j hj)⟩

theorem recurrent_branch (h : LateSplits W) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch W tag R q :=
  branch_of_no_cover (no_cover h) tag bounded

/-- A late split may occur entirely within one fixed colour, with reference
and colour independent of the requested depth and age cutoff. -/
theorem one_colour (h : LateSplits W) (f : Nat → Nat) {k : Nat} (bound : ∀ t, f t < k) :
    ∃ R c, c < k ∧ ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, f t = c ∧ Departure (W t) R d := by
  obtain ⟨R,q,a⟩ := recurrent_branch h (fun _ => f) (fun _ => ⟨k,bound⟩)
  refine ⟨R,q 0,?_,fun n => ?_⟩
  · obtain ⟨d,_,u⟩ := a 1
    obtain ⟨t,_,_,_,v⟩ := u 0
    rw [← v 0 (by omega)]
    exact bound t
  obtain ⟨d,hd,u⟩ := a (n+1)
  refine ⟨d,by omega,fun T => ?_⟩
  obtain ⟨t,ht,_,p,v⟩ := u T
  exact ⟨t,ht,v 0 (by omega),p⟩

/-- Any binary test on each departure can be fixed along unboundedly
many cofinally witnessed levels. The value is chosen, not prescribed. -/
theorem branch_colour {R : Word} {q : Nat → Nat} {tag : Nat → Nat → Nat}
    (h : Branch W tag R q P) (a : Nat → Nat → Bool) :
    ∃ b, ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d ∧
      (∀ j < n, tag j t = q j) ∧ a d t = b := by
  let seen := fun n d t => P t ∧ Departure (W t) R d ∧ ∀ j < n, tag j t = q j
  let black := fun n => ∃ d ≥ n, ∀ T, ∃ t ≥ T, seen n d t ∧ a d t = true
  by_cases hb : ∃ k, ¬ black k
  · obtain ⟨k,stop⟩ := hb
    refine ⟨false,fun n => ?_⟩
    obtain ⟨d,hd,late⟩ := h (max k n)
    have fail : ∃ B, ¬ ∃ t ≥ B, seen k d t ∧ a d t = true :=
      Classical.byContradiction fun no => stop ⟨d,by omega,fun T =>
        Classical.byContradiction fun bad => no ⟨T,bad⟩⟩
    obtain ⟨B,hB⟩ := fail
    refine ⟨d,by omega,fun T => ?_⟩
    obtain ⟨t,ht,p,m,c⟩ := late (max T B)
    refine ⟨t,by omega,p,m,fun j hj => c j (by omega),?_⟩
    cases v : a d t
    · rfl
    exact False.elim (hB ⟨t,by omega,⟨p,m,fun j hj => c j (by omega)⟩,v⟩)
  refine ⟨true,fun n => ?_⟩
  obtain ⟨d,hd,late⟩ : black n := Classical.byContradiction fun no => hb ⟨n,no⟩
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,⟨p,m,c⟩,v⟩ := late T
  exact ⟨t,ht,p,m,c,v⟩

end SplitForecast.Recurrent
