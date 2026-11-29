import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! A horizontal black pair locates a black repeat on its preceding row.
The conclusions apply at translated observation sites. -/
namespace PhaseTwo.BlackRepeats

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- A black restart at `j` breaks on its first update. -/
def RepeatAt (x : Int → Bool) (j : Int) (t : Nat) : Prop :=
  evol x t j = true ∧ evol x (t+1) j = true

/-- The first black among the three sites is already a one-tick failure. -/
theorem first_black_repeats {x : Int → Bool} {i : Int} {t : Nat}
    (left : evol x (t+1) i = true) (right : evol x (t+1) (i+1) = true) :
    ∃ k : Fin 3, (∀ n : Nat, n < k.val → evol x t (i+n) = false) ∧
      RepeatAt x (i+k.val) t := by
  cases b : evol x t i with
  | true => exact ⟨0, by simp, by simpa [RepeatAt] using And.intro b left⟩
  | false =>
    cases c : evol x t (i+1) with
    | true =>
      exact ⟨1, fun n hn => by
        have : n=0 := by change n<1 at hn; omega
        subst n; simpa using b, by simpa [RepeatAt] using And.intro c right⟩
    | false =>
      have ruleRight := right
      change rule (evol x t (i+1-1)) (evol x t (i+1)) (evol x t (i+1+1)) = true at ruleRight
      have d : evol x t (i+2) = true := by
        simpa [rule,show i+1-1=i by omega,show i+1+1=i+2 by omega,b,c] using ruleRight
      refine ⟨2, fun n hn => ?_, ?_⟩
      · have : n=0 ∨ n=1 := by change n<2 at hn; omega
        rcases this with rfl|rfl
        · simpa using b
        · simpa using c
      · change evol x t (i+2)=true ∧
          rule (evol x t (i+2-1)) (evol x t (i+2)) (evol x t (i+2+1))=true
        exact ⟨d, by simp [rule,show i+2-1=i+1 by omega,c,d]⟩

/-- Position of the first black among three sites known to contain one. -/
def source (first second : Bool) : Fin 3 :=
  if first then 0 else if second then 1 else 2

private theorem unique_in_cone : ∀ a b c d e : Bool,
    rule a b c=true → rule b c d=true →
    ((b=true ∧ rule a b c=true) ↔ (0 : Fin 3) = source b c) ∧
    ((c=true ∧ rule b c d=true) ↔ (1 : Fin 3) = source b c) ∧
    ((d=true ∧ rule c d e=true) ↔ (2 : Fin 3) = source b c) := by decide

/-- Exactly one of the three sites repeats black on the step producing
the horizontal pair. The two western bits determine which one. -/
theorem repeat_iff_source {x : Int → Bool} {i : Int} {t : Nat}
    (left : evol x (t+1) i = true) (right : evol x (t+1) (i+1) = true) (k : Fin 3) :
    RepeatAt x (i+k.val) t ↔ k = source (evol x t i) (evol x t (i+1)) := by
  let u := evol x t
  have L : rule (u (i-1)) (u i) (u (i+1))=true := left
  have R : rule (u i) (u (i+1)) (u (i+2))=true := by
    change rule (u (i+1-1)) (u (i+1)) (u (i+1+1))=true at right
    simpa [show i+1+1=i+2 by omega] using right
  have hits := unique_in_cone _ _ _ _ (u (i+3)) L R
  have cases3 : k=0 ∨ k=1 ∨ k=2 := by
    have bound := k.isLt
    rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 by omega) with e|e|e
    · exact Or.inl (Fin.eq_of_val_eq e)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq e))
    · exact Or.inr (Or.inr (Fin.eq_of_val_eq e))
  rcases cases3 with rfl|rfl|rfl
  · simpa [RepeatAt, evol, u] using hits.1
  · simpa [RepeatAt, evol, u,show i+1+1=i+2 by omega] using hits.2.1
  · simpa [RepeatAt, evol, u,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega] using hits.2.2

/-- The triple that covers a fall at `j` is centred at `j`; the
repeat starts exactly one tick before the fall. -/
theorem repeat_before_fall {x : Int → Bool} {j : Int} {t : Nat}
    (black : evol x (t+1) j = true) (fall : evol x (t+1+1) j = false) :
    ∃ k : Fin 3, (∀ n : Nat, n < k.val → evol x t (j-1+n) = false) ∧
      RepeatAt x (j-1+k.val) t := by
  have west : evol x (t+1) (j-1) = true := by
    change rule (evol x (t+1) (j-1)) (evol x (t+1) j) (evol x (t+1) (j+1)) = false at fall
    simpa [rule,black] using fall
  exact first_black_repeats west (by simpa using black)

private theorem finite_choice_three {P : Fin 3 → Nat → Prop}
    (often : ∀ T, ∃ t, T≤t ∧ ∃ k, P k t) : ∃ k, ∀ T, ∃ t, T≤t ∧ P k t := by
  apply Classical.byContradiction
  intro neg
  have stop (k : Fin 3) : ∃ T, ∀ t, T≤t → ¬P k t := by
    have h := Classical.not_forall.mp (fun hk => neg ⟨k,hk⟩)
    obtain ⟨T,hT⟩ := h
    exact ⟨T,fun t ht p => hT ⟨t,ht,p⟩⟩
  obtain ⟨a,ha⟩ := stop 0
  obtain ⟨b,hb⟩ := stop 1
  obtain ⟨c,hc⟩ := stop 2
  obtain ⟨t,ht,k,p⟩ := often (a+b+c)
  have : k=0 ∨ k=1 ∨ k=2 := by
    have bound := k.isLt
    rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 by omega) with e|e|e
    · exact Or.inl (Fin.eq_of_val_eq e)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq e))
    · exact Or.inr (Or.inr (Fin.eq_of_val_eq e))
  rcases this with rfl|rfl|rfl
  · exact ha t (by omega) p
  · exact hb t (by omega) p
  · exact hc t (by omega) p

/-- Every cofinal selection of falling ticks at a site has a fixed
neighbour (possibly the site itself) repeating black on the preceding step
at arbitrarily late selected falls. The predicate can select one phase. -/
theorem fixed_repeat_before_falls {x : Int → Bool} {j : Int} (pick : Nat → Prop)
    (falls : ∀ T, ∃ s, T≤s ∧ pick s ∧ evol x s j=true ∧ evol x (s+1) j=false) :
    ∃ k : Fin 3, ∀ T, ∃ t, T≤t ∧ pick (t+1) ∧ evol x (t+1) j=true ∧
      evol x (t+1+1) j=false ∧ RepeatAt x (j-1+k.val) t := by
  apply finite_choice_three
  intro T
  obtain ⟨s,hs,hp,on,off⟩ := falls (T+1)
  cases s with
  | zero => omega
  | succ t =>
    obtain ⟨k,_,hit⟩ := repeat_before_fall on off
    exact ⟨t,by omega,k,hp,on,off,hit⟩

private theorem cofinal_falls {f : Nat → Bool} (nc : ¬∃ S b, ∀ t, S≤t → f t=b)
    (T : Nat) : ∃ s, T≤s ∧ f s=true ∧ f (s+1)=false := by
  have exists_black : ∃ s, T≤s ∧ f s=true := by
    apply Classical.byContradiction
    intro none
    exact nc ⟨T,false,fun u hu => by
      cases e : f u with
      | false => rfl
      | true => exact (none ⟨u,hu,e⟩).elim⟩
  obtain ⟨s,hs,on⟩ := exists_black
  apply Classical.byContradiction
  intro none
  have allBlack (k : Nat) : f (s+k)=true := by
    induction k with
    | zero => exact on
    | succ k ih =>
      cases e : f (s+k+1) with
      | true => rfl
      | false => exact (none ⟨_,by omega,ih,e⟩).elim
  exact nc ⟨s,true,fun u hu => by simpa [Nat.add_sub_of_le hu] using allBlack (u-s)⟩

/-- Every band of three sites in a nonzero finite evolution has a fixed
site with arbitrarily late depth-one failures of black-first alternation. -/
theorem black_repeats_every_three {x : Int → Bool} (finite : Rule30PeriodTwoSideways.FinConfig x)
    (nonzero : ∃ p, x p=true) (i : Int) :
    ∃ k : Fin 3, ∀ T, ∃ t, T≤t ∧ RepeatAt x (i+k.val) t := by
  have nc := Rule30FiniteConfigs.no_column_eventually_constant_finite finite nonzero (i+1)
  have falls (T : Nat) := cofinal_falls nc T
  obtain ⟨k,hk⟩ := fixed_repeat_before_falls (j:=i+1) (fun _ => True)
    (fun T => by obtain ⟨s,hs,on,off⟩ := falls T; exact ⟨s,hs,trivial,on,off⟩)
  refine ⟨k,fun T => ?_⟩
  obtain ⟨t,ht,_,_,_,hit⟩ := hk T
  exact ⟨t,ht,by simpa using hit⟩

end PhaseTwo.BlackRepeats
