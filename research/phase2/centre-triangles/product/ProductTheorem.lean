import ProductBands
import ProductData

/-! In every nine consecutive physical columns, an ordinary two-row white
triangle has a fixed midpoint whose occurrence calendar is aperiodic. -/
namespace ProductPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open TriangleFourPhysical

/-- No positive separation eventually preserves all seven triangle calendars,
even when each calendar is allowed its own onset. -/
theorem product_calendar_no_common_period (x : Int → Bool) (lo i : Int)
    (edge : x lo=true) (left : ∀ p<lo,x p=false) (P : Nat) (pos : 0<P)
    (same : ∀ j : Fin 7, ∃ T, ∀ t≥T, calendar x (i+1+j.val) (t+P)=
      calendar x (i+1+j.val) t) : False := by
  apply TriangleProduct.product_impossible (row x i) P pos
  · intro j fit
    obtain ⟨T,rep⟩ := same ⟨j,by omega⟩
    refine ⟨T,fun t ht => ?_⟩
    rw [zero_calendar,zero_calendar,rep t ht]
  · intro w j t _ _; exact bounded x i w j t
  · intro w j t _ _; exact steps x i w j t
  · intro w j t _ _; exact split x i w j t
  · intro w j k _ _ hk T Q hQ
    exact jen_shift x lo i edge left w j k hk T Q hQ

/-- There is one fixed midpoint whose calendar defeats every positive period. -/
theorem fixed_calendar_aperiodic (x : Int → Bool) (lo i : Int)
    (edge : x lo=true) (left : ∀ p<lo,x p=false) :
    ∃ j : Fin 7, ¬EventuallyPeriodic (calendar x (i+1+j.val)) := by
  classical
  apply Classical.byContradiction; intro none
  let f (j : Nat) := calendar x (i+1+j)
  have per (j : Nat) (hj : j<7) : EventuallyPeriodic (f j) :=
    Classical.byContradiction (fun bad => none ⟨⟨j,hj⟩,bad⟩)
  obtain ⟨P,hP,h⟩ := synchronize f 7 per
  exact product_calendar_no_common_period x lo i edge left P hP (fun j => h j.val j.isLt)

/-- The ordinary singleton has a fixed aperiodic triangle calendar with its
midpoint within three sites of the prize column. -/
theorem symmetric_aperiodic :
    ∃ j : Int, -3≤j ∧ j≤3 ∧ ¬EventuallyPeriodic (calendar seed j) := by
  have edge : seed 0=true := by decide
  have left (j:Int) (hj:j<0) : seed j=false := by simp [seed,show j≠0 by omega]
  obtain ⟨j,h⟩ := fixed_calendar_aperiodic seed 0 (-4) edge left
  exact ⟨-4+1+j.val,by omega,by have := j.isLt;omega,h⟩

/-- Around any eventually alternating column, there are aperiodic calendars
on both sides. Each side has its own fixed midpoint, with its three-white base
lying in the corresponding nine-column band. -/
theorem alternating_two_sides (x : Int → Bool) (lo j : Int) (edge : x lo=true)
    (left : ∀ p<lo,x p=false) (T : Nat) (alt : ∀ t≥T,evol x (t+1) j= !(evol x t j)) :
    (∃ w : Int,j-6≤w ∧ w≤j-3 ∧ ¬EventuallyPeriodic (calendar x w)) ∧
    (∃ e : Int,j+1≤e ∧ e≤j+4 ∧ ¬EventuallyPeriodic (calendar x e)) := by
  have empty (s:Int) (hl : j-2≤s) (hh : s≤j) (t:Nat) (ht:T≤t) : calendar x s t=false := by
    have h := alternating_exclusions x j T alt t ht
    rcases (show s=j-2 ∨ s=j-1 ∨ s=j by omega) with e|e|e
    · simpa only [e] using h.1
    · simpa only [e] using h.2.1
    · simpa only [e] using h.2.2
  have outside (s:Int) (np:¬EventuallyPeriodic (calendar x s)) : s<j-2 ∨ j<s := by
    apply Classical.byContradiction
    intro middle
    have h := empty s (by omega) (by omega)
    exact np ⟨T,1,by decide,fun t ht => (h (t+1) (by omega)).trans (h t ht).symm⟩
  obtain ⟨a,wa⟩ := fixed_calendar_aperiodic x lo (j-7) edge left
  obtain ⟨b,eb⟩ := fixed_calendar_aperiodic x lo (j-3) edge left
  have ha := outside _ wa
  have hb := outside _ eb
  have la := a.isLt
  have lb := b.isLt
  exact ⟨⟨_,by omega,by omega,wa⟩,⟨_,by omega,by omega,eb⟩⟩

end ProductPhysical
