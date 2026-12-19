module
public import Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-- Replace sites 1 through M+1 at launch. The first centre discrepancy is
the update following the terminal white date. -/
def FirstEastError (M : Nat) (x : Nat → Int → Bool) (v : Nat) :=
  ∃ y, Orbit y ∧ (∀ j : Int, j ≤ 0 ∨ (M:Int)+1 < j → y 0 j = x (v-M) j) ∧
    (∀ t ≤ M, y t 0 = x (v-M+t) 0) ∧ y (M+1) 0 ≠ x (v+1) 0

private def edit (M a : Nat) (x y : Nat → Int → Bool) : Nat → Int → Bool
  | 0, j => if j ≤ 0 ∨ (M:Int)+1 < j then x a j else y 0 j
  | t+1, j => rule (edit M a x y t (j-1)) (edit M a x y t j) (edit M a x y t (j+1))

private theorem editCone {M a : Nat} {x y : Nat → Int → Bool} (hx : Orbit x) (hy : Orbit y)
    (centre : ∀ t ≤ M, y t 0 = x (a+t) 0)
    (east : ∀ t < M, x (a+t) 0 = false → y t 1 = x (a+t) 1) :
    ∀ t ≤ M, (∀ j : Int, j ≤ 0 → edit M a x y t j = x (a+t) j) ∧
      ∀ j : Int, 1 ≤ j → j+t ≤ (M:Int)+1 → edit M a x y t j = y t j := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun j hj => by simp [edit,hj],fun j hj hi => by
      rw [edit,ite_eq_right (by omega)]⟩
  | succ t ih =>
    intro ht
    obtain ⟨left,right⟩ := ih (by omega)
    constructor
    · intro j hj
      rw [edit,show a+(t+1)=a+t+1 by omega,hx,left (j-1) (by omega),left j hj]
      by_cases z : j = 0
      · subst j
        rw [show (0:Int)+1=1 by decide,right 1 (by decide) (by omega)]
        cases c : x (a+t) 0 with
        | true => simp [rule]
        | false => rw [east t (by omega) c]
      · rw [left (j+1) (by omega)]
    · intro j hj hi
      rw [edit,hy,right j hj (by omega),right (j+1) (by omega) (by omega)]
      by_cases e : j=1
      · rw [show j-1=0 by omega,left 0 (by decide),centre _ (by omega)]
      · rw [right (j-1) (by omega) (by omega)]

/-- On a white date, failure of determination is equivalent to an actual
finite intervention strictly east of the launch centre. -/
theorem firstEastError_iff {M v : Nat} {x : Nat → Int → Bool} (hx : Orbit x)
    (hv : M ≤ v) (white : x v 0 = false) :
    FirstEastError M x v ↔ ¬Determined M x v := by
  let a := v-M
  have end0 : a+M=v := by unfold a; omega
  let z := fun t => x (a+t)
  have hz : Orbit z := fun t j => by
    unfold z
    rw [← Nat.add_assoc]
    exact hx _ _
  have az : EastAgree M x v z := by
    constructor
    · intro s hs
      unfold z
      rw [show a+(M-s)=v-s by omega]
    · intro s _ hs _
      unfold z
      rw [show a+(M-s)=v-s by omega]
  constructor
  · rintro ⟨y,hy,agree,c,last⟩ force
    have west (t : Nat) (ht : t ≤ M) (j : Int) (hj : j ≤ 0) : y t j = x (a+t) j := by
      induction t generalizing j with
      | zero => exact agree j (.inl hj)
      | succ t ih =>
        by_cases e : j=0
        · subst j
          exact c _ ht
        · rw [hy,show a+(t+1)=a+t+1 by omega,hx,ih (by omega) _ (by omega),
            ih (by omega) _ hj,ih (by omega) _ (by omega)]
    have ay : EastAgree M x v y := by
      constructor
      · intro s hs
        rw [west _ (by omega) _ (by decide),show a+(M-s)=v-s by omega]
      · intro s pos hs ww
        have k := west (M-s+1) (by omega) 0 (by decide)
        rw [hy,show a+(M-s+1)=v-s+1 by omega,hx,
          west (M-s) (by omega) _ (by decide),west (M-s) (by omega) _ (by decide),
          show a+(M-s)=v-s by omega,ww] at k
        exact (by decide : ∀ b l r : Bool, rule b false l = rule b false r → l=r) _ _ _ k
    have lastE := (force.eastFixed hx).2.2 y z hy hz ay az
    unfold z at lastE
    apply last
    rw [hy,hx,west M (by omega) _ (by decide),west M (by omega) _ (by decide),
      show (0:Int)+1=1 by decide,lastE,end0]
  · intro notFixed
    have other : ∃ y, Orbit y ∧ EastAgree M x v y ∧ y M 1 ≠ x v 1 := by
      apply Classical.byContradiction
      intro no
      have unique : ∀ y, Orbit y → EastAgree M x v y → y M 1 = x v 1 := by
        intro y hy ay
        exact Classical.byContradiction fun ne => no ⟨y,hy,ay,ne⟩
      exact notFixed (EastFixed.determined hx ⟨hv,white,fun y w hy hw ay aw =>
        (unique y hy ay).trans (unique w hw aw).symm⟩)
    obtain ⟨y,hy,ay,op⟩ := other
    have cen : ∀ t ≤ M, y t 0 = x (a+t) 0 := by
      intro t ht
      have e := ay.1 (M-t) (by omega)
      rwa [show M-(M-t)=t by omega,show v-(M-t)=a+t by omega] at e
    have east : ∀ t < M, x (a+t) 0 = false → y t 1 = x (a+t) 1 := by
      intro t ht ww
      have e := ay.2 (M-t) (by omega) (by omega)
        (by rwa [show v-(M-t)=a+t by omega])
      rwa [show M-(M-t)=t by omega,show v-(M-t)=a+t by omega] at e
    have cone := editCone hx hy cen east
    refine ⟨edit M a x y,fun _ _ => rfl, fun j h => by rw [edit,ite_eq_left h],
      fun t ht => (cone _ ht).1 _ (by decide), ?_⟩
    rw [edit,hx,(cone M (by omega)).1 _ (by decide),(cone M (by omega)).1 _ (by decide),
      show (0:Int)+1=1 by decide,(cone M (by omega)).2 _ (by decide) (by omega),end0,white]
    exact (by decide : ∀ b l r : Bool, l ≠ r → rule b false l ≠ rule b false r) _ _ _ op

end Ruliology.CellularAutomata.Rule30DiagonalReversal
