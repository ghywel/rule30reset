module
public import FirstError

/-!
# Turning compulsory readings into equations on phases

A compulsory reading has a partner in the same full-history test.
Consequently every lossless report is self-dual on that particular pair.
Normalize the record by its first bit and test for one consistent report
value per normalized record. This is exact even when the centre has no clock.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

theorem fullOfDual {D : Nat} {F : AlignedReadout D}
    (hd : 0 < D) (dual : SelfDual F) : Full.Lossless F := by
  intro L x y hx hy c w e
  exact decodeFixed (fun t _ j _ => hx t j) (fun t _ j _ => hy t j)
    hd c w (fun i h l b => ⟨F,dual,e i h l b⟩)

/-- Reading the report determines the last W within a patch. -/
private theorem finalBit {D m : Nat} {F : AlignedReadout D}
    (hd : 0 < D) (ok : Full.Lossless F) (hm : D-1 ≤ m)
    {x y : Nat → Int → Bool} (hx : Orbit x) (hy : Orbit y)
    (p : SamePatch m x m y m) (white : x m 0 = false)
    (e : F (historyAligned x D m) = F (historyAligned y D m)) :
    x m (-1) = y m (-1) := by
  let k := m-(D-1)
  have end0 : k+(D-1)=m := by unfold k; omega
  have a (z : Nat → Int → Bool) :
      historyAligned (fun t => z (k+t)) D (D-1) = historyAligned z D m := by
    funext j
    simp only [historyAligned,end0,show k+(D-1-(j.val-1))=m-(j.val-1) by omega]
  have c : ∀ i < D+1, x (k+i) 0 = y (k+i) 0 := by
    intro i hi
    by_cases last : i=D
    · rw [show k+i=m+1 by omega]; exact p.2
    have h := p.1 (m-(k+i)) (by omega) 0 (by omega)
    rwa [show m-(m-(k+i))=k+i by omega] at h
  have init : ∀ i < D-1, x (k+i) (-1) = y (k+i) (-1) := by
    intro i hi
    have h := p.1 (m-(k+i)) (by omega) 1 (by omega)
    rwa [show m-(m-(k+i))=k+i by omega] at h
  have w := (Full.lossless_iff_test hd F).mp ok (fun t => x (k+t)) (fun t => y (k+t))
    (fun t j => hx (k+t) j) (fun t j => hy (k+t) j) c init
    (by simpa only [end0] using white) (by rw [a,a]; exact e)
  simpa only [end0] using w

theorem Full.dualAtOpen {D v m : Nat} {F : AlignedReadout D}
    (hd : 0 < D) (ok : Lossless F) (hm : D-1 ≤ m) (mv : m ≤ v)
    (white : cell v 0 = false) (free : ¬Determined m cell v) :
    F (fun j => !aligned D v j) = !F (aligned D v) := by
  let x := fun t => cell (v-m+t)
  have hx : Orbit x := fun t j => orbit_cell (v-m+t) j
  have a : historyAligned x D m = aligned D v := by
    funext j
    simp only [x,aligned,historyAligned,show v-m+m=v by omega,
      show v-m+(m-(j.val-1))=v-(j.val-1) by omega]
  have p : SamePatch m cell v x m :=
    ⟨fun s hs d _ => by unfold x; rw [show v-m+(m-s)=v-s by omega],
     by unfold x; rw [show v-m+(m+1)=v+1 by omega]⟩
  have other : ∃ y, Orbit y ∧ SamePatch m cell v y m ∧ x m (-1) ≠ y m (-1) := by
    apply Classical.byContradiction
    intro no
    have fixed (y) (hy : Orbit y) (q : SamePatch m cell v y m) : x m (-1) = y m (-1) :=
      Classical.byContradiction fun b => no ⟨y,hy,q,b⟩
    exact free ⟨mv,white,fun y z hy hz q r => (fixed y hy q).symm.trans (fixed z hz r)⟩
  obtain ⟨y,hy,q,diff⟩ := other
  have xw : x m 0 = false := by unfold x; rwa [show v-m+m=v by omega]
  have sep {G : AlignedReadout D} (loss : Lossless G) :
      G (aligned D v) ≠ G (historyAligned y D m) := by
    rw [← a]
    exact fun e => diff (finalBit hd loss hm hx hy (p.symm.trans q) xw e)
  have rev : historyAligned y D m = fun j => !aligned D v j := by
    funext j
    have e := sep (G:=fun z => z j) (fullOfDual hd (fun _ => rfl))
    exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ e
  rw [← rev]
  exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ (sep ok)

/-- Flip each record to its representative whose first bit is zero. -/
def orient {D : Nat} (r : Fin (D+1) → Bool) : Fin (D+1) → Bool :=
  fun j => r j ^^ r 0

theorem orient_eq {D : Nat} (x y : Fin (D+1) → Bool) :
    orient x = orient y ↔ x = y ∨ y = (fun j => !x j) := by
  constructor
  · intro h
    by_cases e : x 0 = y 0
    · left
      funext j
      have k := congrFun h j
      simp only [orient,e] at k
      exact Bool.xor_left_inj.mp k
    · right
      funext j
      exact (by decide : ∀ a b c d : Bool, c ≠ d → (a ^^ c) = (b ^^ d) → b = !a)
        _ _ _ _ e (congrFun h j)
  · rintro (rfl|rfl)
    · rfl
    · funext j
      exact (by decide : ∀ a b : Bool, (a ^^ b) = ((!a) ^^ (!b))) (x j) (x 0)

/-- Let S be any family of compulsory dates, possibly a strict subset
of them. The output on S is realizable exactly when each normalized
record carries a single label after removing its orientation bit. -/
theorem Full.fits_iff_parity {D : Nat} (hd : 0 < D)
    (S : Nat → Prop) (memory : Nat → Nat)
    (proof : ∀ v, S v → D-1 ≤ memory v ∧ memory v ≤ v ∧ cell v 0 = false ∧
      FirstEastError (memory v) cell v)
    (label : Nat → Bool) :
    (∃ F : AlignedReadout D, Lossless F ∧ ∀ v, S v → F (aligned D v) = label v) ↔
    (∀ v w, S v → S w → orient (aligned D v) = orient (aligned D w) →
      (label v ^^ aligned D v 0) = (label w ^^ aligned D w 0)) := by
  constructor
  · rintro ⟨F,ok,matchAt⟩ v w hv hw h
    rw [← matchAt _ hv,← matchAt _ hw]
    rcases (orient_eq _ _).mp h with e|e
    · rw [e]
    · obtain ⟨m,b,c,a⟩ := proof v hv
      have dual := dualAtOpen hd ok m b c ((firstEastError_iff orbit_cell b c).mp a)
      rw [e,dual]
      exact (by decide : ∀ a b : Bool, (a ^^ b) = ((!a) ^^ (!b))) _ _
  · intro constraint
    classical
    let G := fun r : Fin (D+1) → Bool =>
      decide (∃ t, S t ∧ orient (aligned D t) = r ∧ (label t ^^ aligned D t 0) = true)
    let F : AlignedReadout D := fun r => G (orient r) ^^ r 0
    have dual : SelfDual F := by
      intro x
      have h := (orient_eq x (fun j => !x j)).mpr (Or.inr rfl)
      unfold F
      rw [← h]
      exact (by decide : ∀ a b : Bool, (a ^^ (!b)) = !(a ^^ b)) _ _
    refine ⟨F,fullOfDual hd dual,?_⟩
    intro v hv
    have key : G (orient (aligned D v)) = (label v ^^ aligned D v 0) := by
      apply Bool.eq_iff_iff.mpr
      unfold G
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨t,ht,e,h⟩
        exact (constraint v t hv ht e.symm).trans h
      · exact fun h => ⟨v,hv,rfl,h⟩
    unfold F
    rw [key]
    exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ b) = a) _ _

end Ruliology.CellularAutomata.Rule30DiagonalReversal
