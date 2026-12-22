module
public import Rule30Settling
public import Ruliology.CellularAutomata.Rule30WhiteEnd

/-!
# When does a row acquire a white western half-line?
Use the black slab ancestry bound on successively longer intervals. This
also extends Jen's leftmost-black conclusion to perturbations of any
spatially periodic row in the basin of the white row.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor black_slab_periodic_ancestry)
open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (wrap wrap_agrees wrap_period)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30Jen (EventuallyPeriodic)

variable {x y : Row} {r : Int} {t p : Nat}

def Left (x : Row) (t : Nat) (b : Bool) := ∃ r : Int, ∀ i, i ≤ r → evol x t i = b

/-- Repeat the p-bit block ending at the cut. -/
def repeatWest (x : Row) (r : Int) (p : Nat) (i : Int) : Bool :=
  wrap (fun j => x (-j)) (-r) p (-i)

theorem repeat_period (x : Row) (r : Int) (p : Nat) : Period (repeatWest x r p) p := by
  intro i
  have g := wrap_period (fun j => x (-j)) (-r) p (-(i+p))
  rw [show -(i+(p:Int))+p= -i by omega] at g
  exact g.symm

theorem repeat_agrees (pos : 0<p) (h : ∀ i, i+(p:Int) ≤ r → x (i+p) = x i) :
    Agrees x (repeatWest x r p) r := by
  have per : ∀ q, -r≤q → x (-(q+p)) = x (-q) := by
    intro q l
    have v := h (-(q+p)) (by omega)
    rw [show -(q+(p:Int))+p= -q by omega] at v
    exact v.symm
  intro i l
  have f := wrap_agrees (x:=fun j => x (-j)) pos per (-i) (by omega)
  simp only [Int.neg_neg] at f
  exact f.symm

/-- A test using only the given half-row. The equality to the repeated
block is checked on that half-row, and the remaining test is finite. -/
theorem completion_iff (x : Row) (r : Int) :
    (∃ y, Agrees x y r ∧ Dies y) ↔
      ∃ p, Agrees x (repeatWest x r p) r ∧ Ring (repeatWest x r p) p := by
  constructor
  · rintro ⟨y,h,d⟩
    have g : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with v|⟨_,v⟩ <;> exact ⟨_,v⟩
    obtain ⟨p,ring⟩ := g
    have a : Agrees x (repeatWest x r p) r := by
      apply repeat_agrees ring.1
      intro i l
      rw [h _ l,h i (by omega),ring.2.1]
    have e := periodic_unique (r:=r) ring.1 ring.1 ring.2.1 (repeat_period x r p)
      (fun i l => (h i l).symm.trans (a i l))
    exact ⟨p,a,e ▸ ring⟩
  rintro ⟨p,h,a⟩
  exact ⟨_,h,(ring_iff a.1 a.2.1).mp a⟩

theorem same_left (h : Agrees x y r) (t : Nat) : Agrees (evol x t) (evol y t) (r-t) := by
  intro i l
  exact Rule30LightCone.evol_window (fun j _ u => h j (by omega))

/-- Extend an all-black left half-line backwards, keeping the same
depth, to a periodic whole-row ancestor of all black. -/
theorem black_extension (h : Left x t true) :
    ∃ y p r, Agrees x y r ∧ 0<p ∧ Period y p ∧ ∀ i, evol y t i = true := by
  obtain ⟨r,h⟩ := h
  cases t with
  | zero => exact ⟨fun _ => true,1,r,h,by decide,fun _ => rfl,fun _ => rfl⟩
  | succ n =>
    let p := 3*2^n
    let b := r-2*(p:Int)+6
    have pos : 0<p := by unfold p;have := Nat.two_pow_pos n;omega
    have a : ∀ i, i+(p:Int) ≤ b → x (i+p) = x i := by
      intro i l
      let L := i-((n+1:Nat):Int)
      have v := black_slab_periodic_ancestry x (n+1) L r (fun j _ u => h j u)
        n (by omega) (by unfold b p at l;unfold L;omega) i (by unfold L;omega) l
      rw [Nat.sub_self] at v
      exact v
    let y := repeatWest x b p
    have g : Agrees x y b := repeat_agrees pos a
    have u := repeat_period x b p
    refine ⟨y,p,b,g,pos,u,?_⟩
    have e : Agrees (evol y (n+1)) (fun _ => true) (min r (b-(n+1:Nat))) := by
      intro i l
      exact ((same_left g (n+1)) i (by omega)).symm.trans (h i (by omega))
    have w := periodic_unique pos (by decide : 0<1) (evol_shift_all u (n+1))
      (fun _ => rfl) e
    exact fun i => congrFun w i

theorem left_origin (h : Left x t false) :
    Left x 0 false ∨ ∃ d, d<t ∧ Left x d true := by
  induction t with
  | zero => exact Or.inl h
  | succ t ih =>
    obtain ⟨r,z⟩ := h
    have f (j : Int) (l : j ≤ r) := white_predecessor (evol x t) j r l (fun i _ a => z i a)
    by_cases b : (evol x t r || evol x t (r+1)) = true
    · right
      refine ⟨t,by omega,r-1,fun i l => ?_⟩
      have g := f i (by omega)
      rw [ite_eq_left b] at g
      exact g i (by omega) l
    have w : Left x t false := by
      refine ⟨r,fun i l => ?_⟩
      have g := f i l
      rw [ite_eq_right b] at g
      exact g i (by omega) (by omega)
    rcases ih w with e|⟨d,l,a⟩
    · exact Or.inl e
    exact Or.inr ⟨d,by omega,a⟩

/-- Entering the left-finite class is a property of the initial western
tail. A periodic representative exists exactly in the indicated case. -/
theorem enters_iff (x : Row) :
    (∃ t, Left x t false) ↔ ∃ y r, Agrees x y r ∧ Dies y := by
  constructor
  · rintro ⟨_,h⟩
    rcases left_origin h with ⟨r,g⟩|⟨t,_,b⟩
    · exact ⟨fun _ => false,r,g,0,fun _ => rfl⟩
    obtain ⟨y,_,r,u,_,_,d⟩ := black_extension b
    exact ⟨y,r,u,t+1,Rule30PeriodicPreimageDepth.black_then_white d 1 (by decide)⟩
  rintro ⟨y,r,a,t,w⟩
  exact ⟨t,r-t,fun i l => ((same_left a t) i l).trans (w i)⟩

/-- The same date works for the entire western tail class, and is
the earliest left-finite date for every member. -/
theorem same_date (d : Dies x) (a : Agrees x y r) (t : Nat) :
    Left y t false ↔ ∀ i, evol x t i=false := by
  constructor
  · rintro ⟨b,g⟩
    have per : ∃ p, Ring x p := by
      rcases (dies_iff x).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,w⟩ := per
    have c : Agrees (evol x t) (fun _ => false) (min b (r-t)) := by
      intro j l
      exact ((same_left a t) j (by omega)).trans (g j (by omega))
    have e := periodic_unique w.1 (by decide : 0<1) (evol_shift_all w.2.1 t)
      (fun _ => rfl) c
    exact fun i => congrFun e i
  intro z
  exact ⟨r-t,fun i l => ((same_left a t) i l).symm.trans (z i)⟩

/-- Changing any nonempty set of sites bounded on the left in a dying
row yields a leftmost black cell at the original extinction date. -/
theorem new_edge (z : ∀ i, evol x t i = false) (a : Agrees x y r) (ne : y ≠ x) :
    ∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false := by
  apply Rule30WhiteEnd.exists_leftmost_of_left_bound (r-t)
  · intro i l
    exact ((same_left a t) i (by omega)).symm.trans (z i)
  apply Classical.byContradiction
  intro n
  have dy : Dies y := ⟨t,fun i => Bool.eq_false_iff.mpr (fun w => n ⟨i,w⟩)⟩
  exact ne (dies_unique ⟨t,z⟩ dy a).symm

/-- At any specified tick a leftmost black cell is present exactly when
the initial row is a nonempty eastern edit of a row already extinct at
that tick. The latter is unique by dies_unique, even for different cuts. -/
theorem edge_iff (y : Row) (t : Nat) :
    (∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false) ↔
      ∃ x r, Agrees x y r ∧ y ≠ x ∧ ∀ i, evol x t i = false := by
  constructor
  · rintro ⟨e,b,w⟩
    have g : Left y t false := ⟨e-1,fun i a => w i (by omega)⟩
    obtain ⟨x,r,a,d⟩ := (enters_iff y).mp ⟨t,g⟩
    have c : Agrees x y r := fun i l => (a i l).symm
    have f := (same_date d c t).mp g
    refine ⟨x,r,c,?_,f⟩
    intro eq
    rw [eq,f] at b
    contradiction
  rintro ⟨x,r,a,u,z⟩
  exact new_edge z a u

theorem edit_jen (d : Dies x) (a : Agrees x y r) (ne : y ≠ x) (j k : Int)
    (c : EventuallyPeriodic (fun t => evol y t j))
    (e : EventuallyPeriodic (fun t => evol y t k)) : j=k := by
  obtain ⟨t,z⟩ := d
  obtain ⟨_,u,v⟩ := new_edge z a ne
  have transfer (i : Int) (h : EventuallyPeriodic (fun t => evol y t i)) :
      EventuallyPeriodic (fun n => evol (evol y t) n i) := by
    obtain ⟨T,P,pos,h⟩ := h
    refine ⟨T,P,pos,fun n l => ?_⟩
    dsimp only at h ⊢
    rw [evol_restart,evol_restart,←Nat.add_assoc,h (t+n) (by omega)]
  exact Rule30FiniteConfigs.periodic_column_unique u v j k (transfer j c) (transfer k e)

end Ruliology.CellularAutomata.Rule30Settling
