module
public import Ruliology.CellularAutomata.Rule30SharpPrefix

/-!
# The exact invasion time for one site

Assume the initial row is checkerboard up to and including the black
site 0. S52's H(k) is exactly when site 2k must first be black for
every possible east. The same H(k) is exactly when site 2k−1 must be
white for every possible east. This asks for just one bit on one row.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ConstantCost
open Rule30Jen Rule30Realization Rule30SharpPrefix
open Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)

def West (x : Int → Bool) := ∀ i : Int, i≤0 → x i=decide (i%2=0)

theorem persists {x : Int → Bool} (h : West x) (t : Nat) : West (evol x t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i l
    rw [evol,ih _ (by omega),ih _ l]
    by_cases j : i<0
    · rw [ih _ (by omega)]
      rcases (show i%2=0 ∨ i%2=1 by omega) with a|a
      · rw [decide_eq_false (by omega),decide_eq_true a,decide_eq_false (by omega)];rfl
      rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true (by omega)];rfl
    rw [show i=0 by omega]
    rfl

def Point (n : Nat) (p : Int) (b : Bool) : Prop :=
  ∀ x, West x → evol x n p=b

theorem inner {n : Nat} {p : Int} {b : Bool} (h : Point n p b)
    {x : Int → Bool} (w : West x) (t : Nat) (l : n≤t)
    (j : Int) (a : j≤p) (e : j%2=p%2) : evol x t j=b := by
  let y : Int → Bool := fun i => evol x (t-n) (i+(j-p))
  have wy : West y := by
    intro i u
    rw [show y i=evol x (t-n) (i+(j-p)) by rfl,persists w _ _ (by omega),decide_eq_decide]
    omega
  have q := h y wy
  have sh := evol_shift_all (x:=y) (x':=evol x (t-n)) (d:=j-p) (fun _ => rfl) n p
  rw [q,show p+(j-p)=j by omega] at sh
  have v := (evol_restart x (t-n) n j).symm.trans sh
  rwa [show t-n+n=t by omega] at v

private theorem transfer {m n : Nat}
    (h : ∀ x, West x → ∀ i : Nat, 1≤i → i≤m →
        evol x n (2*i-1)=false ∧ evol x n (2*i)=true) : Wall m n := by
  intro x blk
  let y : Int → Bool := fun j => if j≤0 then decide (j%2=0) else x j
  have w : West y := fun i l => ite_eq_left l
  have eq (j : Int) (r : 0<j) : evol y n j=evol x n j :=
    ahead (x:=y) (y:=x) (K:=n) (fun i l => ite_eq_right (by omega))
      (fun t l => (persists w t 0 (by decide)).trans (blk t l).symm) n j (by omega) (by omega)
  intro i l u
  have v := h y w i l u
  rw [eq _ (by omega),eq _ (by omega)] at v
  simpa using v

private theorem driven {x : Int → Bool} (h : West x) (n : Nat) : Black x n :=
  fun t _ => persists h t 0 (by decide)

theorem black_point (m n : Nat) : Point n (2*m) true ↔ H m ≤ n := by
  rw [H_le_iff]
  constructor
  · intro h
    apply transfer
    intro x w i l u
    have a := inner h w n (by omega) (2*i) (by omega) (by omega)
    have b := inner h w (n+1) (by omega) (2*i) (by omega) (by omega)
    rw [evol,a] at b
    refine ⟨?_,a⟩
    simpa [rule] using b
  intro h x w
  by_cases e : m=0
  · subst m
    exact persists w n 0 (by decide)
  simpa using (h x (driven w n) m (by omega) (by omega)).2

theorem white_point (m n : Nat) : Point n (2*m-1) false ↔ H m ≤ n := by
  rw [H_le_iff]
  constructor
  · intro h
    apply transfer
    intro x w i l u
    have a (j : Nat) (hj : j≤m) : evol x n (2*j-1)=false :=
      inner h w n (by omega) _ (by omega) (by omega)
    refine ⟨a i u,?_⟩
    clear l
    induction i with
    | zero => exact persists w n 0 (by decide)
    | succ i ih =>
      have b := inner h w (n+1) (by omega) (2*↑(i+1:Nat)-1) (by omega) (by omega)
      rw [evol,show (2:Int)*↑(i+1:Nat)-1-1=2*i by omega,ih (by omega),a _ u,
        Int.sub_add_cancel] at b
      simpa [rule] using b
  intro h x w
  by_cases e : m=0
  · subst m
    exact persists w n (-1) (by decide)
  simpa using (h x (driven w n) m (by omega) (by omega)).1

end Ruliology.CellularAutomata.Rule30ConstantCost
