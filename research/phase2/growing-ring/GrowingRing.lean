module

public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing

/-! Rule 30 with one black bit inserted each tick at a marked seam.
    West is indexed from the right. East is indexed from the left. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GrowingRing
open Rule30Jen Rule30Realization
abbrev Row := Nat → Bool
abbrev History := Nat → Row

/-- At tick t, depths 0,…,n+t-1 are the word, and depth n+t is
    the incoming black. Its updated value is the new westernmost bit.
    Both occurrences of the incoming bit use the same pre-update value. -/
structure West (n : Nat) (s : History) : Prop where
  pos : 0 < n
  seam : ∀ t, s t (n+t) = true
  step : ∀ t j, j < n+t →
    s (t+1) j = rule (s t (j+1)) (s t j) (if j=0 then true else s t (j-1))
  feed : ∀ t, s (t+1) (n+t) = !(s t 0)

abbrev tip (s : History) (t : Nat) := s t 0

/-- Rebuild stationary columns from the tip, including virtual columns
    beyond the growing interval. No periodicity assumption is made. -/
def col (s : History) : Nat → Nat → Bool
  | 0, t => tip s t
  | 1, t => !(tip s (t+1))
  | j+2, t => xor (col s (j+1) (t+1)) (col s (j+1) t || col s j t)

private theorem twoStep {motive : Nat → Prop} (zero : motive 0)
    (one : motive 1) (more : ∀ j, motive j → motive (j+1) → motive (j+2))
    (j : Nat) : motive j := by
  suffices h : motive j ∧ motive (j+1) from h.1
  induction j with
  | zero => exact ⟨zero,one⟩
  | succ j ih => exact ⟨ih.2, more j ih.1 ih.2⟩

variable {s : History} {n : Nat}
theorem col_ok (h : West n s) (j t : Nat) (hj : j ≤ n+t) : col s j t = s t j := by
  induction j using twoStep generalizing t with
  | zero => rfl
  | one =>
    have hn := h.pos
    have e := h.step t 0 (by omega)
    simp [col,tip,e,rule]
  | more j ih ih' =>
    rw [col, ih' (t+1) (by omega), ih' t (by omega), ih t (by omega),
        h.step t (j+1) (by omega)]
    simp [rule]

theorem copy_col (s : History) (j t p : Nat)
    (a : ∀ i, t ≤ i → i ≤ t+j → tip s (i+p) = tip s i) :
    col s j (t+p) = col s j t := by
  induction j using twoStep generalizing t with
  | zero => exact a t (by omega) (by omega)
  | one =>
    rw [col,col,show t+p+1=t+1+p by omega, a (t+1) (by omega) (by omega)]
  | more j ih ih' =>
    rw [col,col,show t+p+1=t+1+p by omega, ih' (t+1) (fun i l r => a i (by omega) (by omega)),
        ih' t (fun i l r => a i l (by omega)), ih t (fun i l r => a i l (by omega))]

def lane (s : History) (n k t : Nat) := col s (n+t+k) t

theorem lanes_start (h : West n s) (t : Nat) :
    lane s n 0 t = true ∧ lane s n 1 t = tip s t := by
  have hn := h.pos
  have a := col_ok h (n+t) t (by omega)
  rw [h.seam] at a
  have b := col_ok h (n+t) (t+1) (by omega)
  rw [h.feed] at b
  refine ⟨a,?_⟩
  unfold lane
  generalize e : n+t = i at *
  cases i with
  | zero => omega
  | succ i => rw [col, b, a]; simp

theorem lane_step (s : History) (n k t : Nat) :
    lane s n (k+2) t =
    xor (lane s n k (t+1)) (lane s n k t || lane s n (k+1) t) := by
  unfold lane
  rw [show n+t+(k+2)=n+t+k+2 by omega, col,show n+(t+1)+k=n+t+k+1 by omega,
      show n+t+(k+1)=n+t+k+1 by omega,Bool.or_comm]

/-- Even a finite agreement on the indicated interval forces the two returns. -/
theorem square_window (h : West n s) (t p : Nat)
    (a : ∀ i, t ≤ i → i ≤ 2*t+n+p+1 → tip s (i+p) = tip s i) :
    lane s n p t = true ∧ lane s n (p+1) t = tip s t := by
  have b := lanes_start h (t+p)
  unfold lane at *
  rw [a t (by omega) (by omega)] at b
  rw [← copy_col s (n+t+p) t p (fun i l r => a i l (by omega)),
      ← copy_col s (n+t+(p+1)) t p (fun i l r => a i l (by omega))]
  simpa only [Nat.add_zero, Nat.add_assoc] using b

theorem lane_two (h : West n s) (t : Nat) : lane s n 2 t = false := by
  rw [lane_step s n 0, (lanes_start h (t+1)).1, (lanes_start h t).1]
  simp

theorem lane_three (h : West n s) (t : Nat) :
    lane s n 3 t = xor (tip s (t+1)) (tip s t) := by
  rw [lane_step s n 1, (lanes_start h (t+1)).2, (lanes_start h t).2, lane_two h t]
  simp

/-- Lanes 2 and 3 lose a simultaneous complementation. Every later lane
    is determined by them. -/
theorem loses_sign (h : West n s) (k t q : Nat)
    (a : ∀ i, t ≤ i → i ≤ t+k → tip s (i+q) = !(tip s i)) :
    lane s n (k+2) (t+q) = lane s n (k+2) t := by
  induction k using twoStep generalizing t with
  | zero => rw [lane_two h,lane_two h]
  | one =>
    rw [lane_three h,lane_three h,show t+q+1=t+1+q by omega,
        a (t+1) (by omega) (by omega),a t (by omega) (by omega)]
    cases tip s t <;> cases tip s (t+1) <;> decide
  | more k ih ih' =>
    rw [lane_step s n (k+2),lane_step s n (k+2),show t+q+1=t+1+q by omega,
        ih (t+1) (fun i l r => a i (by omega) (by omega)),ih t (fun i l r => a i l (by omega)),
        show k+2+1=k+1+2 by omega, ih' t (fun i l r => a i l (by omega))]

theorem no_complement_window (h : West n s) (t q : Nat) (hq : 0 < q) :
    ¬ (∀ i, t ≤ i → i ≤ 2*t+n+5*q+1 → tip s (i+q) = !(tip s i)) := by
  intro a
  have e (u : Nat) (l : t ≤ u) (r : u ≤ t+q) :
      lane s n (2*q+1) u = tip s u := by
    refine (square_window h u (2*q) ?_).2
    intro i li ri
    rw [show i+2*q=i+q+q by omega,a (i+q) (by omega) (by omega),a i (by omega) (by omega)]
    simp
  have b := loses_sign h (2*q-1) t q (fun i l r => a i l (by omega))
  rw [show 2*q-1+2=2*q+1 by omega, e (t+q) (by omega) (by omega),
      e t (by omega) (by omega),a t (by omega) (by omega)] at b
  revert b
  cases tip s t <;> decide

theorem no_eventual_antiperiod (h : West n s) (t q : Nat) (hq : 0 < q) :
    ¬ (∀ i, t ≤ i → tip s (i+q) = !(tip s i)) :=
  fun a => no_complement_window h t q hq (fun i l _ => a i l)

end Ruliology.CellularAutomata.Rule30GrowingRing
