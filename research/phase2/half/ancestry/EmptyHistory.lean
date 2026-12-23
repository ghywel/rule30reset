module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-! Three observations of white staying white determine a finite Rule 30 row. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EmptyHistory
open Rule30Jen Rule30Realization

abbrev Row := Int → Bool

def step (x : Row) (i : Int) := rule (x (i-1)) (x i) (x (i+1))
def empty (x : Row) (i : Int) := !x i && !step x i
def masks (x : Row) (i : Int) :=
  (empty x i, empty (step x) i, empty (step (step x)) i)

def obs (a b c d e f g : Bool) : Bool × Bool × Bool :=
  let u := rule a b c
  let v := rule b c d
  let w := rule c d e
  let s := rule d e f
  let t := rule e f g
  let p := rule u v w
  let q := rule v w s
  let r := rule w s t
  (!d && !w, !w && !q, !q && !rule p q r)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem read (a b c d e f g h i E F G H I : Bool)
    (l : obs a b c d e f g = obs a b c d E F G)
    (m : obs b c d e f g h = obs b c d E F G H)
    (r : obs c d e f g h i = obs c d E F G H I) :
    e = E := by
  revert a b c d e f g h i E F G H I
  decide +kernel

theorem masks_eq (x : Row) (j : Int) :
    masks x j = obs (x (j-3)) (x (j-2)) (x (j-1)) (x j)
      (x (j+1)) (x (j+2)) (x (j+3)) := by
  simp +arith [masks, empty, step, obs]

theorem read_site (x y : Row) (j : Int)
    (ha : x (j-4) = y (j-4)) (hb : x (j-3) = y (j-3))
    (hc : x (j-2) = y (j-2)) (hd : x (j-1) = y (j-1))
    (hl : masks x (j-1) = masks y (j-1))
    (hm : masks x j = masks y j)
    (hr : masks x (j+1) = masks y (j+1)) :
    x j = y j := by
  rw [masks_eq, masks_eq] at hl hm hr
  simp +arith only at ha hb hc hd hl hm hr
  simp only [ha,hb,hc,hd] at hl hm hr
  exact read _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hm hr

/-- A shared western tail supplies the decoder's starting bits. -/
theorem from_left (x y : Row) (lo : Int) (left : ∀ i, i < lo → x i = y i)
    (h : ∀ i, masks x i = masks y i) : x = y := by
  have aux (n : Nat) : ∀ j : Int, j < lo + n → x j = y j := by
    induction n with
    | zero => intro j hj; exact left j (by omega)
    | succ n ih =>
      intro j hj
      exact read_site x y j (ih _ (by omega)) (ih _ (by omega))
        (ih _ (by omega)) (ih _ (by omega)) (h _) (h _) (h _)
  funext i
  exact aux (i-lo+1).toNat i (by omega)

private theorem cancel (a b c d : Bool) (h : rule a c d = rule b c d) : a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]

theorem undo (x y : Row) (hi : Int) (right : ∀ i, hi < i → x i = y i)
    (h : step x = step y) : x = y := by
  have aux (n : Nat) : ∀ j : Int, hi - n < j → x j = y j := by
    induction n with
    | zero => intro j hj; exact right j (by omega)
    | succ n ih =>
      intro j hj
      have e := congrFun h (j+1)
      unfold step at e
      rw [show j+1-1=j by omega, ih (j+1) (by omega), ih (j+1+1) (by omega)] at e
      exact cancel _ _ _ _ e
  funext i
  exact aux (hi-i+1).toNat i (by omega)

/-- Three consecutive masks at any later date separate all configurations
    which originally differed in a bounded interval. -/
theorem history (x y : Row) (lo hi : Int) (t : Nat)
    (outside : ∀ i, i < lo ∨ hi < i → x i = y i)
    (h : ∀ i, masks (evol x t) i = masks (evol y t) i) : x = y := by
  have tails (n : Nat) : ∀ i : Int, i < lo - n ∨ hi + n < i →
      evol x n i = evol y n i := by
    induction n with
    | zero => intro i hi'; exact outside i (by omega)
    | succ n ih =>
      intro i hi'
      rw [evol, evol, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
  have back (n : Nat) (same : evol x n = evol y n) : x = y := by
    induction n with
    | zero => exact same
    | succ n ih =>
      apply ih
      apply undo _ _ (hi+n) (fun i hj => tails n i (.inr hj))
      funext i
      have e := congrFun same i
      rw [evol, evol] at e
      exact e
  exact back t (from_left _ _ (lo-t) (fun i hj => tails t i (.inl hj)) h)

end Ruliology.CellularAutomata.Rule30EmptyHistory
