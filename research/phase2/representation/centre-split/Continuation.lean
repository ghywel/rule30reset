import Visibility
import Stripe

/-!
# An invisible departure can be hidden for ever with an unrestricted west

The modified row here can have an infinite western tail. The one-tick
construction in Visibility.hidden keeps every other western cell unchanged.
We do not impose the single-seed constraint on alternative completions.
-/
namespace SplitForecast.Visibility
open Recurrent

variable {x y z : Film} {d : Nat}

/-- Under centre agreement the first differing western bit and the first
differing OR input have the same zero-based index. -/
theorem digit_iff (hx : Rule x) (hz : Rule z) (p : Prefix (west x) (west z) d)
    (c : Agree x z (d+1)) : west x d = west z d ↔ gate x d = gate z d := by
  have a := (front hx hz p (fun t ht => c t (by omega)) d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at a
  have b := c (d+1) (by omega)
  rw [hx,hz,show (0:Int)-1 = -1 by decide] at b
  change (x d (-1) ^^ gate x d) = (z d (-1) ^^ gate z d) at b
  rw [← a]
  revert b
  cases x d (-1) <;> cases z d (-1) <;> cases gate x d <;> cases gate z d <;> decide

theorem prefix_iff (hx : Rule x) (hz : Rule z) (c : Agree x z d) :
    Prefix (west x) (west z) d ↔ Prefix (gate x) (gate z) d := by
  induction d with
  | zero => simp [Prefix]
  | succ n ih =>
    refine ⟨fun p => (fits_of_prefix hx hz p c).2.2,?_⟩
    intro p
    have w := (ih (fun t ht => c t (by omega))).mpr (fun t ht => p t (by omega))
    intro t ht
    by_cases h : t < n
    · exact w t h
    rw [show t=n by omega]
    exact (digit_iff hx hz w c).mpr (p n (by omega))

/-- The east runs forward from y's row zero with x's pin. -/
private def right (x y : Film) : Film
  | 0 => fun i => if i = 0 then x 0 0 else y 0 i
  | t+1 => fun i => if i = 0 then x (t+1) 0 else
      right x y t (i-1) ^^ (right x y t i || right x y t (i+1))

private theorem pin (t : Nat) : right x y t 0 = x t 0 := by
  cases t <;> simp [right]

/-- Solve for the left parent, one spatial column at a time. -/
private def solve (x y : Film) : Nat → Nat → Bool
  | 0 => fun t => x t 0
  | 1 => fun t => x (t+1) 0 ^^ (x t 0 || right x y t 1)
  | j+2 => fun t => solve x y (j+1) (t+1) ^^ (solve x y (j+1) t || solve x y j t)

private def extend (x y : Film) : Film :=
  fun t i => if 0 ≤ i then right x y t i else solve x y (-i).toNat t

private theorem extneg (t j : Nat) : extend x y t (-(j:Int)) = solve x y j t := by
  cases j with
  | zero => simp [extend,solve,pin]
  | succ j =>
    rw [extend,ite_eq_right (by omega),show (-(-(↑(j+1):Int))).toNat = j+1 by omega]

private theorem twice (u b : Bool) : u = ((u ^^ b) ^^ b) := by cases b <;> simp

private theorem extRule : Rule (extend x y) := by
  intro t i
  by_cases h : 0 < i
  · simp only [extend,ite_eq_left (show 0 ≤ i by omega), ite_eq_left (show 0 ≤ i-1 by omega),
      ite_eq_left (show 0 ≤ i+1 by omega)]
    simp only [right,ite_eq_right (show i ≠ 0 by omega)]
  rw [show i = -((↑(-i).toNat):Int) by omega]
  generalize (-i).toNat = j
  cases j with
  | zero =>
    change extend x y (t+1) 0 = (extend x y t (-1) ^^
      (extend x y t 0 || extend x y t 1))
    simp only [extend,show (0:Int) ≤ 0 by decide,show (0:Int) ≤ 1 by decide,
      show ¬ (0:Int) ≤ -1 by decide,ite_true,ite_false,pin]
    change x (t+1) 0 = (solve x y 1 t ^^ (x t 0 || right x y t 1))
    rw [solve]; exact twice _ _
  | succ j =>
    rw [show -(↑(j+1):Int)-1 = -(↑(j+2):Int) by omega,
        show -(↑(j+1):Int)+1 = -(j:Int) by omega,
        extneg,extneg,extneg,extneg]
    conv => rhs; lhs; rw [solve]
    exact twice _ _

private theorem agree_right (hy : Fits x y d) :
    ∀ t ≤ d, ∀ i : Int, 0 ≤ i → extend x y t i = y t i := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    by_cases v : i = 0
    · subst i; simpa [extend,pin] using hy.1 0 (by omega)
    simp [extend,right,hi,v]
  | succ t ih =>
    intro ht i hi
    by_cases v : i = 0
    · subst i; simpa [extend,pin] using hy.1 (t+1) ht
    rw [extRule,hy.2.1 t ht i (by omega),ih (by omega) (i-1) (by omega),
      ih (by omega) i hi,ih (by omega) (i+1) (by omega)]

/-- No future pin information at any depth can repair an ambiguous bit,
unless some restriction on possible completions is used. -/
theorem forever (hx : Rule x) :
    ¬ Visible x d ↔ ∃ z, Rule z ∧ Departure (west x) (west z) d ∧ ∀ t, x t 0 = z t 0 := by
  constructor
  · intro h
    have nf := mt (visible_iff hx).mpr h
    unfold Forced at nf
    obtain ⟨y,h⟩ := Classical.not_forall.mp nf
    have hy := Classical.byContradiction (fun n => h (fun f => (n f).elim)) (p := Fits x y d)
    have eq (t : Nat) (ht : t ≤ d) : gate (extend x y) t = gate y t := by
      rw [gate,agree_right hy t ht 0 (by omega),agree_right hy t ht 1 (by omega)]
      rfl
    have c (t : Nat) : x t 0 = extend x y t 0 := by simp [extend,pin]
    have p : Prefix (west x) (west (extend x y)) d :=
      (prefix_iff hx extRule (fun t _ => c t)).mpr
        (fun t ht => (hy.2.2 t ht).trans (eq t (by omega)).symm)
    refine ⟨extend x y,extRule,⟨p,fun a => h (fun _ => ?_)⟩,c⟩
    exact ((digit_iff hx extRule p (fun t _ => c t)).mp a).trans (eq d (by omega))
  · rintro ⟨z,hz,p,c⟩ v
    exact p.2 (v z hz p.1 (fun t _ => c t))

/-- In particular a deep departure from 1010… has a *white* but visible
arrival. Any compatible west gives exactly the same eight black inputs. -/
theorem stripe_visible (hx : Rule x) (h : Stripe.Departure x (-1) d) (hd : 9 ≤ d) :
    x d 0 = false ∧ Visible x d := by
  refine ⟨(Stripe.white_rise hx h hd).1 d hd (by omega),?_⟩
  intro z hz p c
  have old (u : Nat) (hu : u < d) : x u (-1) = true :=
    (Stripe.first_end hx h).1 u (by omega) hu
  have ctr : Agree x z d := fun t ht => c t (by omega)
  have inputs (u : Nat) (a : d-9 ≤ u) (b : u < d-9+8) : z u (-1) = true :=
    ((front hx hz p ctr u (by omega)).1 (-1) (by omega) (by omega)).symm.trans (old u (by omega))
  have sx := (Stripe.shield hx (-1) (d-9) (fun u _ b => old u (by omega))).2
  have sz := (Stripe.shield hz (-1) (d-9) inputs).2
  rw [show d-9+9=d by omega,show (-1:Int)+2=1 by decide] at sx sz
  exact (digit_iff hx hz p c).mpr (by simp [gate,sx,sz])

end SplitForecast.Visibility
