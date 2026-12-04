import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30FeedbackErasure
import DamageReadout

/-! Physical steps used to charge western quiet time. The probability
    estimates and the count over successive records are in quiet-waits.md. -/
namespace QuietOccupation

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30ControlledResponse Rule30FeedbackErasure Rule30ZeroBoundaryBarriers

private theorem left_sync : ∀ w l a b e f : Bool,
    rule l a e = false → rule l b f = false → rule w l a = rule w l b := by decide

/-- At the successor row the record is common white and its eastern neighbour
    differs. There was no simultaneous western gain and the record reactivates. -/
theorem white_reactivates (x y : Int → Bool) (j : Int)
    (outer : x (j-2) = y (j-2)) (ahead : x (j-1) = y (j-1))
    (whiteX : evol x 1 j = false) (whiteY : evol y 1 j = false)
    (east : evol x 1 (j+1) ≠ evol y 1 (j+1)) :
    evol x 1 (j-1) = evol y 1 (j-1) ∧ evol x 2 j ≠ evol y 2 j := by
  have common : evol x 1 (j-1) = evol y 1 (j-1) := by
    change rule (x (j-1)) (x j) (x (j+1)) = false at whiteX
    change rule (y (j-1)) (y j) (y (j+1)) = false at whiteY
    rw [← ahead] at whiteY
    simp only [evol, show j-1-1 = j-2 by omega, show j-1+1 = j by omega]
    rw [← outer, ← ahead]
    exact left_sync _ _ _ _ _ _ whiteX whiteY
  refine ⟨common, ?_⟩
  change rule (evol x 1 (j-1)) (evol x 1 j) (evol x 1 (j+1)) ≠
    rule (evol y 1 (j-1)) (evol y 1 j) (evol y 1 (j+1))
  rw [common, whiteX, whiteY]
  revert east
  cases evol y 1 (j-1) <;> cases evol x 1 (j+1) <;> cases evol y 1 (j+1) <;> decide

def damage (x y : Int → Bool) (t : Nat) (j : Int) := xor (evol x t j) (evol y t j)

private theorem xor_rule (l a r k b s : Bool) :
    xor (xor (rule l a r) (rule k b s)) (xor l k) = xor (a || r) (b || s) := by
  cases l <;> cases a <;> cases r <;> cases k <;> cases b <;> cases s <;> decide

/-- The difference of two successive damage readings on an eastern ray
    is the difference of the two physical OR gates on its western side. -/
theorem damage_toggle (x y : Int → Bool) (t : Nat) (j : Int) :
    xor (damage x y (t+1) j) (damage x y t (j-1)) =
      xor (evol x t j || evol x t (j+1)) (evol y t j || evol y t (j+1)) :=
  xor_rule _ _ _ _ _ _

/-- With different eastern inputs, flipping both centre bits exchanges
    the two possible gate-difference outcomes. -/
theorem fresh_gate (a b r s : Bool) (h : r ≠ s) :
    xor ((!a) || r) ((!b) || s) = !(xor (a || r) (b || s)) := by
  revert h
  cases a <;> cases b <;> cases r <;> cases s <;> decide

private theorem other_value : ∀ a b : Bool, a ≠ b → b = !a := by decide

/-- At any depth, the two completions of the common western pivot give
    opposite physical damage toggles when the eastern neighbours differ.
    The eastern tails of the two histories can be fixed arbitrarily. -/
theorem physical_pairing {x x' y y' : Int → Bool} {p : Int}
    (hx : DamageReadout.Edge x x' p) (hy : DamageReadout.Edge y y' p)
    (t : Nat) (j : Int) (position : j = p+t)
    (heard : evol x t (j+1) ≠ evol y t (j+1)) :
    xor (damage x' y' (t+1) j) (damage x' y' t (j-1)) =
      !(xor (damage x y (t+1) j) (damage x y t (j-1))) := by
  subst j
  obtain ⟨neX, eastX⟩ := DamageReadout.moving_edge hx t
  obtain ⟨neY, eastY⟩ := DamageReadout.moving_edge hy t
  rw [damage_toggle, damage_toggle, ← eastX (p+t+1) (by omega),
    ← eastY (p+t+1) (by omega), other_value _ _ neX, other_value _ _ neY]
  exact fresh_gate _ _ _ _ heard

private theorem cone_congr (x y : Int → Bool) (t : Nat) (j : Int)
    (h : ∀ p, j-(t:Int) ≤ p → p ≤ j+t → x p = y p) :
    evol x t j = evol y t j := by
  induction t generalizing j with
  | zero => exact h j (by omega) (by omega)
  | succ t ih =>
    change rule _ _ _ = rule _ _ _
    rw [ih (j-1) (fun p lo hi => h p (by omega) (by omega)),
      ih j (fun p lo hi => h p (by omega) (by omega)),
      ih (j+1) (fun p lo hi => h p (by omega) (by omega))]

/-- Lowry's erased first right column, allowing every common west with
    the prescribed white centre. -/
theorem erased_head (left : Int → Bool) (white : left 0 = false) (t : Nat) :
    evol (splice left (word [true])) t 1 =
      evol (splice left (word [true,true])) t 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    have h := (feedback_left_equal (first_left_equal left)
      (first_right_sameResponse left white) t).2
    have he := (sameResponse_observe h).1
    change evol (evol (splice left (word [true])) 1) t 1 =
      evol (evol (splice left (word [true,true])) 1) t 1 at he
    simpa only [evol_restart, Nat.add_comm 1 t] using he

/-- A finite eastern cylinder suffices for a delay through any chosen H.
    The flip is at 2, the observer at 1, and every unobserved cell beyond
    the right endpoint may be filled arbitrarily in either copy. -/
theorem erased_through (x y left : Int → Bool) (H : Nat) (white : left 0 = false)
    (hx : ∀ p, 1-(H:Int) ≤ p → p ≤ 1+H → x p = splice left (word [true]) p)
    (hy : ∀ p, 1-(H:Int) ≤ p → p ≤ 1+H → y p = splice left (word [true,true]) p) :
    ∀ t ≤ H, evol x t 1 = evol y t 1 := by
  intro t ht
  rw [cone_congr x _ t 1 (fun p lo hi => hx p (by omega) (by omega)),
    cone_congr y _ t 1 (fun p lo hi => hy p (by omega) (by omega))]
  exact erased_head left white t

private def coinWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (coinWords n).map (false :: ·) ++ (coinWords n).map (true :: ·)

/-- In the right-half dynamics use black at a mismatching head and the given
    coin otherwise. A new coin is supplied at every tick. -/
def force (x y : State) : List Bool → List Bool
  | [] => []
  | c :: cs =>
    let b := if x 0 = y 0 then c else true
    b :: force (step b x) (step b y) cs

def trials (x y : State) : List Bool → Nat
  | [] => 0
  | b :: bs => (if x 0 = y 0 then 0 else 1) + trials (step b x) (step b y) bs

def silent (x y : State) : List Bool → Bool
  | [] => true
  | b :: bs => (decide (x 0 = y 0) || b) && silent (step b x) (step b y) bs

/-- K83.B's finite likelihood on the kit's driven right halves. A surviving
    wall word with m mismatches has exactly 2^m raw fair-coin preimages. -/
theorem forcing_fibre (x y : State) (w : List Bool) :
    (coinWords w.length).countP (fun raw => force x y raw == w) =
      if silent x y w then 2 ^ trials x y w else 0 := by
  induction w generalizing x y with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, coinWords, List.countP_append, List.countP_map,
      Function.comp_def, force]
    by_cases h : x 0 = y 0 <;> cases b <;>
      simp [h, silent, trials, ih, Nat.pow_succ, Nat.pow_add, Nat.two_mul]
    split <;> simp_all

/-- With no gate mismatch the forced and ordinary histories use the same
    wall word. This isolates the delay before the first contact. -/
theorem zero_trials (x y : State) (raw : List Bool) :
    (trials x y (force x y raw) = 0 ↔ trials x y raw = 0) ∧
    (trials x y raw = 0 → force x y raw = raw) := by
  induction raw generalizing x y with
  | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
  | cons b bs ih =>
    by_cases h : x 0 = y 0
    · obtain ⟨hz, hw⟩ := ih (step b x) (step b y)
      simpa [force, trials, h] using And.intro hz hw
    · simp [force, trials, h]

end QuietOccupation
