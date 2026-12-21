module

public import Ruliology.CellularAutomata.Rule30Prize

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen

/-- Two responses of the first gate recover its right input. If the right input
is black, the next gate recovers the middle input. -/
private theorem recover_pair (b c d b' c' d' : Bool)
    (first : (b || c) = (b' || c')) (flipped : (!b || c) = (!b' || c'))
    (next : rule b c d = rule b' c' d') : b = b' ∧ c = c' := by
  cases b <;> cases c <;> cases b' <;> cases c' <;> simp_all [rule]

/-- Back up one tick in a family of rows indexed by all suffixes. At each
step the bit one site ahead can be flipped while the bit two sites ahead
stays put in both histories. This identifies the old row up to the boundary
and the OR across that boundary. At time zero only the OR is needed. -/
theorem back (t : Nat) (X Y : (Nat → Bool) → Int → Bool)
    (center : ∀ w, X w 0 = Y w 0)
    (step : ∀ w, ∀ i : Nat, i < t+1 →
      rule (X w i) (X w (i+1)) (X w (i+2)) = rule (Y w i) (Y w (i+1)) (Y w (i+2)))
    (flip : ∀ w, ∀ i : Nat, i < t → ∃ v,
      X v (i+1) = !X w (i+1) ∧ Y v (i+1) = !Y w (i+1) ∧
      X v (i+2) = X w (i+2) ∧ Y v (i+2) = Y w (i+2)) :
    (∀ w, ∀ i : Nat, i ≤ t → X w i = Y w i) ∧
    (1 ≤ t → ∀ w, X w (t+1) = Y w (t+1)) ∧
    (∀ w, (X w (t+1) || X w (t+2)) = (Y w (t+1) || Y w (t+2))) := by
  have pair (i : Nat) (hi : i < t) (h : ∀ w, X w i = Y w i) (w : Nat → Bool) :
      X w (i+1) = Y w (i+1) ∧ X w (i+2) = Y w (i+2) := by
    obtain ⟨v, bx, by', cx, cy⟩ := flip w i hi
    have a := step w i (by omega)
    have b := step v i (by omega)
    have c := step w (i+1) (by omega)
    rw [h w] at a
    rw [h v, bx, by', cx, cy] at b
    push_cast at c
    rw [show (i:Int)+1+1 = i+2 by omega] at c
    exact recover_pair _ _ _ _ _ _ (Bool.xor_right_inj.mp a) (Bool.xor_right_inj.mp b) c
  have inner (i : Nat) (hi : i ≤ t) : ∀ w, X w i = Y w i := by
    induction i with
    | zero => exact center
    | succ i ih =>
      intro w
      exact (pair i (by omega) (ih (by omega)) w).1
  refine ⟨fun w i hi => inner i hi w, ?_, ?_⟩
  · intro ht w
    have a := (pair (t-1) (by omega) (inner _ (by omega)) w).2
    rwa [show ((t-1 : Nat):Int)+2 = t+1 by omega] at a
  · intro w
    have a := step w t (by omega)
    rw [inner t (by omega) w] at a
    exact Bool.xor_right_inj.mp a

end Ruliology.CellularAutomata.Rule30SharpPrefix
