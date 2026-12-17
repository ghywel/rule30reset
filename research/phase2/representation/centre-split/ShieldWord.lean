import Stripe

/-!
# A western stripe fixes an eastern window and preserves western differences

The eastern part restates the kit's black shield with a spatial hypothesis.
For the western part, two films may have completely different pins and eastern
halves. The black site −1 makes their two inputs from the pin irrelevant
while the stripe lasts. A first western disagreement travels exactly one
place toward the centre on every step.
-/

namespace SplitForecast.Stripe

/-- K initial western digits, measured from site −1. No mismatch is required. -/
def Prefix (x : Film) (K : Nat) : Prop :=
  ∀ j : Nat, j < K → x 0 (-1-(j:Int)) = stripe j

variable {x y : Film} {K h m : Nat}

theorem stripe_at (hx : Rule x) (a : Prefix x K) :
    ∀ t j : Nat, t+j < K → x t (-1-(j:Int)) = stripe j := by
  intro t
  induction t with
  | zero => simpa [Prefix] using a
  | succ t ih =>
    intro j hj
    rw [hx,show -1-(j:Int)-1 = -1-↑(j+1) by omega,ih (j+1) (by omega),ih j (by omega)]
    cases j with
    | zero => simp [stripe]
    | succ j =>
      rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,ih j (by omega)]
      unfold stripe
      grind

theorem pinned (hx : Rule x) (a : Prefix x K) : ∀ t < K, x t (-1) = true := by
  intro t ht
  simpa [stripe] using stripe_at hx a t 0 (by omega)

/-- Starting a black pair of columns extends the alternating shield. -/
private theorem advance_pair (hx : Rule x) {q t : Nat} (ht : 9*(q+1) ≤ t)
    (h : ∀ u, 9*q ≤ u → u < t → x u (-1+2*(q:Int)) = true) :
    x t (2*(q:Int)) = false ∧ x t (2*(q:Int)+1) = true := by
  have a := shield hx (-1+2*(q:Int)) (t-9) (fun u hu hu' => h u (by omega) (by omega))
  rwa [show t-9+9=t by omega, show -1+2*(q:Int)+1=2*(q:Int) by omega,
       show -1+2*(q:Int)+2=2*(q:Int)+1 by omega,
       h (t-9+8) (by omega) (by omega)] at a

/-- The first 2m sites starting at zero are fixed at tick K. -/
theorem pinned_strip (hx : Rule x) (a : Prefix x K) (wide : 9*m ≤ K) :
    ∀ i : Nat, i < 2*m → x K (i:Int) = decide (i%2 = 1) := by
  have black : ∀ q t : Nat, 9*q ≤ t → t < K → x t (-1+2*(q:Int)) = true := by
    intro q
    induction q with
    | zero => exact fun t _ ht => pinned hx a t ht
    | succ q ih =>
      intro t ht hu
      rw [show -1+2*(↑(q+1):Int)=2*(q:Int)+1 by omega]
      exact (advance_pair (q:=q) hx ht (fun u h h' => ih u h (by omega))).2
  intro i hi
  obtain ⟨e,f⟩ := advance_pair (t:=K) (q:=i/2) hx (by omega) (black (i/2))
  by_cases p : i%2 = 1
  · rw [decide_eq_true p]
    rwa [show 2*(↑(i/2):Int)+1 = i by omega] at f
  · rw [decide_eq_false p]
    rwa [show 2*(↑(i/2):Int) = i by omega] at e

private theorem same_triangle (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ t ≤ K, ∀ j : Nat, t+j < K+h → x t (-1-(j:Int)) = y t (-1-(j:Int)) := by
  intro t
  induction t with
  | zero => intro _; simpa using hw
  | succ t ih =>
    intro ht j hj
    rw [hx,hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega,
      ih (by omega) (j+1) (by omega)]
    cases j with
    | zero =>
      simp [pinned hx a t ht,pinned hy b t ht]
    | succ j =>
      rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,ih (by omega) j (by omega),
          ih (by omega) (j+1) (by omega)]

theorem west_same (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ j : Nat, j < h → x K (-1-(j:Int)) = y K (-1-(j:Int)) :=
  fun j hj => same_triangle hx hy a b hw K (by omega) j (by omega)

theorem west_diff (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)))
    (hd : x 0 (-1-↑(K+h)) ≠ y 0 (-1-↑(K+h))) :
    x K (-1-(h:Int)) ≠ y K (-1-(h:Int)) := by
  have keep : ∀ p q r : Bool, p ≠ q → (p ^^ r) ≠ (q ^^ r) := by decide
  have same := same_triangle hx hy a b hw
  have front : ∀ t ≤ K, ∀ j : Nat, t+j = K+h → x t (-1-(j:Int)) ≠ y t (-1-(j:Int)) := by
    intro t
    induction t with
    | zero =>
      intro _ j hj
      rw [show j=K+h by omega]
      exact hd
    | succ t ih =>
      intro ht j hj
      rw [hx,hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega]
      have g : (x t (-1-(j:Int)) || x t (-1-(j:Int)+1)) =
          (y t (-1-(j:Int)) || y t (-1-(j:Int)+1)) := by
        cases j with
        | zero => simp [pinned hx a t ht,pinned hy b t ht]
        | succ j =>
          rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,same t (by omega) j (by omega),
              same t (by omega) (j+1) (by omega)]
      rw [g]
      exact keep _ _ _ (ih (by omega) (j+1) (by omega))
  exact front K (by omega) h rfl

end SplitForecast.Stripe
