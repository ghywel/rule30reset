module
public import Pivotal
public import Ruliology.CellularAutomata.Rule30PeriodicRightPreimage

/-!
# The last disagreement before a complete merger

At the first complete merger the preceding strict exterior is black
everywhere. This uses only the seed's exterior and left permutivity.
Molina's right-preimage bound then supplies a period from site one.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
open Rule30Jen Rule30Realization

private theorem blank (t : Nat) (j : Int) (a : (t:Int) < j) : cell t j = false := by
  induction t generalizing j with
  | zero => simp [cell,show j ≠ 0 by omega]
  | succ t ih =>
    rw [cell,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

private theorem leftUnique {f g : Int → Bool} (common : ∀ j, evol f 1 j = evol g 1 j)
    {b : Int} (east : ∀ j, b ≤ j → f j = g j) : ∀ j, f j = g j := by
  have extend (n : Nat) (k : Int) (le : b ≤ k+n) : f k = g k := by
    induction n generalizing k with
    | zero => exact east _ (by omega)
    | succ n ih =>
      have h := common (k+1)
      change rule (f (k+1-1)) (f (k+1)) (f (k+1+1)) =
        rule (g (k+1-1)) (g (k+1)) (g (k+1+1)) at h
      rw [show k+1-1=k by omega,ih (k+1) (by omega),ih (k+1+1) (by omega)] at h
      exact (by decide : ∀ a b c d : Bool, rule a c d = rule b c d → a=b) _ _ _ _ h
  exact fun j => extend (b-j).toNat j (by omega)

theorem lastBlack {x : Int → Bool} {t : Nat}
    (merge : ∀ j, evol x (t+1) j = cell (t+1) j)
    (diff : ∃ j, evol x t j ≠ cell t j) :
    ∀ j : Int, (t:Int) < j → evol x t j = true := by
  have zero (j : Int) (h : (t:Int) < j) :
      rule (evol x t j) (evol x t (j+1)) (evol x t (j+1+1)) = false := by
    have k := (merge (j+1)).trans (blank (t+1) (j+1) (by omega))
    rw [evol,show j+1-1=j by omega] at k
    exact k
  have next (j : Int) (h : (t:Int) < j) : evol x t j = evol x t (j+1) :=
    (by decide : ∀ a b c d : Bool, rule a b c = false → rule b c d = false → a=b)
      _ _ _ _ (zero j h) (zero (j+1) (by omega))
  intro j h
  cases e : evol x t j with
  | true => rfl
  | false =>
    have tail (n : Nat) : evol x t (j+n) = false := by
      induction n with
      | zero => simpa using e
      | succ n ih =>
        rw [show j+↑(n+1:Nat)=j+n+1 by omega, ←next _ (by omega)]
        exact ih
    have same : ∀ i, j ≤ i → evol x t i = cell t i := by
      intro i g
      rw [blank _ _ (by omega)]
      exact (show evol x t i = evol x t (j+↑(i-j).toNat) by
        rw [show j+↑(i-j).toNat=i by omega]).trans (tail _)
    obtain ⟨i,b⟩ := diff
    exact (b (leftUnique (f:=evol x t) (g:=cell t) merge same i)).elim

/-- If an eastern launch first merges with the seed at T=d+2, its
entire strict east is periodic with period dividing 3·2^d. -/
theorem mergePeriod {a : East} {d : Nat}
    (merge : ∀ j, evol (launch a) (d+1+1) j = cell (d+1+1) j)
    (diff : ∃ j, evol (launch a) (d+1) j ≠ cell (d+1) j) :
    ∀ i, a (i+3*2^d) = a i := by
  have k := Rule30PeriodicRightPreimage.black_image_ancestry (x:=launch a)
    d ((d:Int)+2) (fun j h => lastBlack merge diff j (by omega))
  intro i
  have e := k ((i:Int)+1) (by omega)
  rw [launch, launch,ite_eq_left (by omega),ite_eq_left (by omega)] at e
  rwa [show ((i:Int)+1+↑(3*2^d:Nat)).toNat-1=i+3*2^d by omega,
    show ((i:Int)+1).toNat-1=i by omega] at e

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
