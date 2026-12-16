import Margin

/-! One-column version. Count 11 starting on even ticks minus 11 starting
on odd ticks at site +1. The ordinary excess must follow twice this count
when measured as 2·ones − N, up to a fixed additive constant. -/
namespace OrdinaryMargin
open Ruliology.CellularAutomata Rule30Jen Rule30AlternatingArrivals OnePhase

def doubles (N : Nat) := East.total East.kick N
def residual (N : Nat) : Int := 2*(ones N : Int) - N - 2*doubles N

private theorem start11 (t : Nat) :
    East.kick t = if cell t 0 then 0 else
        if t%2=1 then -((cell t 1).toNat : Int) else (cell t 1).toNat := by
  change East.signed (!East.odd t) (cell t 1 && rule (cell t 0) (cell t 1) (cell t 2)) = _
  cases cell t 0 <;> cases cell t 1 <;> cases cell t 2 <;>
    simp [East.signed,East.odd,SecondReading.bit,rule] <;> split <;> simp_all

theorem locked_pair {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k) :
    residual (W T (k+1)) = residual (W T k) := by
  have f := split_pair h k hk
  have o := orient T (W T k)
  have p := orient T (W T k+2)
  have u := bstep T k
  unfold B at u
  have b : cell (W T k+1) 0 = true := by
    rw [show W T k+1=T+2*(k+1) by unfold W; omega]
    exact (h (k+1)).1
  have a : cell (W T k) 0 = false := (h k).2
  change hits T k + (cell (W T k) 1).toNat = 1 at f
  unfold residual doubles
  rw [show W T (k+1) = W T k+2 by unfold W; omega] at u ⊢
  rw [East.total,East.total,start11,start11,a,b]
  have par : (W T k)%2=1 ↔ T%2=0 := by unfold W; omega
  simp only [Bool.false_eq_true,ite_false,ite_true,par]
  split <;> split at o <;> split at p <;> omega

theorem bounded_residual {T : Nat} (h : AltCenter T) (N : Nat) (hn : W T 35 ≤ N) :
    (residual N).natAbs ≤ (residual (W T 35)).natAbs + 3 := by
  have eq (k : Nat) (hk : 35 ≤ k) : residual (W T k) = residual (W T 35) := by
    induction hk with
    | refl => rfl
    | step a ih => exact (locked_pair h a).trans ih
  let k := (N-T-1)/2
  have hk : 35 ≤ k := by unfold W at hn; unfold k; omega
  have r := eq k hk
  have e : N = W T k ∨ N = W T k+1 := by unfold W at hn ⊢; unfold k; omega
  rcases e with e|e
  · rw [e,r]; omega
  · have d : -3 ≤ residual (W T k+1) - residual (W T k) ∧
        residual (W T k+1) - residual (W T k) ≤ 3 := by
      unfold residual doubles
      rw [ones,East.total,start11]
      cases SecondReading.binaryDigit 0 (W T k) <;> cases cell (W T k) 1 <;>
        simp only [Bool.toNat_true,Bool.toNat_false] <;> split <;> try split
      all_goals omega
    rw [e]; omega

/-- Infinitely many prefixes within a fixed additive distance of one tenth in
    signed 11-count suffice, with no assumption about any other column. -/
theorem one_column (slack : Nat)
    (often : ∀ cutoff, ∃ N, cutoff ≤ N ∧ 10*(doubles N).natAbs ≤ N+slack) :
    ¬ ∃ T, ∀ t, T ≤ t → cell (t+2) 0 = cell t 0 := by
  rintro ⟨s,hs⟩
  obtain ⟨T,h⟩ := Rule30PeriodTwo.normalize (T0:=s) hs
  apply returns (slack+5*((residual (W T 35)).natAbs+3)) _ ⟨s,hs⟩
  intro cutoff
  obtain ⟨N,l,u⟩ := often (cutoff + W T 35)
  have q := bounded_residual (T:=T) h N (by omega)
  unfold residual at q ⊢
  exact ⟨N,by omega,by omega,by omega⟩
end OrdinaryMargin
