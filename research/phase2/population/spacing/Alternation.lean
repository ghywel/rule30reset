module
public import Spacing
public import Ruliology.CellularAutomata.Rule30Diagonals

/-! An unconditional logarithmic lower bound on the number of phase
changes from the checkerboard in every row of the single seed. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Spacing
open Rule30Jen Rule30Census Rule30Diagonals

/-- A maximal alternating run between depths s and n is allowed to
stop early. It need not include a black endpoint. -/
def Stripe (t s n : Nat) : Prop :=
  ∀ i, s ≤ i → i < n → D i t ≠ D (i+1) t

private theorem four : ∀ a b c d e f : Bool,
    rule a b c ≠ rule b c d → rule b c d ≠ rule c d e →
    rule c d e ≠ rule d e f → a = !(rule a b c) := by decide

private theorem back {s n t : Nat} (h : Stripe (t+1) (s+2) (n+5)) :
    Stripe t s n := by
  have pull (i : Nat) (lo : s ≤ i) (hi : i ≤ n) : D i t = !(D (i+2) (t+1)) := by
    have a := h (i+2) (by omega) (by omega)
    have b := h (i+3) (by omega) (by omega)
    have c := h (i+4) (by omega) (by omega)
    rw [D_step i, D_step (i+1)] at a
    rw [D_step (i+1), D_step (i+2)] at b
    rw [D_step (i+2), D_step (i+3)] at c
    rw [D_step]
    exact four (D i t) (D (i+1) t) (D (i+2) t) (D (i+3) t)
      (D (i+4) t) (D (i+5) t) a b c
  intro i lo hi
  rw [pull i lo (by omega), pull (i+1) (by omega) (by omega)]
  exact fun eq => h (i+2) (by omega) (by omega) (by simpa using congrArg Bool.not eq)

private theorem base_four (t : Nat) : D 2 (t+2) = false ∧ D 4 (t+2) = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [D_step 0 (t+2), D_step 2 (t+2), D_zero, D_one, ih.1, ih.2]
    simp

/-- 2 times the length of an alternating interval is at most
3 times one plus the starting depth from the left edge. -/
theorem stripe_bound (t s n : Nat) (edge : n ≤ 2*t) (h : Stripe t s n) :
    2*(n+2) ≤ 5*(s+1) := by
  induction t generalizing s n with
  | zero => omega
  | succ t ih =>
    by_cases z : s = 0
    · have ne : n ≤ 0 := by
        apply Nat.le_of_not_lt
        intro bad
        exact h 0 (by omega) (by omega) ((D_zero _).trans (D_one _).symm)
      omega
    by_cases o : s = 1
    · by_cases big : 4 ≤ n
      · cases t with
        | zero => omega
        | succ t =>
          obtain ⟨a,b⟩ := base_four t
          have c := h 2 (by omega) (by omega)
          have d := h 3 (by omega) (by omega)
          rw [a] at c
          rw [b] at d
          cases f : D 3 (t+2) <;> simp [f] at c d
      · omega
    by_cases short : n < 5
    · omega
    rw [show s = s-2+2 by omega, show n=n-5+5 by omega] at h
    have := ih (s-2) (n-5) (by omega) (back h)
    omega

def defects (t n : Nat) := count (same (cell t)) (-(t : Int)) n

private theorem defects_step (t n : Nat) : defects t (n+1) =
    defects t n + bit (D n t == D (n+1) t) := by
  simp only [defects, count, same, D]
  rw [show -(t : Int)+n=n-(t : Int) by omega,
      show (n : Int)-t+1=↑(n+1 : Nat)-t by omega]

private theorem cost (t n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2*t) :
    ∃ s, Stripe t s n ∧ 5*(s+1)*2^(defects t n) ≤ 4*5^(defects t n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      cases t with
      | zero => omega
      | succ t =>
        refine ⟨1, fun i l u => by omega, ?_⟩
        rw [defects_step,D_zero,D_one]
        exact Nat.le_refl _
    obtain ⟨s,h,u⟩ := ih (by omega) (by omega)
    by_cases e : D n t = D (n+1) t
    · refine ⟨n+1, fun i l u => by omega, ?_⟩
      have m := Nat.mul_le_mul_right (2^defects t n) (stripe_bound t s n (by omega) h)
      rw [defects_step,e,beq_self_eq_true, show bit true = 1 by rfl,Nat.pow_succ,Nat.pow_succ]
      rw [← Nat.mul_assoc,Nat.mul_right_comm _ _ 2,← Nat.mul_assoc 4]
      rw [show 5*(n+1+1)*2=5*(2*(n+2)) by omega, Nat.mul_assoc]
      omega
    · refine ⟨s, ?_, ?_⟩
      · intro i l r
        by_cases eq : i=n
        · exact eq.symm ▸ e
        · exact h i l (by omega)
      · simpa [defects_step,e,bit] using u

/-- If d is the number of equal adjacent pairs, then t+1 ≤ (5/2)^d. -/
theorem defects_lower (t : Nat) : (t+1)*2^(defects t (2*t)) ≤ 5^(defects t (2*t)) := by
  by_cases z : t = 0
  · subst t; decide
  obtain ⟨s,h,u⟩ := cost t (2*t) (by omega) (by omega)
  have m := Nat.mul_le_mul_right (2^defects t (2*t)) (stripe_bound t s (2*t) (by omega) h)
  rw [show 2*(2*t+2) = 4*(t+1) by omega, Nat.mul_assoc] at m
  omega

end Ruliology.CellularAutomata.Rule30Spacing
