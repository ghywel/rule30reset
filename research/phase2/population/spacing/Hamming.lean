module
public import Alternation

/-! Direct bound against the alternating reference. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Spacing
open Rule30Jen Rule30Census Rule30Diagonals

/-- Actual cells differing from the black-first alternating reference,
starting at left depth zero. -/
def mismatch (t : Nat) (i : Int) := cell t i ^^ decide ((i+t)%2 = 0)
def hamming (t n : Nat) := count (mismatch t) (-(t : Int)) n

private theorem agrees {t i : Nat} (eq : mismatch t (-(t : Int)+i) = false) :
    D i t = decide (i%2=0) := by
  unfold mismatch at eq
  rw [show -(t : Int)+i+t = i by omega, show -(t : Int)+i=i-(t : Int) by omega] at eq
  unfold D
  rw [show decide ((i : Int)%2 = 0) = decide (i%2=0) by
    rw [decide_eq_decide]
    omega] at eq
  cases e : cell t ((i : Int)-t) <;> cases f : decide (i%2=0) <;> simp [e,f] at eq ⊢

private theorem m_gap {t s n : Nat} (lo : 1 ≤ n) (hi : n ≤ 2*t+1)
    (g : ∀ i : Nat, s ≤ i → i < n → mismatch t (-(t : Int)+i) = false) :
    2*(3*n+8) ≤ 5*(3*s+5) := by
  have h : Stripe t s (n-1) := by
    intro i l u
    rw [agrees (g i l (by omega)), agrees (g (i+1) (by omega) (by omega))]
    simp only [ne_eq,decide_eq_decide]
    omega
  have := stripe_bound t s (n-1) (by omega) h
  omega

private theorem h_init (t : Nat) : hamming (t+1) 2 = 1 := by
  have x : cell (t+1) (-↑(t+1 : Nat)+↑(1 : Nat)) = true := by
    rw [show -↑(t+1 : Nat)+↑(1 : Nat) = (↑(1 : Nat) : Int)-↑(t+1 : Nat) by omega]
    exact D_one t
  simp only [hamming,count,mismatch,Int.natCast_zero,Int.add_zero,cell_left_edge,x]
  rw [show -↑(t+1 : Nat)+↑(t+1 : Nat) = (0 : Int) by omega,
    show -↑(t+1 : Nat)+↑(1 : Nat)+↑(t+1 : Nat) = (1 : Int) by omega]
  decide

private theorem h_cost (t n : Nat) (lo : 2 ≤ n) (hi : n ≤ 2*t+1) :
    ∃ s, (∀ i : Nat, s ≤ i → i < n → mismatch t (-(t : Int)+i) = false) ∧
      5*(3*s+5)*2^(hamming t n) ≤ 22*5^(hamming t n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 1
    · subst n
      cases t with
      | zero => omega
      | succ t =>
        refine ⟨2,fun i l r => by omega,?_⟩
        rw [h_init]
        decide
    obtain ⟨s,g,a⟩ := ih (by omega) (by omega)
    have step : hamming t (n+1) = hamming t n + bit (mismatch t (-(t : Int)+n)) := rfl
    cases e : mismatch t (-(t : Int)+n) with
    | false =>
      refine ⟨s, ?_, ?_⟩
      · intro i l r
        by_cases equal : i=n
        · exact equal.symm ▸ e
        · exact g i l (by omega)
      · rw [step,e,show bit false = 0 by rfl,Nat.add_zero]
        exact a
    | true =>
      refine ⟨n+1,fun i l r => by omega,?_⟩
      have gap := Nat.mul_le_mul_right (2^hamming t n)
        (m_gap (n:=n) (by omega) (by omega) g)
      rw [step,e,show bit true = 1 by rfl,Nat.pow_succ,Nat.pow_succ]
      rw [←Nat.mul_assoc,Nat.mul_right_comm _ _ 2,← Nat.mul_assoc 22]
      rw [show 5*(3*(n+1)+5)*2 = 5*(2*(3*n+8)) by omega, Nat.mul_assoc]
      omega

/-- The number h of cell disagreements with the perfect spacing
satisfies (6t+11)/11 ≤ (5/2)^h on every row, including the seed. -/
theorem hamming_lower (t : Nat) :
    (6*t+11)*2^hamming t (2*t+1) ≤ 11*5^hamming t (2*t+1) := by
  by_cases h : t = 0
  · subst t; decide
  obtain ⟨s,g,u⟩ := h_cost t (2*t+1) (by omega) (by omega)
  have gap := Nat.mul_le_mul_right (2^hamming t (2*t+1))
    (m_gap (n:=2*t+1) (by omega) (by omega) g)
  rw [show 3*(2*t+1)+8=6*t+11 by omega,Nat.mul_assoc] at gap
  omega

end Ruliology.CellularAutomata.Rule30Spacing
