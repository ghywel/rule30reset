module
public import Five

/-! The whole-row integer map acts in time. At any one time its
outputs on the stripe seeds satisfy the Jacobsthal recurrence in width.
Index m below counts extensions of the singleton, so R m 0 = J (m+2).
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Jacobsthal
open Rule30LiftedSaturation Rule30AppendPairDensity Rule30Five
set_option autoImplicit false

def J : Nat → Nat
  | 0 => 0
  | n+1 => if n%2=0 then 2 * J n + 1 else 2 * J n - 1

theorem form (n : Nat) :
    (n%2=0 ∧ 3 * J n + 1 = 2^n) ∨ (n%2=1 ∧ 3 * J n = 2^n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [J,Nat.pow_succ]
    split <;> omega

theorem recJ (n : Nat) : J (n+2) = J (n+1) + 2 * J n := by
  have a := form n
  have b := form (n+1)
  have c := form (n+2)
  rw [Nat.pow_succ] at b
  rw [Nat.pow_succ,Nat.pow_succ] at c
  omega

theorem modJ (m : Nat) :
    (m%2=0 ∧ J (m+2)%4=1) ∨ (m%2=1 ∧ J (m+2)%4=3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m+1+2=m+2+1 by omega,J]
    split <;> omega

theorem append (m : Nat) : Appends (J (m+3)) (J (m+2)) := by
  apply app.mpr
  have := modJ m
  rw [show m+3=m+2+1 by omega, J.eq_2 (m+2)]
  split <;> omega

theorem build (m : Nat) : Chain m 1 (J (m+2)) := by
  induction m with
  | zero => exact Chain.nil 1
  | succ m ih => exact .next ih (append m)

theorem unique {m x : Nat} (h : Chain m 1 x) : x = J (m+2) := by
  have gen {k y z : Nat} (c : Chain k y z) : y = 1 → z = J (k+2) := by
    induction c with
    | nil y => intro e; exact e
    | @next k y z u _ hu ih =>
      intro e
      have := ih e
      have a := app.mp hu
      have b := app.mp (append k)
      change u = J (k+3)
      omega
  exact gen h rfl

theorem five_iff {x : Nat} (ho : x%2=1) : passes x ↔ ∃ m, x = J (m+2) := by
  rw [recognise ho]
  constructor
  · rintro ⟨m,h⟩; exact ⟨m,unique h⟩
  · rintro ⟨m,rfl⟩; exact ⟨m,build m⟩

def R (m t : Nat) := orbit (J (m+2)) t

theorem phase (m t : Nat) :
    ((m+t)%2=0 ∧ R m t%4=1) ∨ ((m+t)%2=1 ∧ R m t%4=3) := by
  have h := modJ m
  have ho : J (m+2)%2=1 := by omega
  have a := orbit_odd ho t
  have b := orbit_testBit_one ho t
  unfold R
  rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
    cases hb : (J (m+2)).testBit 1 <;> simp [ht,hb] at b <;>
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_one,
      decide_eq_true_eq,decide_eq_false_iff_not] at b hb <;> omega

theorem next (m t : Nat) :
    ((m+t)%2=0 ∧ R (m+1) t = 2*R m t+1) ∨
    ((m+t)%2=1 ∧ R (m+1) t + 1 = 2*R m t) := by
  have a := app.mp (later (append m) t)
  have b := phase m t
  unfold R at *
  change ((m+t)%2=0 ∧ orbit (J (m+3)) t = _) ∨
    ((m+t)%2=1 ∧ orbit (J (m+3)) t + 1 = _)
  omega

theorem recurrence (m t : Nat) :
    R (m+2) t = R (m+1) t + 2*R m t := by
  have a := next m t
  have b := next (m+1) t
  rw [show m+1+t=m+t+1 by omega,Nat.add_mod (m+t) 1 2,show m+1+1=m+2 by omega] at b
  rcases a with a|a <;> rcases b with b|b <;> omega

theorem spacing (m k t : Nat) :
    ((m+t)%2=0 ∧ R (m+k) t = R m t * 2^k + J k) ∨
    ((m+t)%2=1 ∧ R (m+k) t + J k = R m t * 2^k) := by
  induction k with
  | zero => simp [J]; omega
  | succ k ih =>
    have a := next (m+k) t
    have b := form k
    rw [Nat.add_succ,Nat.pow_succ,← Nat.mul_assoc,J]
    rw [show m+k+t=m+t+k by omega,Nat.add_mod (m+t) k 2, ← Nat.succ_eq_add_one (m+k)] at a
    rcases ih with ⟨p,r⟩|⟨p,r⟩ <;> rw [p] at a <;>
      rcases Nat.mod_two_eq_zero_or_one k with h|h <;>
      rw [h] at a b <;> simp at a b <;> simp [h,p] <;> try omega
    all_goals
      have pos : 0 < J k := Nat.pos_of_ne_zero (by intro z; rw [z] at b; simp at b)
      omega

theorem common (m k t : Nat) :
    Nat.gcd (R m t) (R (m+k) t) = Nat.gcd (R m t) (J k) := by
  rcases spacing m k t with h|h
  · rw [h.2,Nat.gcd_mul_left_add_right]
  · have a : J k ≤ R m t * 2^k := by omega
    rw [show R (m+k) t = R m t * 2^k - J k by omega,Nat.gcd_mul_left_sub_right a]

def tag (x : Nat) : Nat := if x%4=1 then 3*x+1 else 3*x-1

theorem doubling (m t : Nat) : tag (R (m+1) t) = 2 * tag (R m t) := by
  have a := phase m t
  have b := phase (m+1) t
  have c := next m t
  unfold tag
  split <;> split <;> omega

theorem seedLow (t : Nat) : R 0 t%8=1 ∨ R 0 t%8=7 := by
  have h (s : Nat) : (R 0 s).testBit 2 = (R 0 s).testBit 1 := by
    induction s with
    | zero => decide
    | succ s ih =>
      change (Phi (R 0 s)).testBit 2 = (Phi (R 0 s)).testBit 1
      have a : R 0 s%2 = 1 := orbit_odd (by decide : J (0+2)%2=1) s
      rw [testBit_Phi_two,testBit_Phi_one,ih,testBit_zero_of_odd a,Bool.or_true]
  have a := phase 0 t
  have b := h t
  cases e : (R 0 t).testBit 1 <;> rw [e] at b <;>
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_one,
      decide_eq_true_eq,decide_eq_false_iff_not,show 2^2=(4:Nat) by decide] at e b <;> omega

theorem exact_index (m t : Nat) :
    ∃ a, tag (R m t) = 2^(m+2) * (2*a+1) := by
  induction m with
  | zero =>
    change ∃ a, tag (R 0 t) = 4 * (2*a+1)
    have h := seedLow t
    exact ⟨tag (R 0 t)/8, by unfold tag; split <;> omega⟩
  | succ m ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨a,?_⟩
    rw [doubling,h,show m+1+2=m+2+1 by omega,Nat.pow_succ' (m:=2) (n:=m+2),Nat.mul_assoc]

end Ruliology.CellularAutomata.Rule30Jacobsthal
