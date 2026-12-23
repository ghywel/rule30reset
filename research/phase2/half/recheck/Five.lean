module
public import StripeTally

/-! Five absent words recognise the entire append family of 1.
Bit 0 is the eastern tip. Never count zeros outside the finite row. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Five
open Rule30LiftedSaturation Rule30AppendPairDensity

def avoids (x r : Nat) : Prop := ∀ i : Nat, 8 ≤ x >>> i → (x >>> i) % 16 ≠ r

def passes (x : Nat) : Prop :=
  avoids x 0 ∧ avoids (orbit x 4) 0 ∧
  avoids x 9 ∧ avoids (orbit x 1) 9 ∧ avoids (orbit x 3) 9

theorem peel (x r : Nat) :
    avoids x r ↔ (8 ≤ x → x % 16 ≠ r) ∧ avoids (x/2) r := by
  have eq (i : Nat) : x >>> (i+1) = (x/2) >>> i := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => eq i ▸ h (i+1)⟩
  · rintro ⟨h,hh⟩ (_|i)
    · simpa using h
    · rw [eq]; exact hh i

theorem small {x : Nat} (h : x < 8) (r : Nat) : avoids x r := by
  intro i hi
  rw [Nat.shiftRight_eq_div_pow] at hi
  have := Nat.div_le_self x (2^i)
  omega

theorem seed : passes 1 := by
  change avoids 1 0 ∧ avoids 401 0 ∧ avoids 1 9 ∧ avoids 7 9 ∧ avoids 111 9
  have g (r : Nat) : avoids 1 r := small (by decide) r
  refine ⟨g _, ?_, g _, small (by decide) _, ?_⟩
  · rw [peel,peel,peel,peel,peel,peel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,small (by decide) _⟩
  · rw [peel,peel,peel,peel]
    exact ⟨by decide,by decide,by decide,by decide,small (by decide) _⟩

private theorem toggle {x : Nat} (h : x%2=1) : x ^^^ 1 = x-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    rw [testBit_zero_of_odd h, testBit_zero_of_even (by omega : (x-1)%2=0)]
    rfl
  | succ i =>
    rw [testBit_one_succ, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ,
        show (x-1)/2=x/2 by omega]

theorem app {x z : Nat} : Appends z x ↔
    (x%4=1 ∧ z=2*x+1) ∨ (x%4=3 ∧ z=2*x-1) := by
  by_cases h : x%2=1
  · simp only [Appends,h,true_and,toggle h,Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_one, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · simp only [Appends,h,false_and]
    simp only [false_iff,not_or,not_and]; constructor <;> intro hx <;> omega

theorem later {x z : Nat} (a : Appends z x) (t : Nat) :
    Appends (orbit z t) (orbit x t) := by
  have h := orbit_odd a.1 t
  refine ⟨h, ?_⟩
  cases hb : (orbit x t).testBit 1 with
  | false =>
    left
    refine ⟨rfl, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [append_orbit_bits a]
    match i with
    | 0 => exact (testBit_two_mul_add_one_zero _).symm
    | 1 => simp [appendEdge, hb, testBit_two_mul_add_one_succ, testBit_zero_of_odd h]
    | j+2 => rw [testBit_two_mul_add_one_succ]; rfl
  | true =>
    right
    refine ⟨rfl, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [append_orbit_bits a]
    match i with
    | 0 => exact (testBit_two_mul_add_one_zero _).symm
    | 1 => simp [appendEdge, hb, testBit_two_mul_add_one_succ, h]
    | j+2 => rw [testBit_two_mul_add_one_succ, Nat.testBit_xor, testBit_one_succ,
                 Bool.xor_false]; rfl

theorem transfer {x z r : Nat} (a : Appends z x) (hr : r=0 ∨ r=9) :
    avoids z r ↔ avoids x r := by
  rw [peel,peel,peel x]
  have h := app.mp a
  rw [show z/2/2 = x/2 by omega]
  constructor
  · rintro ⟨hz,hz2,hx⟩; exact ⟨by intro; omega, hx⟩
  · rintro ⟨hx2,hx⟩; exact ⟨by intro; omega, by intro; omega, hx⟩

theorem pass_step {x z : Nat} (a : Appends z x) : passes z ↔ passes x := by
  unfold passes
  rw [transfer a (Or.inl rfl), transfer (later a 4) (Or.inl rfl),
      transfer a (Or.inr rfl), transfer (later a 1) (Or.inr rfl),
      transfer (later a 3) (Or.inr rfl)]

private theorem modstep {x y : Nat} (h : x%32 = y%32) :
    Phi x % 32 = Phi y % 32 := by
  change Phi x % (2^5) = Phi y % (2^5)
  simp only [Phi,Nat.xor_mod_two_pow,Nat.or_mod_two_pow,Nat.shiftLeft_eq]
  have a : x*2^1 % 2^5 = y*2^1 % 2^5 := by omega
  have b : x*2^2 % 2^5 = y*2^2 % 2^5 := by omega
  rw [a,b,h]

theorem tip (x t : Nat) :
    orbit x t % 32 = orbit (x%32) t % 32 := by
  induction t with
  | zero => simp [orbit]
  | succ t ih => exact modstep ih

private theorem grows {x : Nat} (hx : x ≠ 0) : 2 ≤ (Phi x).log2 := by
  have h : (Phi x).testBit (x.log2+2) = true := by
    rw [testBit_Phi_add_two,Nat.testBit_log2 hx,Nat.testBit_lt_two_pow (by
      have := Nat.lt_log2_self (n:=x)
      rw [Nat.pow_succ 2 (x.log2+1)]
      omega : x < 2^(x.log2+2))]
    simp
  apply Classical.byContradiction
  intro hh
  have lt : Phi x < 2^(x.log2+2) := by
    by_cases h0 : Phi x = 0
    · rw [h0]; exact Nat.two_pow_pos _
    · exact (Nat.log2_lt h0).mp (by omega)
  rw [Nat.testBit_lt_two_pow lt] at h
  contradiction

set_option maxHeartbeats 800000 in
theorem last (x : Nat) (ho : x%2=1) (h : passes x) :
    x = 1 ∨ x%8 = 3 ∨ x%8 = 5 := by
  rcases h with ⟨hu,hu4,hv,hv1,hv3⟩
  have a := (peel _ _).mp hv |>.1
  have b := (peel _ _).mp hv1 |>.1
  have c := (peel _ _).mp hv3 |>.1
  have d := (peel _ _).mp ((peel _ _).mp hu).2 |>.1
  have e := (peel _ _).mp ((peel _ _).mp hu4).2 |>.1
  have hb : x%16 ≠ 7 := by
    intro h7
    have h := tip x 1
    have ee : orbit (x%32) 1 % 16 = 9 := by
      rcases (show x%32 = 7 ∨ x%32 = 23 by omega) with h|h <;> rw [h] <;> decide
    omega
  have hc : x%16 ≠ 15 := by
    intro h15
    have h := tip x 3
    have ee : orbit (x%32) 3 % 16 = 9 := by
      rcases (show x%32 = 15 ∨ x%32 = 31 by omega) with h|h <;> rw [h] <;> decide
    omega
  have he : x%32 ≠ 17 := by
    intro h17
    have o4 := tip x 4
    rw [h17, show orbit 17 4 % 32 = 1 by decide] at o4
    have gr : 2 ≤ (orbit x 4).log2 :=
      grows (show orbit x 3 ≠ 0 from by have := orbit_odd ho 3; omega)
    have ne : orbit x 4 ≠ 1 := by
      intro h1
      rw [h1] at gr
      exact absurd gr (by decide)
    omega
  omega

theorem recognise {x : Nat} (ho : x%2=1) : passes x ↔ ∃ n, Chain n 1 x := by
  constructor
  · intro h
    induction x using Nat.strongRecOn with
    | ind x ih =>
      rcases last x ho h with h1|h3|h5
      · subst x; exact ⟨0,.nil _⟩
      · have a : Appends x (x/2) := app.mpr (Or.inl ⟨by omega,by omega⟩)
        obtain ⟨n,p⟩ := ih (x/2) (by omega) a.1 ((pass_step a).mp h)
        exact ⟨n+1,.next p a⟩
      · have a : Appends x (x/2+1) := app.mpr (Or.inr ⟨by omega,by omega⟩)
        obtain ⟨n,p⟩ := ih (x/2+1) (by omega) a.1 ((pass_step a).mp h)
        exact ⟨n+1,.next p a⟩
  · rintro ⟨n,p⟩
    clear ho
    have ok {m y z : Nat} (c : Chain m y z) : passes y → passes z := by
      induction c with
      | nil => exact id
      | next _ a ih => exact fun h => (pass_step a).mpr (ih h)
    exact ok p seed

open Rule30StripeTally

/-- With the five absences, even the first increment is enough to force
the complete signed record. A chain of length n has n+1 sites. -/
theorem first_increment {x : Nat} (ho : x%2=1) (h : passes x) :
    ∃ n, Chain n 1 x ∧
      (tallyRow x n 1 - tallyRow x n 0 = 2 ↔ n%2=0) ∧
      (n%2=0 → ∀ t, tallyRow x n t = tallyRow 1 0 t) := by
  obtain ⟨n,c⟩ := (recognise ho).mp h
  have same (t : Nat) := (chain c 0 t).1
  simp only [Nat.zero_add] at same
  refine ⟨n,c,?_,fun he t => by simp [same,he]⟩
  rw [same,same,show tallyRow 1 0 1 = 3 by decide, show tallyRow 1 0 0 = 1 by decide,
    show sign 1 1 = -1 by decide,show sign 1 0 = 1 by decide]
  by_cases he : n%2=0 <;> simp [he]

end Ruliology.CellularAutomata.Rule30Five
