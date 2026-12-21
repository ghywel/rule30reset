import EastWords

namespace EastWords
open Ruliology.CellularAutomata.Rule30Jen

/-- Equal lower bits supply equal gates to both copies. -/
private theorem gate_eq (x y j : Nat) (h : ∀ i : Nat, i < j → x.testBit i = y.testBit i) :
    ((x <<< 1) ||| (x <<< 2)).testBit j = ((y <<< 1) ||| (y <<< 2)).testBit j := by
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases z : j = 0
  · simp [z]
  · rw [h (j-1) (by omega), h (j-2) (by omega)]

private theorem cancellable (x y b : Bool) : (x ^^ b) = (y ^^ b) ↔ x = y := by
  cases x <;> cases y <;> cases b <;> decide

private theorem propagate (k l j : Nat)
    (h : ∀ i : Nat, i < j → ∀ t, (pack (k+t)).testBit i = (pack (l+t)).testBit i)
    (t : Nat) : (pack (k+t)).testBit j = (pack (l+t)).testBit j ↔
      (pack k).testBit j = (pack l).testBit j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (tick (pack (k+t))).testBit j = (tick (pack (l+t))).testBit j ↔ _
    rw [tick, tick, Nat.testBit_xor, Nat.testBit_xor,
      gate_eq _ _ j (fun i hi => h i hi t), cancellable, ih]

private theorem any_dates (k l n : Nat) (f : Nat → Nat)
    (h : ∀ j : Nat, j < n → (pack (k+f j)).testBit j = (pack (l+f j)).testBit j) :
    ∀ j : Nat, j < n → ∀ t, (pack (k+t)).testBit j = (pack (l+t)).testBit j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj t
    have a := propagate k l j (fun i hi => ih i hi (by omega))
    exact (a t).mpr ((a (f j)).mp (h j hj))

/-- The n age readings at any two eastern columns agree exactly when the n low
bits of their birth rows, read in the moving right-edge frame, agree. -/
theorem read_iff (k l n : Nat) :
    (∀ j : Nat, j < n → cell (k+j) k = cell (l+j) l) ↔
    (∀ j : Nat, j < n → (pack k).testBit j = (pack l).testBit j) := by
  have e (r j : Nat) : cell (r+j) r = (pack (r+j)).testBit j := by
    rw [bit, show (↑(r+j) : Int) - ↑j = ↑r by omega]
  simp only [e]
  exact ⟨fun h j hj => any_dates k l n id h j hj 0,
    fun h j hj => any_dates k l n (fun _ => 0) h j hj j⟩


/-- Every two eastern age records match up to length n exactly when the record at
their separation matches the centre for n ages. -/
theorem matching_gap (l k n : Nat) :
    (∀ j : Nat, j < n → cell (l+k+j) (↑(l+k)) = cell (l+j) l) ↔ Matches k n := by
  have m : Matches k n ↔ ∀ j : Nat, j < n → (pack k).testBit j = (pack 0).testBit j := by
    simpa [Matches] using read_iff k 0 n
  rw [read_iff, m, Nat.add_comm l k]
  constructor
  · intro h j hj
    apply any_dates k 0 n (fun _ => l) _ j hj 0
    simpa
  · intro h j hj
    simpa using any_dates k 0 n (fun _ => 0) h j hj l


/-- Append one more age. Every old return distance still works after doubling. -/
theorem double (p n : Nat) (h : Matches p n) : Matches (p+p) (n+1) := by
  have m (k d : Nat) :
      Matches k d ↔ ∀ j : Nat, j < d → (pack k).testBit j = (pack 0).testBit j := by
    simpa [Matches] using read_iff k 0 d
  have a := any_dates p 0 n (fun _ => 0) ((m p n).mp h)
  apply (m _ _).mpr
  intro j hj
  by_cases u : j < n
  · have ht : (pack (p+p)).testBit j = (pack p).testBit j := by simpa using a j u p
    exact ht.trans ((m p n).mp h j u)
  · have e : j = n := by omega
    subst j
    have r := propagate p 0 n a p
    rw [Nat.zero_add] at r
    revert r
    cases (pack (p+p)).testBit n <;> cases (pack p).testBit n <;>
      cases (pack 0).testBit n <;> decide


private theorem shift {p n : Nat} (h : Matches p n) (k : Nat) :
    Matches (k+p) n ↔ Matches k n := by
  have a := (matching_gap k p n).mpr h
  exact ⟨fun r j hj => (a j hj).symm.trans (r j hj), fun r j hj => (a j hj).trans (r j hj)⟩

private theorem multiples {p n : Nat} (h : Matches p n) (d : Nat) : Matches (p*d) n := by
  induction d with
  | zero =>
    intro j hj
    simp
  | succ d ih =>
    rw [Nat.mul_succ]
    exact (shift h _).mpr ih

def Spaced (n p : Nat) : Prop := ∀ k : Nat, Matches k n ↔ p ∣ k

theorem same_or_double {n p : Nat} (h : Spaced n p) :
    Spaced (n+1) p ∨ Spaced (n+1) (p+p) := by
  have down {k} (u : Matches k (n+1)) : p ∣ k :=
    (h k).mp (fun j hj => u j (by omega))
  by_cases e : Matches p (n+1)
  · left
    intro k
    exact ⟨down, fun ⟨d,r⟩ => r.symm ▸ multiples e d⟩
  · right
    have a := double p n ((h p).mpr (Nat.dvd_refl p))
    intro k
    constructor
    · intro u
      obtain ⟨d,rfl⟩ := down u
      rcases show d = 2*(d/2) ∨ d = 2*(d/2)+1 by omega with r | r
      · exact ⟨d/2, by conv => lhs; rw [r, ← Nat.mul_assoc, Nat.mul_two]⟩
      · exfalso
        have b : p*d = p+(p+p)*(d/2) := by
          conv => lhs; rw [r, Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.add_comm]
        rw [b, shift (multiples a (d/2))] at u
        exact e u
    · rintro ⟨d,rfl⟩
      exact multiples a d

/-- Every length n has one power-of-two spacing for all eastern columns. -/
theorem power (n : Nat) : ∃ r : Nat, r ≤ n ∧ Spaced n (2^r) := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun k => ?_⟩
    simp [Matches]
  | succ n ih =>
    obtain ⟨r,hr,a⟩ := ih
    rcases same_or_double a with b|b
    · exact ⟨r, by omega,b⟩
    · exact ⟨r+1, by omega, by rw [Nat.pow_succ, Nat.mul_two]; exact b⟩

end EastWords
