module
public import FalseLimit

/-! Remove the explicit marker premise. The only periodic exceptions
are Fibonacci trials, precisely all white and rotations of 011. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FibLimit
open Rule30Jen Rule30EntryResidual Rule30FalseLimit

private theorem no_later {a : Nat → Bool} {s p : Nat} (pos : 0 < p)
    (period : ∀ t ≥ s, a (t+p) = a t)
    (none : ¬ ∃ i, s ≤ i ∧ i < s+p ∧ Marker a i)
    (i : Nat) (hi : s ≤ i) : ¬ Marker a i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases k : i < s+p
    · exact none ⟨i,hi,k,h⟩
    apply ih (i-p) (by omega) (by omega)
    unfold Marker at h ⊢
    rw [← period (i-p) (by omega), ← period (i-p+1) (by omega),
        ← period (i-p+2) (by omega), show i-p+p=i by omega,
        show i-p+1+p=i+1 by omega, show i-p+2+p=i+2 by omega]
    exact h

private theorem pattern : ∀ x y z : Bool,
    (x = true → y = true → z = false) →
    ¬ (x = false ∧ y ≠ z) →
    z ≠ (x ^^ y) → x = true ∧ y = false ∧ z = false := by decide

/-- Without either cyclic marker, a periodic no-triple trial must
satisfy the binary Fibonacci recurrence. -/
theorem no_marker_fib {a : Nat → Bool} {s p : Nat} (pos : 0 < p)
    (period : ∀ t ≥ s, a (t+p) = a t)
    (short : ∀ t ≥ s, a t = true → a (t+1) = true → a (t+2) = false)
    (none : ¬ ∃ i, s ≤ i ∧ i < s+p ∧ Marker a i) :
    ∀ i ≥ s, a (i+2) = (a i ^^ a (i+1)) := by
  have avoid := no_later pos period none
  intro i hi
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,w,u⟩ := pattern _ _ _ (short i hi) (avoid i hi) ne
  have tail (j : Nat) : a (i+1+j) = false ∧ a (i+1+j+1) = false := by
    induction j with
    | zero => exact ⟨w,u⟩
    | succ j ih =>
      have eq : a (i+1+j+1) = a (i+1+j+2) :=
        Classical.byContradiction fun bad => avoid (i+1+j) (by omega) ⟨ih.1,bad⟩
      exact ⟨ih.2,eq.symm.trans ih.2⟩
  have last := (tail (p-1)).1
  rw [show i+1+(p-1)=i+p by omega, period i hi, b] at last
  contradiction

/-- Starting wrong, a no-triple trial that passes for more than 2p+2
ticks must obey the Fibonacci recurrence throughout its p-periodic tail. -/
theorem long_fib {a : Nat → Bool} {s n p : Nat} (pos : 0 < p)
    (period : ∀ t ≥ s, a (t+p) = a t)
    (short : ∀ t ≥ s, a t = true → a (t+1) = true → a (t+2) = false)
    (wrong : cell s 0 ≠ a s)
    (pass : ∀ t, s ≤ t → t < s+n → Pass a t)
    (long : 2*p+2 < n) :
    ∀ i ≥ s, a (i+2) = (a i ^^ a (i+1)) := by
  exact no_marker_fib pos period short (fun mark =>
    (Nat.not_le_of_gt long) (false_limit pos period short mark wrong pass))

/-- The only survivors are repetitions of 000, 011, 101 or 110. -/
theorem fib_shape {a : Nat → Bool} {s : Nat}
    (fib : ∀ i ≥ s, a (i+2) = (a i ^^ a (i+1))) :
    (∀ i ≥ s, a (i+3) = a i) ∧
    let head := (a s, a (s+1), a (s+2))
    head = (false,false,false) ∨ head = (false,true,true) ∨
    head = (true,false,true) ∨ head = (true,true,false) := by
  constructor
  · intro i hi
    rw [show i+3=i+1+2 by omega, fib (i+1) (by omega), show i+1+1=i+2 by omega, fib i hi]
    cases a i <;> cases a (i+1) <;> rfl
  · dsimp only
    rw [fib s (by omega)]
    cases a s <;> cases a (s+1) <;> decide

end Ruliology.CellularAutomata.Rule30FibLimit
