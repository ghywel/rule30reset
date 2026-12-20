module
public import EntryResidual

/-!
# Long false passes of the one-row test without black triples

Every rotation of `011` obeys `a (t+2) = a t xor a (t+1)`. For such a trial
the one-row test of `Rule30EntryResidual` ignores the trial wherever the
eastern neighbour is black and asks only for a white cell at `-2`
(`fib_pass`). Two white centre ticks beside two black eastern ticks force
that white cell (`white_beside_black`). So along a white centre run beside
a black east every rotation of `011` passes (`run_passes`), although it is
wrong at two ticks of every three.

`Rule30EntryResidual.noTriples` makes the test exact from some tick on for
trials without late black triples. The present statements show that this
exactness concerns the infinite tail only: finite false passes last as
long as the white runs of the centre beside a black east.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FalsePass
open Rule30Jen Rule30EntryStreams Rule30EntryResidual

/-- For a trial obeying the binary Fibonacci recurrence the test reads the
cell at `-2` beside a black east and the cell at `-1` otherwise. -/
theorem fib_pass {a : Nat → Bool} (fib : ∀ t, a (t+2) = (a t ^^ a (t+1))) (t : Nat) :
    Pass a t ↔ (if cell t 1 then cell t (-2) = false else cell t (-1) = a (t+2)) := by
  unfold Pass channel reading
  rw [← fib t]
  cases cell t 1 <;> cases cell t (-2) <;> cases cell t (-1) <;> cases a (t+2) <;> decide

/-- Two white centre ticks beside two black eastern ticks leave `-2` white. -/
theorem white_beside_black {t : Nat} (e0 : cell t 1 = true) (e1 : cell (t+1) 1 = true)
    (c1 : cell (t+1) 0 = false) (c2 : cell (t+2) 0 = false) : cell t (-2) = false := by
  have u1 : cell (t+1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  have u2 : cell (t+2) 0 = rule (cell (t+1) (-1)) (cell (t+1) 0) (cell (t+1) 1) := rfl
  have u3 : cell (t+1) (-1) = rule (cell t (-2)) (cell t (-1)) (cell t 0) := rfl
  rw [c1, e0] at u1
  rw [c2, c1, e1] at u2
  have w0 : cell t (-1) = true := by
    revert u1; cases cell t (-1) <;> cases cell t 0 <;> simp [rule]
  have w1 : cell (t+1) (-1) = true := by
    revert u2; cases cell (t+1) (-1) <;> simp [rule]
  rw [w1, w0] at u3
  revert u3; cases cell t (-2) <;> cases cell t 0 <;> simp [rule]

/-- **Along a white centre run beside a black east every rotation of `011`
passes.** The centre is white at ticks `s+1, …, s+n+2` and the east black
at ticks `s, …, s+n+1`. -/
theorem run_passes {a : Nat → Bool} (fib : ∀ t, a (t+2) = (a t ^^ a (t+1))) {s n : Nat}
    (white : ∀ i, i ≤ n + 1 → cell (s+i+1) 0 = false)
    (black : ∀ i, i ≤ n + 1 → cell (s+i) 1 = true) :
    ∀ i, i ≤ n → Pass a (s+i) := by
  intro i hi
  have e0 := black i (by omega)
  have e1 := black (i+1) (by omega)
  have c1 := white i (by omega)
  have c2 := white (i+1) (by omega)
  rw [show s + (i+1) = s + i + 1 by omega] at e1
  rw [show s + (i+1) + 1 = s + i + 2 by omega] at c2
  rw [fib_pass fib, e0]
  exact white_beside_black e0 e1 c1 c2

/-- The rotations of `011` obey the recurrence. -/
theorem fib_011 (k : Nat) :
    ∀ t, (fun u => decide ((u + k) % 3 ≠ 0)) (t+2) =
      ((fun u => decide ((u + k) % 3 ≠ 0)) t ^^ (fun u => decide ((u + k) % 3 ≠ 0)) (t+1)) := by
  intro t
  have h : (t + k) % 3 = 0 ∨ (t + k) % 3 = 1 ∨ (t + k) % 3 = 2 := by omega
  rcases h with h | h | h
  · have h1 : (t + 1 + k) % 3 = 1 := by omega
    have h2 : (t + 2 + k) % 3 = 2 := by omega
    simp [h, h1, h2]
  · have h1 : (t + 1 + k) % 3 = 2 := by omega
    have h2 : (t + 2 + k) % 3 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (t + 1 + k) % 3 = 0 := by omega
    have h2 : (t + 2 + k) % 3 = 1 := by omega
    simp [h, h1, h2]

end Ruliology.CellularAutomata.Rule30FalsePass
