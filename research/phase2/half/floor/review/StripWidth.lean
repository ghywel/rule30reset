import Ruliology.CellularAutomata.Rule30FiniteConfigs
/-! How far a settled strip of odd period, or of period two, can reach in a row with a leftmost black cell. -/
open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)

/-- Diagonal `j` from the moving left edge. -/
def diag (c : Int → Bool) (j : Nat) (t : Nat) : Bool := evol c t ((j:Int) - t)

theorem diag_step (c : Int → Bool) (j t : Nat) :
    diag c (j+2) (t+1) = rule (diag c j t) (diag c (j+1) t) (diag c (j+2) t) := by
  change rule _ _ _ = rule _ _ _
  congr 2 <;> omega

section
variable {c : Int → Bool} (edge : c 0 = true) (west : ∀ j < 0, c j = false)
include edge west

theorem diag_zero (t : Nat) : diag c 0 t = true := by
  simpa [diag] using Rule30FiniteConfigs.evol_left_edge (lo := 0) edge west t

theorem diag_one (t : Nat) : diag c 1 (t+1) = true := by
  have h0 : evol c t (-(t:Int)) = true := by simpa [diag] using diag_zero edge west t
  have hm : evol c t (-(t:Int)-1) = false :=
    Rule30FiniteConfigs.evol_eq_false_of_lt (lo := 0) west t _ (by omega)
  change rule (evol c t _) (evol c t _) (evol c t _) = true
  rw [show ((1:Nat):Int) - ((t+1:Nat):Int) - 1 = -(t:Int) - 1 by omega,
    show ((1:Nat):Int) - ((t+1:Nat):Int) = -(t:Int) by omega, hm, h0]
  cases evol c t (-(t:Int)+1) <;> rfl

theorem diag_two (t : Nat) : diag c 2 (t+2) = false := by
  rw [diag_step, diag_zero edge west, diag_one edge west]; cases diag c 2 (t+1) <;> rfl

/-- The fourth diagonal alternates from tick 2 on. -/
theorem diag_three (t : Nat) : diag c 3 (t+3) = !diag c 3 (t+2) := by
  rw [diag_step, diag_one edge west, diag_two edge west]; cases diag c 3 (t+2) <;> rfl

/-- No strip of four diagonals agrees at two ticks an odd distance apart, the earlier at least 2. -/
theorem no_odd_strip (k t : Nat) : diag c 3 (t+2+(2*k+1)) ≠ diag c 3 (t+2) := by
  have two (s : Nat) : diag c 3 (s+4) = diag c 3 (s+2) := by
    rw [diag_three edge west (s+1), diag_three edge west s, Bool.not_not]
  have even : diag c 3 (t+2+2*k) = diag c 3 (t+2) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, show t+2+2*(k+1) = (t+2*k)+4 by omega, two, show t+2*k+2 = t+2+2*k by omega]
  rw [show t+2+(2*k+1) = (t+2*k)+3 by omega, diag_three edge west, show t+2*k+2 = t+2+2*k by omega, even]
  cases diag c 3 (t+2) <;> simp

/-- The ninth diagonal never agrees at two ticks two apart, the earlier at least 9. -/
theorem no_period_two_strip (t : Nat) : diag c 8 (t+11) = !diag c 8 (t+9) := by
  let f : Bool × Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool × Bool :=
    fun (a, b, d, e, g, h) => (rule true false a, rule false a b, rule a b d, rule b d e, rule d e g, rule e g h)
  let v (s : Nat) := (diag c 3 s, diag c 4 s, diag c 5 s, diag c 6 s, diag c 7 s, diag c 8 s)
  have step (s : Nat) : v (s+3) = f (v (s+2)) := by
    have h1 := diag_one edge west (s+1)
    have h2 := diag_two edge west s
    change (diag c (1+2) (s+2+1), diag c (2+2) (s+2+1), diag c (3+2) (s+2+1), diag c (4+2) (s+2+1),
      diag c (5+2) (s+2+1), diag c (6+2) (s+2+1)) = _
    rw [diag_step c 1, diag_step c 2, diag_step c 3, diag_step c 4, diag_step c 5, diag_step c 6, h1, h2]
  have run (n : Nat) : v (t+2+n) = Nat.repeat f n (v (t+2)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.repeat, ← ih, show t+2+n = t+n+2 by omega, ← step, show t+2+(n+1) = t+n+3 by omega]
  have all : ∀ a b d e g h : Bool, (Nat.repeat f 9 (a, b, d, e, g, h)).2.2.2.2.2 =
      !(Nat.repeat f 7 (a, b, d, e, g, h)).2.2.2.2.2 := by decide
  have h := all (diag c 3 (t+2)) (diag c 4 (t+2)) (diag c 5 (t+2)) (diag c 6 (t+2)) (diag c 7 (t+2)) (diag c 8 (t+2))
  change (Nat.repeat f 9 (v (t+2))).2.2.2.2.2 = !(Nat.repeat f 7 (v (t+2))).2.2.2.2.2 at h
  rwa [← run, ← run] at h
end
#print axioms no_odd_strip
#print axioms no_period_two_strip
