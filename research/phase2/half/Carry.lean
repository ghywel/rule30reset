module
public import Std
public import Ruliology.CellularAutomata.Rule30Prize

/-! Two candidate carries with difference q. For a half-open interval
of width 1/2 the inequalities on either carry are strict. The weak
bounds provide witnesses that persist for every larger width. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Half

def inside (p q k : Int) : Prop := -q < 2*k ∧ 2*k < p

def closed (p q k : Int) : Prop := -q ≤ 2*k ∧ 2*k ≤ p

/-- Exact test including the parity exception for unreduced fractions. -/
theorem strict_pair_iff {p q : Int} (hq : 0 < q) :
    (∃ k : Int, inside p q k ∧ inside p q (k+q)) ↔
    (q % 2 = 0 ∧ q+3 ≤ p) ∨ (q % 2 = 1 ∧ q+2 ≤ p) := by
  unfold inside
  constructor
  · rintro ⟨k, hk, hkq⟩
    omega
  · intro h
    exact ⟨1 + (-q)/2, by omega⟩

/-- For a reduced p/q greater than one, consecutive numerator and
denominator are exactly the case without a pair of strict carries.
Only the exclusion of two even integers is needed here. -/
theorem no_pair_iff {p q : Int} (hq : 0 < q) (hp : q < p)
    (parity : p % 2 ≠ 0 ∨ q % 2 ≠ 0) :
    (¬ ∃ k : Int, inside p q k ∧ inside p q (k+q)) ↔ p = q+1 := by
  rw [strict_pair_iff hq]
  omega

/-- On closing the endpoints a pair always fits, even for p = q+1. -/
theorem weak_pair {p q : Int} (hq : 0 < q) (hp : q < p) :
    ∃ k : Int, closed p q k ∧ closed p q (k+q) := by
  unfold closed
  exact ⟨-(q/2), by omega⟩

end Ruliology.CellularAutomata.Rule30Half
