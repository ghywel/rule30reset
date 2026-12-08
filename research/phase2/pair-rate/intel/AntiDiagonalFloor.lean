import TracePairs

/-! The far eastern input supplies an explicit fair error event, at every
finite memory, even when all columns west of the target can be observed. -/
namespace AntiDiagonalFloor
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_rightmost_iff)
open TracePairs (Row Read Fits Ordered finite_fibre)

def gate (n s : Nat) : Read := TracePairs.cell ((n:Int)-1-s) s

theorem gate_pivots (n s : Nat) : (gate n s).pivot = (n:Int)-1-2*s := by
  change (n:Int)-1-s-s=(n:Int)-1-2*s
  omega

/-- Conditional on every other seed bit, all 2^n gate patterns have exactly
one realization on the n stated anti-diagonal pivots. -/
theorem gate_fibre (n : Nat) (base : Row) (w : Nat → Bool) :
    ∃ x, Fits (gate n) n base w x ∧ ∀ y, Fits (gate n) n base w y → y=x := by
  apply finite_fibre
  intro i j hij hj
  rw [gate_pivots,gate_pivots]
  omega

def swap (n : Nat) (x : Row) (q : Int) := if q=(n:Int) then !(x q) else x q

/-- Every observation up to the previous tick, anywhere on the western
half-line including the target, is blind to the bit at site n. -/
theorem same_past (n : Nat) (x : Row) (t : Nat) (ht : t<n) (p : Int) (hp : p≤0) :
    evol (swap n x) t p = evol x t p := by
  apply evol_window
  intro q _ h
  simp [swap,show q≠(n:Int) by omega]

/-- Conditional on all bits except site n, the next target is truly a
fair bit exactly on the all-white gate pattern; otherwise it is fixed. -/
theorem oracle_ambiguity (n : Nat) (x : Row) :
    evol (swap n x) n 0 = !(evol x n 0) ↔ ∀ s<n, (gate n s).bit x = false := by
  have h := evol_flip_rightmost_iff (x:=x) (x':=swap n x) n 0
    (by intro q _ hq; simp [swap,show q≠(n:Int) by omega])
    (by simp [swap])
  simpa [gate,TracePairs.cell] using h

def outside (n : Nat) (q : Int) := q ≠ (n:Int) ∧ ∀ s<n, q ≠ (gate n s).pivot

/-- For every setting of the other bits, among the 2^(n+1) assignments of
the n gate pivots and site n, there is an error for every deterministic
forecast from the past of the entire western half-plane. -/
theorem failure_in_each_face (n : Nat) (base : Row)
    (forecast : (Fin n → {p : Int // p≤0} → Bool) → Bool) :
    ∃ y : Row, (∀ q, outside n q → y q = base q) ∧
      forecast (fun t p => evol y t.val p.val) ≠ evol y n 0 := by
  obtain ⟨x,fit,_⟩ := gate_fibre n base (fun _ => false)
  have white := (oracle_ambiguity n x).2 fit.2
  have past_eq : (fun (t : Fin n) (p : {p : Int // p≤0}) => evol (swap n x) t.val p.val) =
      (fun t p => evol x t.val p.val) := by
    funext t p; exact same_past n x t.val t.isLt p.val p.property
  by_cases right : forecast (fun t p => evol x t.val p.val) = evol x n 0
  · refine ⟨swap n x, ?_, ?_⟩
    · intro q h
      rw [swap,ite_eq_right h.1]
      exact fit.1 q h.2
    · rw [past_eq,right,white]
      cases evol x n 0 <;> decide
  · exact ⟨x,fun q h => fit.1 q h.2,right⟩

end AntiDiagonalFloor
