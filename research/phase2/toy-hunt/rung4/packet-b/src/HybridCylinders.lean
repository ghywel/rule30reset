import HybridObservers
import DenseControl

/-! Opposite behaviours occur in every cylinder of initial eastern data
when the initial west is the single black edge. -/
namespace DrivenWindow.Cylinders
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Carpet (History West)

/-- The value x 0 is ignored. The centre is initially black. -/
def evolve (x : Nat → Bool) : History
  | 0, i => if i ≤ 0 then decide (i=0) else x i.toNat
  | t+1, i => if i ≤ 0 then rule (evolve x t (i-1)) (evolve x t i) (evolve x t (i+1))
              else xor (evolve x t (i-1)) (evolve x t (i+1))

private theorem west (x : Nat → Bool) : West (evolve x) := by
  intro t i hi
  simp [evolve,hi]

private theorem east (x : Nat → Bool) : East90 (evolve x) := by
  intro t i
  simp only [evolve, ite_eq_right (show ¬ ((↑(i+1:Nat)):Int) ≤ 0 by omega)]
  congr 2 <;> omega

private theorem cone {x y : Nat → Bool} {R : Nat}
    (same : ∀ i, 1 ≤ i → i ≤ R → x i = y i) (t : Nat) (i : Int) (fit : i+t ≤ R) :
    evolve x t i = evolve y t i := by
  induction t generalizing i with
  | zero =>
    by_cases hi : i ≤ 0
    · simp [evolve,hi]
    · simp [evolve,hi,same i.toNat (by omega) (by omega)]
  | succ t ih =>
    simp only [evolve,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

/-- Every initial prefix can be extended by finitely many white cells to
a longer cylinder on which one common witness defeats the proposed period
p after T at observer j. The rest of the east is arbitrary. -/
theorem finite_prefix_forces_break (x : Nat → Bool) (K j T p : Nat) (hp : 0 < p) :
    ∃ R t, K ≤ R ∧ T ≤ t ∧ ∀ y : Nat → Bool,
      (∀ i, 1 ≤ i → i ≤ R → y i = if i ≤ K then x i else false) →
      evolve y (t+p) (j:Int) ≠ evolve y t (j:Int) := by
  let z (i : Nat) := if i ≤ K then x i else false
  have edge : LeftmostAt (evolve z) 0 0 := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [evolve,show i ≤ 0 by omega,show i ≠ 0 by omega]
  have tail : Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic
      (fun i : Nat => evolve z 0 (i:Int)) := by
    refine ⟨K+1,1,by decide,fun i hi => ?_⟩
    simp [evolve,z,show ¬i ≤ K by omega,show ¬i+1 ≤ K by omega,
      show i ≠ 0 by omega,show ¬(i:Int)+1 ≤ 0 by omega]
  have aper := hybrid_eastern_columns_aperiodic (west z) (east z) edge tail j
  obtain ⟨t,ht,broken⟩ : ∃ t, T ≤ t ∧ evolve z (t+p) (j:Int) ≠ evolve z t (j:Int) := by
    apply Classical.byContradiction
    intro none
    exact aper ⟨T,p,hp,fun t ht => Classical.byContradiction (fun diff => none ⟨t,ht,diff⟩)⟩
  let R := max K (j+t+p)
  refine ⟨R,t,Nat.le_max_left _ _,ht,?_⟩
  intro y same
  have room := Nat.le_max_right K (j+t+p)
  have agree (i : Nat) (hi : 1 ≤ i) (bound : i ≤ R) : y i = z i := same i hi bound
  rwa [cone agree (t+p) (j:Int) (by dsimp [R]; omega),cone agree t (j:Int) (by dsimp [R]; omega)]

/-- In the same space of initial eastern rows, the prescribed prefix can
also be completed to an orbit whose centre is eventually white. -/
theorem finite_prefix_allows_white (x : Nat → Bool) (K : Nat) :
    ∃ y : Nat → Bool, (∀ i, 1 ≤ i → i ≤ K → y i = x i) ∧
      ∃ S, ∀ t, S ≤ t → evolve y t 0 = false := by
  obtain ⟨h,hw,seed,he,keep,S,locks⟩ := DenseControl.eventually_white_completion x K
  let y (i : Nat) := h 0 (i:Int)
  have actual (t : Nat) (i : Int) : evolve y t i = h t i := by
    induction t generalizing i with
    | zero =>
      by_cases hi : i ≤ 0
      · simpa [evolve,hi] using (seed i hi).symm
      · simp [evolve,hi,y,Int.toNat_of_nonneg (show 0 ≤ i by omega)]
    | succ t ih =>
      by_cases hi : i ≤ 0
      · simp only [evolve,ite_eq_left hi,ih,hw t i hi]
      · let k := (i-1).toNat
        have eq := he t k
        change h (t+1) ((k+1:Nat):Int) = xor (h t (k:Int)) (h t ((k+2:Nat):Int)) at eq
        rw [show ((k+1:Nat):Int) = i by dsimp [k]; omega,
          show (k:Int) = i-1 by dsimp [k]; omega,
          show ((k+2:Nat):Int) = i+1 by dsimp [k]; omega] at eq
        simpa only [evolve,ite_eq_right hi,ih] using eq.symm
  exact ⟨y,keep,S,fun t ht => (actual t 0).trans (locks t ht)⟩

end DrivenWindow.Cylinders
