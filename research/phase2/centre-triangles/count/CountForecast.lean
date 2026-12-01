import WindowCounts
import ProductTheorem

/-! Count all complete three-white bases inside an interval at one tick. The
seven intervals in the symmetric instance are [-4,1], [-3,1], [-2,1],
[-1,2], [-1,3], [-1,4], [-2,2]. Each contains the prize column strictly. -/
namespace TriangleCountForecast
open Ruliology.CellularAutomata Rule30Jen Rule30Realization TriangleWindowCounts

/-- Offset of the west end from the enclosing nine-site strip's west end,
and number of possible base starts wholly within the observing interval. -/
def window (w : Fin 7) : Nat × Nat :=
  match w.val with
  | 0 => (0,4) | 1 => (1,3) | 2 => (2,2) | 3 => (3,2)
  | 4 => (3,3) | 5 => (3,4) | _ => (2,3)

/-- The one-tick measurement retains only the number of complete bases. -/
def bases (x : Int → Bool) (i : Int) (w : Fin 7) (t : Nat) : Nat :=
  ((List.range (window w).2).map (fun j =>
    (ProductPhysical.calendar x (i+1+((window w).1+j : Nat)) t).toNat)).sum

theorem bases_count (x : Int → Bool) (i : Int) (w : Fin 7) (t : Nat) :
    bases x i w t = count (fun j => (ProductPhysical.calendar x (i+1+j.val) t).toNat) w := by
  have hw : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 := by have := w.isLt; omega
  rcases hw with h|h|h|h|h|h|h <;> subst w <;>
    simp +decide [bases, window, count, List.range_succ, Nat.add_assoc,
      show (3 : Fin 7).val=3 by decide, show (4 : Fin 7).val=4 by decide,
      show (5 : Fin 7).val=5 by decide, show (6 : Fin 7).val=6 by decide]

/-- One fixed straddling interval gives an aperiodic unweighted triangle count. -/
theorem irregular (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ j<lo,x j=false) : ∃ w : Fin 7, ¬PeriodicTail (bases x i w) := by
  let v (t : Nat) (j : Fin 7) := (ProductPhysical.calendar x (i+1+j.val) t).toNat
  obtain ⟨w,hw⟩ := irregular_count v (by
    intro a p hp rep
    apply ProductPhysical.product_calendar_no_common_period x lo i edge left p hp
    intro j
    refine ⟨a,fun t ht => ?_⟩
    have h := rep t ht j
    dsimp only [v] at h
    cases h₁ : ProductPhysical.calendar x (i+1+j.val) (t+p) <;>
      cases h₂ : ProductPhysical.calendar x (i+1+j.val) t <;> simp_all)
  refine ⟨w,?_⟩
  simpa only [funext (bases_count x i w)] using hw

/-- For any requested duration, two windows starting one tick apart eventually
have different total numbers of bases, even after an arbitrary time cutoff.
The spatial interval is fixed before both the cutoff and duration are chosen. -/
theorem seed_forecast : ∃ w : Fin 7, ∀ T p : Nat, 0<p →
    ∃ t ≥ T, ticks (bases seed (-4) w) t p ≠ ticks (bases seed (-4) w) (t+1) p := by
  obtain ⟨w,hw⟩ := irregular seed 0 (-4) (by decide)
    (fun j hj => by simp [seed,show j≠0 by omega])
  exact ⟨w,changing_totals hw⟩

/-- The same guarantee holds for two adjoining, disjoint blocks of any
positive duration, at arbitrarily late times, in one fixed spatial strip. -/
theorem seed_disjoint_forecast : ∃ w : Fin 7, ∀ T p : Nat, 0<p →
    ∃ t ≥ T, ticks (bases seed (-4) w) t p ≠ ticks (bases seed (-4) w) (t+p) p := by
  obtain ⟨w,hw⟩ := irregular seed 0 (-4) (by decide)
    (fun j hj => by simp [seed,show j≠0 by omega])
  exact ⟨w,disjoint_changing_totals hw⟩

end TriangleCountForecast
