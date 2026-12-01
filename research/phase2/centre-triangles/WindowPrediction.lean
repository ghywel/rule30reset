import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30Prize

/-! Project an off-centre all-white base onto the singleton centre. Ages refer
to the number of preceding erosion steps certified by a wider white base. -/
namespace PhaseTwo.TriangleProjection

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Prize

/-- A horizontal white interval of odd width at its specified time and midpoint. -/
def Base (a : Nat) (j : Int) (r : Nat) : Prop :=
  ∀ i : Int, j - (r : Int) ≤ i → i ≤ j + (r : Int) → cell a i = false

/-- Even an observer away from the axis gets k+1 white ticks when its distance
from the axis plus k fits inside the base. -/
theorem project {a r k : Nat} {j : Int} (h : Base a j r)
    (west : j - (r : Int) ≤ -(k : Int)) (east : (k : Int) ≤ j + (r : Int)) :
    ∀ u ≤ k, center (a+u) = false := by
  intro u hu
  have clear := Rule30LightCone.evol_eq_false_of_window_false (x := cell a) (t := u) (p := 0)
    (fun i ilo ihi => h i (by omega) (by omega))
  have reset := Rule30ZeroBoundaryBarriers.evol_restart seed a u 0
  simpa only [evol_seed, center] using (show evol seed (a+u) 0 = false from
    reset.symm.trans (by simpa only [evol_seed] using clear))

private theorem periods_advance {f : Nat → Bool} {T P : Nat}
    (rep : ∀ t, T ≤ t → f (t+P) = f t) (a q : Nat) (ha : T ≤ a) :
    f (a+P*q) = f a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, rep _ (by omega), ih]

/-- A full period of white cells would keep the singleton centre white forever. -/
theorem no_white_period {T P a : Nat} (hp : 0 < P) (ha : T ≤ a)
    (rep : ∀ t, T ≤ t → center (t+P) = center t) :
    ¬ (∀ u < P, center (a+u) = false) := by
  intro allWhite
  apply center_not_eventually_constant
  refine ⟨a, false, fun t ht => ?_⟩
  let n := t-a
  have split := Nat.mod_add_div n P
  have time : a+n%P+P*(n/P) = t := by dsimp [n] at *; omega
  rw [← time, periods_advance rep _ _ (by omega)]
  exact allWhite _ (Nat.mod_lt _ hp)

/-- An unbounded inward penetration suffices. The midpoint is free to move
with the observation, provided the white base reaches far enough past zero. -/
theorem problem1_of_penetration
    (hits : ∀ (T k : Nat), ∃ (a : Nat) (j : Int) (r : Nat),
      T ≤ a ∧ Base a j r ∧ j - (r : Int) ≤ -(k : Int) ∧ (k : Int) ≤ j+(r : Int)) :
    Problem1 := by
  rintro ⟨T,P,hp,rep⟩
  obtain ⟨a,j,r,ha,h,w,e⟩ := hits T (P-1)
  exact no_white_period hp ha rep (fun u hu => project h w e u (by omega))

/-- If a present three-cell subtriangle can be traced back A erosion steps,
its ancestor contained the (2A+3)-cell interval at that same midpoint.
A period-P clock cannot have such an ancestor with A+2 ≥ P+|j| in its tail. -/
theorem age_budget {T P a age d : Nat} {j : Int} (hp : 0 < P)
    (ha : T ≤ a) (rep : ∀ t, T ≤ t → center (t+P) = center t)
    (lo : -(d : Int) ≤ j) (hi : j ≤ (d : Int)) (h : Base a j (age+1)) :
    age + 2 < P + d := by
  apply Nat.lt_of_not_ge
  intro bad
  apply no_white_period hp ha rep
  intro u hu
  exact project (k := P-1) h (by omega) (by omega) u (by omega)

/-- In the central seven-site band, a three-white base observed beside an
alternating tail cannot already have survived two erosion steps in that tail. -/
theorem period_two_age {T a age : Nat} {j : Int}
    (ha : T ≤ a) (rep : ∀ t, T ≤ t → center (t+2) = center t)
    (lo : -2 ≤ j) (hi : j ≤ 2) (h : Base a j (age+1)) :
    age < 2 :=
  by have := age_budget (P:=2) (d:=2) (by decide) ha rep lo hi h; omega

end PhaseTwo.TriangleProjection
