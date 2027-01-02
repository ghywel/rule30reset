import Waves
import Rule30TwoColumns
import Rule30RingEdges
import Ruliology.CellularAutomata.Rule30DrivenLeft

/-! Consequences using S75 and S76. No restrictions on the initial eastern half
    for the exact test. The no-edge theorem uses finiteness on both sides. -/
namespace Moving
open Ruliology.CellularAutomata Rule30Realization Rule30TwoColumns Rule30RingEdges

theorem period (A : Table) (s j : Int) : W A (j+A.n+s) = W A (j+s) := by
  unfold W phase
  rw [show j+A.n+s=j+s+A.n by omega,Int.add_emod]; simp

private theorem dist (n : Nat) (v : Int) (h : 0<n) : v ≤ n*v.toNat := by
  have a := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ n by omega)
    (show (0:Int) ≤ v.toNat by omega)
  rw [Int.one_mul] at a
  omega

theorem fast_iff (A : Table) (h : Checked A) {x : Moving.Row} {s i : Int}
    (f : Front A x s i) :
    TwoRepeat x ↔ ∀ t : Nat, ∀ v : Int, 2*(v-i)+A.cap < A.push*(t:Int) →
      evol x t v = W A (v+(s+A.s*t)) := by
  have q := background_iff (e := fun j => W A (j+s)) h.1 (period A s)
    (b := i-1) (y := x) (fun j hj => f.1 j (by omega))
  rw [q]
  constructor
  · rintro ⟨c,S,e⟩ t v bound
    by_cases z : evol x t v = W A (v+(s+A.s*t))
    · exact z
    obtain ⟨j,u⟩ := enter A h f z bound
    let b := S+(j-c).toNat
    have a : S ≤ t+A.h*b := by
      have := Nat.mul_le_mul_right b (show 1 ≤ A.h by exact h.2.1)
      unfold b at *; omega
    have d : j-A.wind*(b:Int) ≤ c := by
      have := dist A.wind (j-c) h.2.2.2.1
      unfold b
      rw [Int.natCast_add,Int.mul_add]
      have hn : (0:Int) ≤ (A.wind:Int)*S := Int.mul_nonneg (by omega) (by omega)
      omega
    have same := e _ a _ d
    rw [untouched A h] at same
    exact False.elim ((forever A h u b).1.2 same)
  · intro eq
    refine ⟨i,A.cap+1,?_⟩
    intro t ht j hj
    rw [untouched A h,eq t j]
    have a := Nat.mul_le_mul_right t (show 1 ≤ A.push by have := h.2.2.1; omega)
    simp only [Nat.one_mul] at a
    omega

theorem no_edge (A : Table) (h : Checked A) (s : Int) (x : Moving.Row)
    (c : Nat → Bool) (T P : Nat) : ¬AtEdge c (fun i => W A (i+s)) x T P := by
  intro e
  obtain ⟨ne,r,east⟩ := e.change
  obtain ⟨l,west⟩ := e.west
  have y : ∃ j, x j ≠ W A (j+s) := by
    by_cases z : ∃ j, x j ≠ W A (j+s)
    · exact z
    exact False.elim (ne (funext fun j => Classical.byContradiction fun g => z ⟨j,g⟩))
  obtain ⟨w,b⟩ := y
  have lo : l < w := by
    by_cases g : w ≤ l
    · exact False.elim (b (west w g 0))
    omega
  have hi : w ≤ r := by
    by_cases g : r < w
    · exact False.elim (b (east w g))
    omega
  obtain ⟨n,a,m⟩ := Rule30DrivenLeft.exists_least_nat
    (P := fun k => x (l+k) ≠ W A (l+k+s)) ⟨(w-l).toNat,by rw [show l+((w-l).toNat:Int)=w by omega]; exact b⟩
  have f : Front A x s (l+n) := by
    refine ⟨fun j hj => ?_,a⟩
    by_cases g : j ≤ l
    · exact west j g 0
    have eq := m (j-l).toNat (by omega)
    rw [show l+((j-l).toNat:Int)=j by omega] at eq
    exact Classical.byContradiction eq
  have two : TwoRepeat x :=
    (background_iff (e := fun j => W A (j+s)) h.1 (period A s) (b := l)
      (y := x) (fun j hj => west j hj 0)).mpr ⟨l,0,fun t _ j hj => west j hj t⟩
  let t := (2*(r-(l+n))+A.cap+1).toNat
  have v : (3:Int)*t ≤ A.push*(t:Int) :=
    Int.mul_le_mul_of_nonneg_right (by have := h.2.2.1; omega) (by omega)
  have right : ∀ j, r+t < j → evol x t j = W A (j+(s+A.s*t)) := by
    intro j hj
    rw [← untouched A h s]
    apply Rule30LightCone.evol_window
    intro j' hj' _
    exact east _ (by omega)
  have all : evol x t = evol (fun j => W A (j+s)) t := by
    funext j
    rw [untouched A h]
    by_cases g : r+t < j
    · exact right _ g
    exact (fast_iff A h f).mp two _ j (by unfold t at *; omega)
  obtain ⟨j,z,_⟩ := escape A h f t
  apply z.2
  rw [all,untouched A h]

end Moving
