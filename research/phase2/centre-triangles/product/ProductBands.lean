import FourBands
import FourLogic
import SevenSite

/-! Read a width-three triangle record from a physical strip, and apply the
masked Jen theorem at any adjacent pair in that strip. -/
namespace ProductPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open TriangleFourPhysical

/-- Calendar of ordinary two-row white triangles with base midpoint j. -/
def calendar (x : Int → Bool) (j : Int) (t : Nat) : Bool :=
  !(evol x t (j-1) || evol x t j || evol x t (j+1))

theorem calendar_triangle (x : Int → Bool) (j : Int) (t : Nat) :
    calendar x j t=true ↔ Rule30TriangleBand.Triangle x t j := by
  simp only [calendar,Bool.not_eq_true',Bool.or_eq_false_iff,
    Rule30TriangleBand.Triangle]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,b,c,?_⟩
    change rule (evol x t (j-1)) (evol x t j) (evol x t (j+1)) = false
    rw [a,b,c];rfl
  · exact fun ⟨a,b,c,_⟩ => ⟨⟨a,b⟩,c⟩

private theorem zero_bits : ∀ s : Fin 8, s.val=0 ↔
    !(s.val.testBit 0 || s.val.testBit 1 || s.val.testBit 2)=true := by decide +kernel

theorem zero_calendar (x : Int → Bool) (i : Int) (j t : Nat) :
    row x i 3 j t=0 ↔ calendar x (i+1+j) t=true := by
  let s : Fin 8 := ⟨row x i 3 j t,bounded x i 3 j t⟩
  have h := zero_bits s
  dsimp [s] at h
  rw [bits,bits,bits] at h
  simpa [calendar,show i+1+j-1=i+j by omega,show i+1+j=i+j+1 by omega,
    show i+j+1+1=i+j+2 by omega] using h

private theorem shifted_mask (x : Int → Bool) (i : Int) (w j k t : Nat) (hk : k+1<w) :
    TriangleFour.mask (row x i w j t >>> k) = masked (row x i 2 (j+k) t) := by
  unfold TriangleFour.mask masked
  simp only [Nat.testBit_shiftRight,bits]
  simp [hk,show k<w by omega,Int.add_assoc]

theorem jen_shift (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ p<lo,x p=false) (w j k : Nat) (hk : k+1<w) (T Q : Nat) (pos : 0<Q)
    (per : ∀ t≥T, TriangleFour.mask (row x i w j (t+Q) >>> k) =
      TriangleFour.mask (row x i w j t >>> k)) : False := by
  apply jen x lo i edge left 2 (j+k) (by decide) T Q pos
  intro t ht
  simpa only [shifted_mask x i w j k _ hk] using per t ht

/-- A finite list of individually periodic records shares some positive period. -/
theorem synchronize (f : Nat → Nat → Bool) (n : Nat)
    (per : ∀ j<n, EventuallyPeriodic (f j)) :
    ∃ P, 0<P ∧ ∀ j<n, ∃ T, ∀ t≥T, f j (t+P)=f j t := by
  induction n with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨P,hP,old⟩ := ih (fun j hj => per j (by omega))
    obtain ⟨S,Q,hQ,new⟩ := per n (by omega)
    refine ⟨P*Q,Nat.mul_pos hP hQ,?_⟩
    intro j hj
    by_cases h : j<n
    · obtain ⟨T,before⟩ := old j h
      exact ⟨T,fun t ht => by simpa [Nat.mul_comm Q P] using periodic_mul before Q t ht⟩
    · have : j=n := by omega
      subst j
      exact ⟨S,fun t ht => periodic_mul new P t ht⟩

/-- If the centre takes two successive alternating steps, the two cells
immediately west of it cannot both be white at the first step. -/
private theorem west_pair_rule : ∀ ll l c r r' : Bool,
    rule l c r = !c → rule (rule ll l c) (rule l c r) r' = !(rule l c r) →
    (ll || l)=true := by decide +kernel

/-- Alternation excludes the three triangle midpoints from j−2 through j. -/
theorem alternating_exclusions (x : Int → Bool) (j : Int) (T : Nat)
    (alt : ∀ t≥T, evol x (t+1) j = !(evol x t j)) (t : Nat) (ht : T≤t) :
    calendar x (j-2) t=false ∧ calendar x (j-1) t=false ∧ calendar x j t=false := by
  have a := alt t ht
  have b := alt (t+1) (by omega)
  have west : (evol x t (j-2) || evol x t (j-1))=true := by
    apply west_pair_rule _ _ (evol x t j) (evol x t (j+1)) (evol x (t+1) (j+1)) a
    simpa only [evol,show j-1-1=j-2 by omega,show j-1+1=j by omega] using b
  have absent (s : Int) (h : Rule30TriangleBand.Triangle x t s → False) :
      calendar x s t=false := by
    cases e : calendar x s t with
    | false => rfl
    | true => exact False.elim (h ((calendar_triangle ..).1 e))
  refine ⟨absent _ (fun ⟨_,m,r,_⟩ => ?_), absent _ (fun ⟨l,m,_,_⟩ => ?_),
    absent _ (fun ⟨_,m,_,n⟩ => ?_)⟩
  · rw [show j-2+1=j-1 by omega] at r
    simp [m,r] at west
  · rw [show j-1-1=j-2 by omega] at l
    simp [l,m] at west
  · simp [m,n] at a

end ProductPhysical
