module

public import Delayed

/-!
# One self-dual reading on each white tick

Align the eastern neighbour at date v with the western sites at
depths d = 1,…,D on dates v−d+1. The first disagreement of the
western neighbour flips every aligned bit together. Consequently
every self-dual Boolean function distinguishes the same pair on
that very date. It may ignore any proper subset of its inputs.

For a finite observation, supply the first D−1 western neighbour
bits as well as the centre word. Any choice of a common self-dual
function for each white tick then identifies the starting age.
For an infinite observation under a proposed centre period, every
fixed such function gives an aperiodic stream even after masking
all black dates.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen

/-- Coordinate zero is eastern. For d ≥ 1 use site −d at date v−d+1.
The separation theorems use only dates v ≥ D−1. -/
def aligned (D v : Nat) (d : Fin (D+1)) : Bool :=
  if d.val = 0 then cell v 1 else cell (v-(d.val-1)) (-(d.val : Int))

abbrev AlignedReadout (D : Nat) := (Fin (D+1) → Bool) → Bool

/-- Complementing all inputs complements the output. -/
def SelfDual {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x, F (fun j => !x j) = !F x

/-- Black dates carry no information. -/
def alignedMask {D : Nat} (F : AlignedReadout D) (v : Nat) : Bool :=
  cell v 0 || F (aligned D v)

private theorem negRead (D v w : Nat) (east : cell v 1 ≠ cell w 1)
    (west : ∀ d : Nat, 0 < d → d ≤ D →
      cell (v-(d-1)) (-(d:Int)) ≠ cell (w-(d-1)) (-(d:Int))) :
    aligned D w = fun j => !aligned D v j := by
  funext j
  have neg : ∀ a b : Bool, a ≠ b → b = !a := by decide
  unfold aligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact neg _ _ east
  · rw [ite_eq_right z,ite_eq_right z]
    exact neg _ _ (west j.val (by omega) (by omega))

private theorem negMask {D v w : Nat} (white : cell v 0 = false)
    (same : cell v 0 = cell w 0) (flip : aligned D w = fun j => !aligned D v j)
    (F : AlignedReadout D) (dual : SelfDual F) :
    alignedMask F v ≠ alignedMask F w := by
  unfold alignedMask
  rw [← same,white,Bool.false_or,Bool.false_or,flip,dual]
  cases F (aligned D v) <;> decide

/-- A single date separates all self-dual functions simultaneously.
Both aligned vectors lie wholly within their respective recordings. -/
theorem alignedWitness (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧
      aligned D (u+i) = (fun j => !aligned D (t+i) j) ∧
      ∀ F : AlignedReadout D, SelfDual F → alignedMask F (t+i) ≠ alignedMask F (u+i) := by
  obtain ⟨i,hi,late,white,east,west⟩ := delayedWitness t u D lt centerEq initial
  have flip := negRead D (t+i) (u+i) east (fun d pos le => west d pos (by omega))
  exact ⟨i,hi,late,white,flip,negMask white (centerEq _ (by omega)) flip⟩

/-- The self-dual function may vary with the offset. At each white date
only one common function is needed, and only when every coordinate is
inside the window. No reading is required on the last date. -/
theorem alignedAge {t u L D : Nat} (ht : t < L) (hu : u < L)
    (centerEq : ∀ i < L, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1))
    (agree : ∀ i, D ≤ i+1 → i+1 < L → cell (t+i) 0 = false →
      ∃ F : AlignedReadout D, SelfDual F ∧ alignedMask F (t+i) = alignedMask F (u+i)) :
    t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness t u D lt
      (fun i hi => centerEq i (by omega)) initial
    obtain ⟨F,dual,e⟩ := agree i late (by omega) white
    exact (sep F dual e).elim
  · exact eq
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness u t D gt
      (fun i hi => (centerEq i (by omega)).symm) (fun i hi => (initial i hi).symm)
    obtain ⟨F,dual,e⟩ := agree i late (by omega) ((centerEq i (by omega)).trans white)
    exact (sep F dual e.symm).elim

/-- Each fixed self-dual function is aperiodic on the white mask under
an eventually periodic centre. This includes the single-coordinate case. -/
theorem alignedAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (alignedMask F) := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨v,k,late,_,_,_,white,east,west⟩ :=
    simultaneousLag hp per T (max D 1) (Nat.le_refl T) (by omega)
  have flip := negRead D v (v+k*P) east (fun d pos le => by
    rw [show v+k*P-(d-1)=v-(d-1)+k*P by omega]
    exact west d pos (by omega))
  have same := periodic_mul (f := fun t => cell t 0) per k v (by omega)
  exact negMask white same.symm flip F dual (periodic_mul mask k v (by omega)).symm

end Ruliology.CellularAutomata.Rule30Entry
