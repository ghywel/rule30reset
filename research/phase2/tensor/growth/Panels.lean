module
public import FirstError

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Panels
open Rule30Jen

private def bits (x : Nat) (i : Int) : Bool := if 0 ≤ i then x.testBit i.toNat else false

private def iter (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => let r := iter x t; (r <<< 2) ^^^ ((r <<< 1) ||| r)

/-- Bit k of the packed row belongs to site k−t on tick t. -/
private def row (x t : Nat) (j : Int) := bits (iter x t) (j+t)

private theorem shifted (x i : Nat) (j : Int) :
    bits (x <<< i) j = bits x (j-i) := by
  by_cases a : 0 ≤ j
  · by_cases b : 0 ≤ j-i
    · rw [bits,ite_eq_left a,bits,ite_eq_left b,Nat.testBit_shiftLeft,
        decide_eq_true (by omega : j.toNat ≥ i),show (j-i).toNat=j.toNat-i by omega]
      rfl
    · rw [bits,ite_eq_left a,bits,ite_eq_right b,Nat.testBit_shiftLeft,
        decide_eq_false (by omega : ¬j.toNat ≥ i)]
      rfl
  · rw [bits,ite_eq_right a,bits,ite_eq_right (by omega)]

private theorem rowOrbit (x : Nat) : Orbit (row x) := by
  intro t j
  have h (a b c : Nat) (i : Int) : bits (a ^^^ (b ||| c)) i =
      rule (bits a i) (bits b i) (bits c i) := by
    by_cases hi : 0 ≤ i
    · simp [bits,hi,Nat.testBit_xor,Nat.testBit_or,rule]
    · simp [bits,hi,rule]
  unfold row
  rw [iter,h,shifted,shifted]
  congr 2 <;> omega

private theorem seed : row 1 = cell := by
  funext t j
  induction t generalizing j with
  | zero =>
    simp only [row,iter,bits,Int.natCast_zero,Int.add_zero,cell]
    rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
    split <;> simp <;> omega
  | succ t ih =>
    rw [rowOrbit,orbit_cell,ih,ih,ih]

private def pair (j : Nat) := 1 ||| 2^j

private theorem fromHit (v j : Nat) (pos : 0 < j) (within : j ≤ v+1)
    (early : ∀ t : Fin (v+1), row (pair j) t 0 = row 1 t 0)
    (end0 : row (pair j) (v+1) 0 ≠ row 1 (v+1) 0) :
    FirstEastError v cell v := by
  refine ⟨row (pair j),rowOrbit _,?_,?_,?_⟩
  · intro k hk
    rw [← seed, Nat.sub_self]
    simp only [row,iter,bits,Int.natCast_zero,Int.add_zero,pair,Nat.testBit_or,Nat.testBit_two_pow]
    split
    · rw [decide_eq_false (by omega : ¬ j = k.toNat), Bool.or_false]
    · rfl
  · intro t ht
    rw [Nat.sub_self,Nat.zero_add,← seed]
    exact early ⟨t,by omega⟩
  · rwa [← seed]

/-- One added black at +4 and, in a separate run, at +13 certify
non-determination on both diagrams, with every tick available. -/
theorem bothOpen : ¬Determined 7 cell 7 ∧ ¬Determined 32 cell 32 := by
  constructor
  · exact (firstEastError_iff orbit_cell (by decide) (by rw [← seed];decide +kernel)).mp
      (fromHit 7 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · exact (firstEastError_iff orbit_cell (by decide) (by rw [← seed];decide +kernel)).mp
      (fromHit 32 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel))

/-- Every lossless observer of depth one through five must distinguish
the panels. Arbitrary replacements on all dispensable dates are allowed. -/
theorem compulsory {D : Nat} {F : AlignedReadout D} (hd : 1 ≤ D) (le : D ≤ 5)
    (loss : Full.Lossless F) (label : Nat → Bool)
    (keep : ∀ v ≥ 7, cell v 0 = false → ¬Determined v cell v → label v = F (aligned D v)) :
    label 7 ≠ label 32 := by
  have white : cell 7 0 = false := by rw [← seed]; decide +kernel
  have white' : cell 32 0 = false := by rw [← seed]; decide +kernel
  have patch : SamePatch 4 cell 7 cell 32 := by
    rw [← seed]
    have table : ∀ s d : Fin 5, d.val ≤ s.val →
        row 1 (7-s.val) (-(d.val:Int)) = row 1 (32-s.val) (-(d.val:Int)) := by decide +kernel
    exact ⟨fun s hs d h => table ⟨s,by omega⟩ ⟨d,by omega⟩ h, by decide +kernel⟩
  rw [keep _ (by decide) white bothOpen.1,keep _ (by decide) white' bothOpen.2]
  exact Full.separate hd loss (by omega) (by decide) (by decide) patch white
    (by rw [← seed]; decide +kernel)


theorem equalOpen : ¬Determined 17 cell 17 ∧ ¬Determined 43 cell 43 := by
  constructor
  · exact (firstEastError_iff orbit_cell (by decide) (by rw [← seed];decide +kernel)).mp
      (fromHit 17 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · exact (firstEastError_iff orbit_cell (by decide) (by rw [← seed];decide +kernel)).mp
      (fromHit 43 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel))

/-- Two readings which must agree for every fixed report up to depth five. -/
theorem same {D : Nat} {F : AlignedReadout D} (le : D ≤ 5)
    (label : Nat → Bool)
    (keep : ∀ v ≥ 7, cell v 0 = false → ¬Determined v cell v → label v = F (aligned D v)) :
    label 17 = label 43 := by
  have w : cell 17 0 = false := by rw [← seed]; decide +kernel
  have x : cell 43 0 = false := by rw [← seed]; decide +kernel
  rw [keep _ (by decide) w equalOpen.1,keep _ (by decide) x equalOpen.2]
  have eq : ∀ j, historyAligned (row 1) 5 17 j = historyAligned (row 1) 5 43 j := by
    decide +kernel
  apply congrArg F
  funext j
  unfold aligned
  rw [← seed]
  have pair := eq ⟨j.val,by omega⟩
  unfold historyAligned at pair ⊢
  exact pair

/-- On the single seed, even a decoder with the whole past cannot
fill the dispensable slots to produce period three on [7,43]. -/
theorem noThree {D : Nat} {F : AlignedReadout D} (hd : 1 ≤ D) (le : D ≤ 5)
    (loss : Full.Lossless F) (label : Nat → Bool)
    (keep : ∀ v ≥ 7, cell v 0 = false → ¬Determined v cell v → label v = F (aligned D v)) :
    ¬∀ v ≥ 7, v+3 ≤ 43 → label (v+3) = label v := by
  intro per
  have rep (s : Nat) (h : 7 ≤ s) (k : Nat) (hk : s+3*k ≤ 43) :
      label (s+3*k) = label s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc] at hk ⊢
      rw [per _ (by omega) hk,ih (by omega)]
  have e : label 43 = label 7 := rep 7 (by decide) 12 (by decide)
  have f : label 32 = label 17 := rep 17 (by decide) 5 (by decide)
  exact compulsory hd le loss label keep (e.symm.trans ((same le label keep).symm.trans f.symm))

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Panels
