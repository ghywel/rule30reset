import TracePairs

/-! Exact physical multiplicity of a pair word conditional on the east. -/
namespace PairFibre

open Ruliology.CellularAutomata.Rule30Realization (evol rh rule_left)
open TracePairs (Row Read Fits Ordered finite_fibre cell)

def reads (k i : Nat) : Read := if i ≤ k then cell 0 i else cell (-1) k

theorem pivot (k i : Nat) (hi : i < k+2) : (reads k i).pivot = -(i:Int) := by
  by_cases h : i ≤ k <;> simp [reads,h,cell] <;> omega

def outside (k : Nat) (R x : Row) :=
  ∀ z, z < -((k:Int)+1) ∨ 0 < z → x z = R z

def skeleton (k : Nat) (R : Row) (c : Nat → Bool) (last : Bool) (x : Row) :=
  outside k R x ∧ (∀ i ≤ k, evol x i 0 = c i) ∧ evol x k (-1) = last

theorem fits_iff (k : Nat) (R : Row) (c : Nat → Bool) (last : Bool) (x : Row) :
    Fits (reads k) (k+2) R (fun i => if i ≤ k then c i else last) x ↔
      skeleton k R c last x := by
  constructor
  · rintro ⟨away, hits⟩
    refine ⟨fun z hz => away z (fun i hi => ?_), ?_, ?_⟩
    · rw [pivot k i hi]
      omega
    · intro i hi
      simpa [reads,hi,cell] using hits i (by omega)
    · simpa [reads,cell,show ¬k+1≤k by omega] using hits (k+1) (by omega)
  · rintro ⟨out,centre,west⟩
    constructor
    · intro z hz
      apply out
      by_cases small : z < -((k:Int)+1)
      · exact Or.inl small
      · right
        apply Classical.byContradiction
        intro nonpos
        have index : (-z).toNat < k+2 := by omega
        have h := hz (-z).toNat index
        rw [pivot _ _ index] at h
        omega
    · intro i hi
      by_cases middle : i ≤ k
      · simpa [reads,middle,cell] using centre i middle
      · simpa [reads,middle,cell] using west

/-- For any fixed eastern start and exterior, the n centre observations
and the single final west observation are exactly n+1 independent bits. -/
theorem unique_skeleton (k : Nat) (R : Row) (c : Nat → Bool) (last : Bool) :
    ∃ x, skeleton k R c last x ∧ ∀ y, skeleton k R c last y → y=x := by
  have order : Ordered (reads k) (k+2) := by
    intro i j lt hj
    rw [pivot k j hj,pivot k i (by omega)]
    omega
  obtain ⟨x,hx,hy⟩ := finite_fibre (reads k) (k+2) order R
    (fun i => if i ≤ k then c i else last)
  exact ⟨x,(fits_iff ..).1 hx,fun y h => hy y ((fits_iff ..).2 h)⟩

theorem driven_agrees (k : Nat) (R x : Row) (c : Nat → Bool)
    (out : outside k R x) (centre : ∀ i ≤ k, evol x i 0 = c i)
    (t : Nat) (ht : t ≤ k) (j : Int) (hj : 1 ≤ j) : evol x t j = rh R c t j := by
  induction t generalizing j with
  | zero => exact out j (Or.inr (by omega))
  | succ t ih =>
    simp only [evol,rh]
    rw [ih (by omega) j hj, ih (by omega) (j+1) (by omega)]
    by_cases edge : j=1
    · subst j
      simp [centre t (by omega)]
    · rw [ite_eq_right edge, ih (by omega) (j-1) (by omega)]

def physical (k : Nat) (R : Row) (c w : Nat → Bool) (x : Row) :=
  outside k R x ∧ (∀ i ≤ k, evol x i 0 = c i) ∧ ∀ i ≤ k, evol x i (-1) = w i

def compatible (k : Nat) (R : Row) (c w : Nat → Bool) :=
  ∀ t < k, w t = xor (c (t+1)) (c t || rh R c t 1)

theorem skeleton_west (k : Nat) (R x : Row) (c : Nat → Bool) (last : Bool)
    (hx : skeleton k R c last x) (t : Nat) (ht : t < k) :
    evol x t (-1) = xor (c (t+1)) (c t || rh R c t 1) := by
  have inv := rule_left (evol x t (-1)) (evol x t 0) (evol x t 1)
  change evol x t (-1) = xor (evol x (t+1) 0) (evol x t 0 || evol x t 1) at inv
  rw [hx.2.1 (t+1) (by omega),hx.2.1 t (by omega),
      driven_agrees k R x c hx.1 hx.2.1 t (by omega) 1 (by decide)] at inv
  exact inv

/-- Fix the right half and every nonpivot site. A physical pair word of
length k+1 has exactly one filling of its k+2 pivot cells iff the eastern
start satisfies its k driven-mask constraints; incompatible words have none. -/
theorem physical_fibre (k : Nat) (R : Row) (c w : Nat → Bool) :
    (∃ x, physical k R c w x) ↔ compatible k R c w := by
  constructor
  · rintro ⟨x,out,centre,west⟩ t ht
    have sk : skeleton k R c (w k) x := ⟨out,centre,west k (by omega)⟩
    exact (west t (by omega)).symm.trans (skeleton_west k R x c (w k) sk t ht)
  · intro masks
    obtain ⟨x,sk,_⟩ := unique_skeleton k R c (w k)
    refine ⟨x,sk.1,sk.2.1,fun i hi => ?_⟩
    by_cases last : i = k
    · simpa [last] using sk.2.2
    · exact (skeleton_west k R x c (w k) sk i (by omega)).trans (masks i (by omega)).symm

theorem physical_unique (k : Nat) (R : Row) (c w : Nat → Bool) (x y : Row)
    (hx : physical k R c w x) (hy : physical k R c w y) : x=y := by
  obtain ⟨z,_,only⟩ := unique_skeleton k R c (w k)
  exact (only x ⟨hx.1,hx.2.1,hx.2.2 k (by omega)⟩).trans
    (only y ⟨hy.1,hy.2.1,hy.2.2 k (by omega)⟩).symm

end PairFibre
