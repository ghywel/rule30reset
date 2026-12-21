module
public import Three
public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30HorizontalVocabulary
open Rule30HorizontalVocabulary.ParityBarrier Rule30HorizontalVocabulary.BackwardBarrier

private def launch (sparse : Bool) (a : Int) (i : Int) : Bool :=
  if sparse then decide ((a+i)%5 = 4) else decide ((a+i)%5 < 3)

private theorem repeats (sparse : Bool) (a : Int) : Periodic 5 (launch sparse a) := by
  intro i
  have e : (a+(i+(5:Nat)))%5 = (a+i)%5 := by omega
  simp only [launch,e]

/-- Once the start time and distance from the left edge are sufficiently
large, the three-column deadline improves by any fixed additive amount. -/
theorem early_bound (b : Nat) :
    ∃ L : Nat, ∀ {s : Nat} {j : Int} {N : Nat}, L ≤ s → (L : Int) ≤ s+j →
      Band cell s j N → (N : Int)+b ≤ s+j := by
  obtain ⟨E,he,T,barrier⟩ := no_periodic_strip (b+2) 5 (by decide)
  refine ⟨E+T,fun {s j N} age far h => ?_⟩
  apply Classical.byContradiction
  intro long
  let A := triple cell s j
  let sparse := (A == (false,true,false))
  let q := phase A
  apply barrier s (by omega) _ (repeats sparse ((q:Int)-s-j))
  intro i lo hi
  let m := ((s:Int)+j-i).toNat
  have eq : (m:Int) = s+j-i := by unfold m; omega
  have z : cell s (j-m) = initialBit sparse (q+4*m) :=
    congrArg Prod.fst (start_row law_seed h (by omega) m (by omega))
  have e : i-s=j-m := by omega
  unfold edgeRow
  rw [e,z]
  cases sparse <;> simp only [initialBit, Bool.false_eq_true, launch, ↓reduceIte, bit, decide_eq_decide] <;> omega

/-- For each fixed gain b, every sufficiently late interval from a
through 2a−b contains an empty transition in the centre band. -/
theorem early_empty (b : Nat) :
    ∃ A : Nat, ∀ a ≥ A, ∃ t, a ≤ t ∧ t ≤ 2*a-b ∧
      active (triple cell (t-1) (-1)) (triple cell t (-1)) = false := by
  obtain ⟨L,lim⟩ := early_bound b
  refine ⟨L+b+2,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro no
  have h : Band cell (a-1) (-1) (a+1-b) := by
    intro k hk
    cases e : active (triple cell (a-1+k) (-1)) (triple cell (a-1+k+1) (-1)) with
    | true => rfl
    | false => exact False.elim (no ⟨a-1+k+1,by omega,by omega,e⟩)
  have := lim (by omega) (by omega) h
  omega

end Ruliology.CellularAutomata.Rule30EventWords
