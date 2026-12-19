module

public import Ruliology.CellularAutomata.Rule30WesternTrace
public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# Seven copies and two differences on an alternating tail

Use the black-first convention of Rule30PeriodTwo and the reconstruction
of Rule30WesternTrace. The seven sites +1, −1, ..., −6 have fixed readings
of one bit up to signs. The next two western sites read its difference.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AlternatingCopies
open Rule30Jen Rule30Prize Rule30PeriodTwo Rule30WesternPeriodTwo

/-- A four-letter golden word suffices. -/
private theorem bits (s : Nat → Bool) (gold : ∀ j, (s j || s (j+1)) = true) :
    west s 4 2 = !s 2 ∧ west s 5 4 = s 2 ∧ west s 6 1 = !s 2 ∧
    west s 7 1 = !(s 2 ^^ s 3) ∧ west s 8 0 = (s 2 ^^ s 3) := by
  have a := gold 0
  have b := gold 1
  have c := gold 2
  simp only [west, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff,
    decide_true, decide_false, ite_true, ite_false]
  revert a b c
  generalize s 0 = w, s 1 = x, s 2 = y, s 3 = z
  revert w x y z
  decide +kernel

/-- The odd ticks sample site −1 when the centre is white. -/
def gate (T k : Nat) := cell (T+2*k+1) (-1)

/-- Set t = T + 2k. At the white tick t+5, the bit g at −1 is visible
at six other sites. Its change two ticks later is visible at two more. -/
theorem copies {T : Nat} (h : ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false)
    (k : Nat) :
    let t := T+2*k
    let g := gate T (k+2)
    let d := g ^^ gate T (k+3)
    cell (t+5) (-1) = g ∧ cell (t+5) 1 = !g ∧ cell (t+5) (-2) = !g ∧
    cell (t+4) (-3) = g ∧ cell (t+2) (-4) = !g ∧ cell (t+4) (-5) = g ∧
    cell (t+1) (-6) = !g ∧ cell (t+1) (-7) = !d ∧ cell t (-8) = d := by
  let s := fun j => gate T (k+j)
  have pair (j : Nat) : (s j || s (j+1)) = true := by
    cases e : s j
    · have y := golden h (k+j) e
      have f : s (j+1) = true := by
        unfold s gate
        rw [show T+2*(k+(j+1))+1=T+2*(k+j)+3 by omega]
        exact y
      rw [f]; rfl
    · rfl
  have z := bits s pair
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold gate
    rw [show T+2*k+5=T+2*(k+2)+1 by omega]
  · rw [show T+2*k+5=T+2*(k+2)+1 by omega]; exact p1_odd h _
  · rw [show T+2*k+5=T+2*(k+2)+1 by omega]; exact m2_odd h _
  · rw [show T+2*k+4=T+2*(k+2) by omega]; exact m3_even h _
  · exact ⟨(reconstruct h k 4 2).trans z.1, (reconstruct h k 5 4).trans z.2.1,
      (reconstruct h k 6 1).trans z.2.2.1, (reconstruct h k 7 1).trans z.2.2.2.1,
      (reconstruct h k 8 0).trans z.2.2.2.2⟩

/-- A periodic gate would make the adjacent columns −1 and 0 periodic. -/
theorem gateLive {T : Nat} (h : ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false) :
    ¬ EventuallyPeriodic (gate T) := by
  rintro ⟨K,q,hq,p⟩
  have clock : EventuallyPeriodic (fun t => cell t 0) := by
    refine ⟨T,2,by decide,fun t ht => ?_⟩
    dsimp only
    obtain ⟨k,hk|hk⟩ : ∃ k, t = T+2*k ∨ t = T+2*k+1 := ⟨(t-T)/2,by omega⟩
    · rw [hk,show T+2*k+2 = T+2*(k+1) by omega,(h _).1,(h _).1]
    · rw [hk,show T+2*k+1+2 = T+2*(k+1)+1 by omega,(h _).2,(h _).2]
  have adj : EventuallyPeriodic (fun t => cell t (-1)) := by
    refine ⟨T+2*K,2*q,by omega,fun t ht => ?_⟩
    dsimp only
    obtain ⟨k,hk|hk⟩ : ∃ k, t = T+2*k ∨ t = T+2*k+1 := ⟨(t-T)/2,by omega⟩
    · rw [hk,show T+2*k+2*q = T+2*(k+q) by omega,m1_even h,m1_even h]
    · rw [hk,show T+2*k+1+2*q = T+2*(k+q)+1 by omega]
      exact p k (by omega)
  exact (by decide : (-1 : Int) ≠ 0) (periodic_column_unique _ _ adj clock)

def change (t : Nat) (i : Int) := cell t i ^^ cell (t+2) i

/-- Recover the same difference from each of nine separate sites. -/
theorem nine {T : Nat} (h : ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false)
    (k : Nat) :
    let t := T+2*k
    let d := gate T (k+2) ^^ gate T (k+3)
    change (t+5) (-1) = d ∧ change (t+5) 1 = d ∧ change (t+5) (-2) = d ∧
    change (t+4) (-3) = d ∧ change (t+2) (-4) = d ∧ change (t+4) (-5) = d ∧
    change (t+1) (-6) = d ∧ (!cell (t+1) (-7)) = d ∧ cell t (-8) = d := by
  obtain ⟨a,b,c,e,f,g,i,j,l⟩ := copies h k
  obtain ⟨a',b',c',e',f',g',i',_⟩ := copies h (k+1)
  have neg : ∀ u v : Bool, ((!u) ^^ (!v)) = (u ^^ v) := by decide
  dsimp only [change]
  rw [a,b,c,e,f,g,i,j,l, show T+2*k+5+2=T+2*(k+1)+5 by omega,show T+2*k+4+2=T+2*(k+1)+4 by omega,
      show T+2*k+2+2=T+2*(k+1)+2 by omega,show T+2*k+1+2=T+2*(k+1)+1 by omega,
      a',b',c',e',f',g',i',show k+1+2=k+3 by omega]
  simp only [neg, Bool.not_not, and_self]

open Rule30WhitePhaseComplexity Rule30BerlekampMassey

/-- After any common prefix deletion, the bit in 'nine' has linear
complexity strictly over half at arbitrarily large common lengths. -/
theorem changesHigh {T : Nat} (h : ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false)
    (s M : Nat) :
    ∃ n ≥ M, n < 2 * linComp (fun k => gate T (s+k+2) ^^ gate T (s+k+3)) n := by
  apply Classical.byContradiction
  intro no
  apply gateLive h
  apply (low_iff _).1
  refine ⟨s+2,0,[],M,fun n hn => ?_⟩
  apply Nat.le_of_not_gt
  intro hi
  apply no
  refine ⟨n,hn,?_⟩
  have eq : differences [0] (dropSamples (s+2) (gate T)) =
      (fun k => gate T (s+k+2) ^^ gate T (s+k+3)) := by
    funext k
    simp only [differences,dropSamples]
    rw [show s+2+k=s+k+2 by omega,show s+2+(k+(0+1))=s+k+3 by omega]
  rwa [eq] at hi

end Ruliology.CellularAutomata.Rule30AlternatingCopies
