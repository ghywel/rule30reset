module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal

/-!
# A cycle of one-sided switches collapses to two compulsory dates

Compare a closed walk of western words. Each step needs only the first
disagreement date on the source side to be compulsory. The shortest
split gives two opposite source bits with the same preceding word.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Switches
open Rule30Jen

private theorem leastStep (s : Nat → Nat) {n : Nat} (pos : 0 < n) :
    ∃ a < n, ∀ j < n, s a ≤ s j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 < n
    · obtain ⟨a,ha,le⟩ := ih h
      by_cases e : s a ≤ s n
      · refine ⟨a,by omega,fun j hj => ?_⟩
        by_cases last : j = n
        · exact last.symm ▸ e
        exact le j (by omega)
      · refine ⟨n,by omega,fun j hj => ?_⟩
        by_cases last : j = n
        · simp only [last, Nat.le_refl]
        have := le j (by omega)
        omega
    · exact ⟨0,by omega,fun j hj => by simp only [show j=0 by omega,Nat.le_refl]⟩

private theorem opposite (b : Nat → Bool) {a n : Nat} (ha : a < n)
    (loop : b n = b 0) (jump : b a ≠ b (a+1)) :
    ∃ j < n, b j ≠ b a ∧ b (j+1) = b a := by
  apply Classical.byContradiction
  intro no
  have back (k : Nat) (hk : k < n) (h : b (k+1) = b a) : b k = b a :=
    Classical.byContradiction fun ne => no ⟨k,hk,ne,h⟩
  have walk (j k : Nat) (h : j+k ≤ n) (e : b (j+k) = b a) : b j = b a := by
    induction k with
    | zero => exact e
    | succ k ih => exact ih (by omega) (back _ (by omega) e)
  have last : b n = b a := loop.trans (walk 0 a (by omega) (by simp))
  exact jump (walk (a+1) (n-(a+1)) (by omega)
    (by rw [show a+1+(n-(a+1))=n by omega]; exact last)).symm

/-- If a closed walk has a compulsory split on the departing side of
every edge, some two sources have compulsory splits against each other.
No centre or report periodicity is assumed. -/
theorem cyclePair {m n : Nat} (t s : Nat → Nat) (openAt : Nat → Prop)
    (pos : 0 < n) (loop : t n = t 0)
    (edge : ∀ j < n, m ≤ s j ∧ openAt (t j+s j) ∧
      cell (t j+s j) (-1) ≠ cell (t (j+1)+s j) (-1) ∧
      ∀ i < s j, cell (t j+i) (-1) = cell (t (j+1)+i) (-1)) :
    ∃ a < n, ∃ b < n, ∃ k ≥ m, t a < t b ∧ openAt (t a+k) ∧ openAt (t b+k) ∧
      cell (t a+k) (-1) ≠ cell (t b+k) (-1) ∧
      ∀ i < k, cell (t a+i) (-1) = cell (t b+i) (-1) := by
  obtain ⟨a,ha,le⟩ := leastStep s pos
  obtain ⟨late,oa,da,_⟩ := edge a ha
  obtain ⟨b,hb,db,ret⟩ := opposite (fun j => cell (t j+s a) (-1)) ha
    (by rw [loop]) da
  obtain ⟨_,ob,_,wb⟩ := edge b hb
  have eq : s b = s a := by
    have := le b hb
    by_cases h : s a < s b
    · exact (db ((wb _ h).trans ret)).elim
    omega
  rw [eq] at ob
  have shared (i : Nat) (hi : i < s a) (j : Nat) (hj : j ≤ n) :
      cell (t j+i) (-1) = cell (t 0+i) (-1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have e := le j (by omega)
      exact ((edge j (by omega)).2.2.2 i (by omega)).symm.trans (ih (by omega))
  rcases Nat.lt_trichotomy (t a) (t b) with lt | e | gt
  · exact ⟨a,ha,b,hb,s a,late,lt,oa,ob,Ne.symm db,
      fun i hi => (shared i hi a (by omega)).trans (shared i hi b (by omega)).symm⟩
  · exact (db (by rw [e])).elim
  · exact ⟨b,hb,a,ha,s a,late,gt,ob,oa,db,
      fun i hi => (shared i hi b (by omega)).trans (shared i hi a (by omega)).symm⟩


/-- Full-memory application. Centre agreement up to the larger start and
report agreement at the candidate splits suffice. Only the departing side
of each switch needs to be a compulsory white date. -/
theorem noClock {D n : Nat} {F : AlignedReadout D} (hd : 1 ≤ D)
    (loss : Full.Lossless F) (t s : Nat → Nat) (label : Nat → Bool)
    (pos : 0 < n) (loop : t n = t 0)
    (edge : ∀ j < n, D-1 ≤ s j ∧
      (cell (t j+s j) 0 = false ∧ ¬Determined (t j+s j) cell (t j+s j)) ∧
      cell (t j+s j) (-1) ≠ cell (t (j+1)+s j) (-1) ∧
      ∀ i < s j, cell (t j+i) (-1) = cell (t (j+1)+i) (-1))
    (keep : ∀ j < n, ∀ i ≥ D-1, cell (t j+i) 0 = false →
      ¬Determined (t j+i) cell (t j+i) → label (t j+i) = F (aligned D (t j+i)))
    (centres : ∀ a < n, ∀ b < n, t a < t b →
      ∀ i ≤ t b, cell (t a+i) 0 = cell (t b+i) 0) :
    ∃ a < n, ∃ b < n, ∃ k < t b, label (t a+k) ≠ label (t b+k) := by
  obtain ⟨a,ha,b,hb,k,hk,lt,oa,ob,diff,ini⟩ :=
    cyclePair t s (fun v => cell v 0 = false ∧ ¬Determined v cell v) pos loop edge
  have c := centres a ha b hb lt
  obtain ⟨i,hi,dep,_,_,_,tri⟩ := witnessPatch (t a) (t b) (k+1) lt c ini
  have split : i = k := by
    by_cases long : k < i
    · exact (diff (tri k 1 (by omega))).elim
    omega
  subst i
  have patch : SamePatch k cell (t a+k) cell (t b+k) := by
    refine ⟨fun j hj d h => ?_,?_⟩
    · rw [show t a+k-j=t a+(k-j) by omega,show t b+k-j=t b+(k-j) by omega]
      exact tri (k-j) d (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact c _ (by omega)
  refine ⟨a,ha,b,hb,k,hi,?_⟩
  rw [keep a ha k hk oa.1 oa.2, keep b hb k hk ob.1 ob.2]
  exact Full.separate hd loss hk (by omega) (by omega) patch oa.1 diff

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Switches
