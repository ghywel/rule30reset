module
public import Physical
import all Panels

/-!
# Sharp switch from depth six to seven for period five on [7,76]

The proof uses packed rows from the earlier two-panel check.
All launches have the original seed at nonpositive sites.
-/
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Six
open Rule30Jen Rule30Realization Panels

private theorem hit (v x : Nat) (odd : x.testBit 0 = true)
    (early : ∀ t : Fin (v+1), row x t 0 = row 1 t 0)
    (last : row x (v+1) 0 ≠ row 1 (v+1) 0) : ¬ Determined v cell v ∧ cell v 0 = false := by
  have h : Arrival.Hit (fun i => x.testBit (i+1)) v := by
    have rows (t : Nat) (j : Int) :
        evol (Arrival.launch (fun i => x.testBit (i+1))) t j = row x t j := by
      induction t generalizing j with
      | zero =>
        simp only [evol,Arrival.launch,row,iter,bits,Int.natCast_zero,Int.add_zero]
        split
        · rw [ite_eq_left (by omega),show j.toNat-1+1=j.toNat by omega]
        · by_cases eq : j = 0
          · subst j
            simp [cell,odd]
          · rw [ite_eq_right (by omega)]
            simp [cell,eq]
      | succ t ih => rw [evol,rowOrbit,ih,ih,ih]
    refine ⟨fun t ht => ?_,?_⟩
    · rw [rows,← Panels.seed]; exact early ⟨t,by omega⟩
    · rwa [rows,← Panels.seed]
  have a := (Arrival.hit_iff v).mp ⟨_,h⟩
  have white : cell v 0 = false := by
    have b := h.1 v (Nat.le_refl _)
    have west (t : Nat) (ht : t ≤ v) (j : Int) (hj : j ≤ 0) :
        evol (Arrival.launch (fun i => x.testBit (i+1))) t j = cell t j := by
      induction t generalizing j with
      | zero => simp [evol,Arrival.launch,show ¬0 < j by omega]
      | succ t ih =>
        by_cases e : j=0
        · exact e.symm ▸ h.1 _ ht
        rw [evol,cell,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
          ih (by omega) _ (by omega)]
    cases c : cell v 0 with
    | false => rfl
    | true =>
      apply False.elim
      apply h.2
      rw [evol,cell,b,c,west v (by omega) _ (by omega)]
      simp [rule]
  exact ⟨(firstEastError_iff orbit_cell (Nat.le_refl _) white).mp a,white⟩

public def Valid (D : Nat) (F : AlignedReadout D) (L : Nat → Bool) : Prop :=
  Full.Lossless F ∧
    (∀ v, 7 ≤ v → v ≤ 76 → cell v 0 = false → ¬Determined v cell v → L v = F (aligned D v)) ∧
    (∀ v, 7 ≤ v → v+5 ≤ 76 → L (v+5) = L v)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Six compulsory dates exclude every lossless observer through depth six. -/
public theorem noFive {D : Nat} (hd : 1 ≤ D) (le : D ≤ 6) (F : AlignedReadout D) (L : Nat → Bool) :
    ¬ Valid D F L := by
  rintro ⟨ok,keep,clock⟩
  have p (s k : Nat) (lo : 7 ≤ s) (hi : s+5*k ≤ 76) : L (s+5*k)=L s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at hi ⊢
      rw [clock _ (by omega) hi, ih (by omega)]
  have a7 := hit 7 17 (by decide) (by decide +kernel) (by decide +kernel)
  have k7 := keep 7 (by decide) (by decide) a7.2 a7.1
  have a17 := hit 17 65 (by decide) (by decide +kernel) (by decide +kernel)
  have k17 := keep 17 (by decide) (by decide) a17.2 a17.1
  have a21 := hit 21 5326613 (by decide) (by decide +kernel) (by decide +kernel)
  have k21 := keep 21 (by decide) (by decide) a21.2 a21.1
  have a43 := hit 43 1025 (by decide) (by decide +kernel) (by decide +kernel)
  have k43 := keep 43 (by decide) (by decide) a43.2 a43.1
  have a68 := hit 68 486700733408577462869 (by decide) (by decide +kernel) (by decide +kernel)
  have k68 := keep 68 (by decide) (by decide) a68.2 a68.1
  have a76 := hit 76 2097153 (by decide) (by decide +kernel) (by decide +kernel)
  have k76 := keep 76 (by decide) (by decide) a76.2 a76.1
  have e : aligned D 17 = aligned D 43 := by
    have a : aligned 6 17 = aligned 6 43 := by
      funext i
      exact (show ∀ i, aligned 6 17 i = aligned 6 43 i from by
        unfold aligned;rw [← Panels.seed];decide +kernel) i
    funext i
    exact congrFun a ⟨i.val,by omega⟩
  have g : aligned D 68 = aligned D 76 := by
    have a : ∀ i, aligned 6 68 i = aligned 6 76 i := by
      unfold aligned;rw [← Panels.seed];decide +kernel
    funext i
    exact a ⟨i.val,by omega⟩
  have b : aligned D 21 = fun i => !aligned D 7 i := by
    have a : ∀ i, aligned 6 21 i = !aligned 6 7 i := by
      unfold aligned;rw [← Panels.seed];decide +kernel
    funext i
    exact a ⟨i.val,by omega⟩
  have f := Full.dualAtOpen hd ok (by omega) (Nat.le_refl _) a7.2 a7.1
  have u : L 17 = L 7 := p 7 2 (by decide) (by decide)
  have v : L 68 = L 43 := p 43 5 (by decide) (by decide)
  have w : L 76 = L 21 := p 21 11 (by decide) (by decide)
  rw [k17,k7,e] at u
  rw [k68,k43,g] at v
  rw [k76,k21,b,f] at w
  exact (by decide : ∀ b : Bool, b ≠ !b) _ (u.symm.trans (v.symm.trans w))

private def key (r : Fin 8 → Bool) : Nat :=
  (List.finRange 8).foldl (fun n i => 2*n+(orient r i).toNat) 0

private def choice (r : Fin 8 → Bool) : Bool :=
  r 0 ^^ [107,105,84,106,85,37,83,42,75,82].contains (key r)

private def label (t : Nat) := decide (t%5=0 ∨ t%5=4)

/-- At depth seven only the reading at 36 among the white dates has to
be replaced for this observer. Four ticks of lookback already determine it. -/
public theorem fitsSeven : ∃ F L, Valid 7 F L ∧
    (∀ t, 7 ≤ t → t ≤ 76 → cell t 0 = false → t ≠ 36 → L t = F (aligned 7 t)) ∧
    (∀ t, L t = decide (t%5 = 0 ∨ t%5 = 4)) ∧ Determined 4 cell 36 ∧
    F (aligned 7 36) ≠ L 36 := by
  have dual : SelfDual (D:=7) choice := by
    intro r
    have e := (orient_eq r (fun i => !r i)).mpr (Or.inr rfl)
    unfold choice key
    rw [←e]
    exact (by decide : ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b)) _ _
  have skip : Determined 4 cell 36 := by
    apply (EastSearch.flag_iff_determined orbit_cell 4 36).mp
    rw [← Panels.seed]
    simp only [EastSearch.flag,EastSearch.possible,Nat.any_eq_finRange_any]
    decide +kernel
  have keep (t : Nat) (a : 7 ≤ t) (b : t ≤ 76) (w : cell t 0 = false) (h : t ≠ 36) :
      label t = choice (aligned 7 t) := by
    have eq : ∀ i : Fin 77, 7 ≤ i.val → cell i.val 0 = false → i.val ≠ 36 →
        label i.val = choice (aligned 7 i.val) := by
      unfold aligned
      rw [← Panels.seed]
      decide +kernel
    exact eq ⟨t,by omega⟩ a w h
  refine ⟨choice,label,⟨fullOfDual (by decide) dual,?_,?_⟩,keep,fun _ => rfl,skip,?_⟩
  · intro v a b w free
    apply keep v a b w
    rintro rfl
    exact free (skip.mono (by decide) (Nat.le_refl _))
  · intro t _ _
    simp [label]
  · unfold aligned
    rw [← Panels.seed]
    decide +kernel

private def other (r : Fin 8 → Bool) : Bool :=
  r 0 ^^ [107,105,84,106,85,37,83,42,82].contains (key r)


/-- At depth seven only the reading at 25 among the white dates has to
be replaced for this observer. Four ticks of lookback already determine it. -/
public theorem fitsOther : ∃ F L, Valid 7 F L ∧
    (∀ t, 7 ≤ t → t ≤ 76 → cell t 0 = false → t ≠ 25 → L t = F (aligned 7 t)) ∧
    (∀ t, L t = decide (t%5 = 0 ∨ t%5 = 4)) ∧ Determined 4 cell 25 ∧
    F (aligned 7 25) ≠ L 25 := by
  have dual : SelfDual (D:=7) other := by
    intro r
    have e := (orient_eq r (fun i => !r i)).mpr (Or.inr rfl)
    unfold other key
    rw [←e]
    exact (by decide : ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b)) _ _
  have skip : Determined 4 cell 25 := by
    apply (EastSearch.flag_iff_determined orbit_cell 4 25).mp
    rw [← Panels.seed]
    simp only [EastSearch.flag,EastSearch.possible,Nat.any_eq_finRange_any]
    decide +kernel
  have keep (t : Nat) (a : 7 ≤ t) (b : t ≤ 76) (w : cell t 0 = false) (h : t ≠ 25) :
      label t = other (aligned 7 t) := by
    have eq : ∀ i : Fin 77, 7 ≤ i.val → cell i.val 0 = false → i.val ≠ 25 →
        label i.val = other (aligned 7 i.val) := by
      unfold aligned
      rw [← Panels.seed]
      decide +kernel
    exact eq ⟨t,by omega⟩ a w h
  refine ⟨other,label,⟨fullOfDual (by decide) dual,?_,?_⟩,keep,fun _ => rfl,skip,?_⟩
  · intro v a b w free
    apply keep v a b w
    rintro rfl
    exact free (skip.mono (by decide) (Nat.le_refl _))
  · intro t _ _
    simp [label]
  · unfold aligned
    rw [← Panels.seed]
    decide +kernel


/-- One marked date in each list must disagree, even if settled dates can be replaced.
All dates in the first list are ambiguous through three ticks of lookback. -/
public theorem twoClashes {F L} (ok : Valid 7 F L) :
    (∃ t ∈ [10,25,36,31,43,68], cell t 0 = false ∧ ¬Determined 3 cell t ∧
      L t ≠ F (aligned 7 t)) ∧
    (∃ t ∈ [59,14,40,25,36,61], cell t 0 = false ∧ L t ≠ F (aligned 7 t)) := by
  have clock := ok.2.2
  have p (s k : Nat) (lo : 7 ≤ s) (hi : s+5*k ≤ 76) : L (s+5*k)=L s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at hi ⊢
      rw [clock _ (by omega) hi, ih (by omega)]
  have w (t : Nat) (h : t ∈ [10,25,36,31,43,68,59,14,40,61]) : cell t 0 = false := by
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [← Panels.seed] <;> decide +kernel
  have equal : aligned 7 25 = aligned 7 36 := by
    funext i
    have a : ∀ j, aligned 7 25 j = aligned 7 36 j := by
      unfold aligned;rw [← Panels.seed];decide +kernel
    exact a i
  constructor
  · apply Classical.byContradiction
    intro no
    have keep (t : Nat) (h : t ∈ [10,25,36,31,43,68]) : L t = F (aligned 7 t) := by
      apply Classical.byContradiction
      intro ne
      refine no ⟨t,h,w t (by simp at h ⊢;omega),?_,ne⟩
      intro det
      have bad := (EastSearch.flag_iff_determined orbit_cell 3 t).mpr det
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [← Panels.seed] at bad <;>
        simp only [EastSearch.flag,EastSearch.possible,Nat.any_eq_finRange_any] at bad <;>
        revert bad <;> decide +kernel
    have openDate : ¬Determined 6 cell 68 := by
      rw [← EastSearch.flag_iff_determined orbit_cell]
      rw [← Panels.seed]
      simp only [EastSearch.flag,EastSearch.possible,Nat.any_eq_finRange_any]
      decide +kernel
    have opp : aligned 7 10 = fun j => !aligned 7 68 j := by
      have A : ∀ j, aligned 7 10 j = !aligned 7 68 j := by
        unfold aligned;rw [← Panels.seed];decide +kernel
      exact funext A
    have eq : aligned 7 31 = aligned 7 43 := by
      have A : ∀ j, aligned 7 31 j = aligned 7 43 j := by
        unfold aligned;rw [← Panels.seed];decide +kernel
      exact funext A
    have rev := Full.dualAtOpen (by decide : 1 ≤ 7) ok.1 (by decide)
      (by decide) (w 68 (by decide)) openDate
    have loop : F (aligned 7 68) = F (aligned 7 10) := by
      calc
        F (aligned 7 68) = L 68 := (keep _ (by decide)).symm
        _ = L 43 := p 43 5 (by decide) (by decide)
        _ = L 31 := by rw [keep 43 (by decide),keep 31 (by decide),eq]
        _ = L 36 := (p 31 1 (by decide) (by decide)).symm
        _ = L 25 := by rw [keep 36 (by decide),keep 25 (by decide),equal]
        _ = L 10 := p 10 3 (by decide) (by decide)
        _ = F (aligned 7 10) := keep _ (by decide)
    rw [opp,rev] at loop
    exact (by decide : ∀ b : Bool, b ≠ !b) _ loop
  · apply Classical.byContradiction
    intro no
    have keep (t : Nat) (h : t ∈ [59,14,40,25,36,61]) : L t = F (aligned 7 t) := by
      apply Classical.byContradiction
      intro ne
      refine no ⟨t,h,w t (by simp at h ⊢;omega),ne⟩
    have openDate : ¬Determined 6 cell 61 := by
      rw [← EastSearch.flag_iff_determined orbit_cell]
      rw [← Panels.seed]
      simp only [EastSearch.flag,EastSearch.possible,Nat.any_eq_finRange_any]
      decide +kernel
    have opp : aligned 7 59 = fun j => !aligned 7 61 j := by
      have A : ∀ j, aligned 7 59 j = !aligned 7 61 j := by
        unfold aligned;rw [← Panels.seed];decide +kernel
      exact funext A
    have eq : aligned 7 14 = aligned 7 40 := by
      have A : ∀ j, aligned 7 14 j = aligned 7 40 j := by
        unfold aligned;rw [← Panels.seed];decide +kernel
      exact funext A
    have rev := Full.dualAtOpen (by decide : 1 ≤ 7) ok.1 (by decide)
      (by decide) (w 61 (by decide)) openDate
    have loop : F (aligned 7 61) = F (aligned 7 59) := by
      calc
        F (aligned 7 61) = L 61 := (keep _ (by decide)).symm
        _ = L 36 := p 36 5 (by decide) (by decide)
        _ = L 25 := by rw [keep 36 (by decide),keep 25 (by decide),equal]
        _ = L 40 := (p 25 3 (by decide) (by decide)).symm
        _ = L 14 := by rw [keep 40 (by decide),keep 14 (by decide),eq]
        _ = L 59 := (p 14 9 (by decide) (by decide)).symm
        _ = F (aligned 7 59) := keep _ (by decide)
    rw [opp,rev] at loop
    exact (by decide : ∀ b : Bool, b ≠ !b) _ loop

public theorem onlyTwo {F L} (ok : Valid 7 F L) {u : Nat}
    (agrees : ∀ t, 7 ≤ t → t ≤ 76 → cell t 0 = false → t ≠ u → L t = F (aligned 7 t)) :
    u = 25 ∨ u = 36 := by
  obtain ⟨⟨x,hx,wx,_,ax⟩,y,hy,wy,ay⟩ := twoClashes ok
  simp at hx hy
  have e : x = u := Classical.byContradiction fun h =>
    ax (agrees x (by omega) (by omega) wx h)
  have g : y = u := Classical.byContradiction fun h =>
    ay (agrees y (by omega) (by omega) wy h)
  omega

private def extra (r : Fin 9 → Bool) : Bool :=
  let k := (List.finRange 9).foldl (fun n i => 2*n+(orient r i).toNat) 0
  r 0 ^^ [75,85,150,165,166,169,170,171,211,213,214].contains k

/-- The eighth western site distinguishes 25 from 36. No white omissions remain. -/
public theorem fitsEight : ∃ F L, Valid 8 F L ∧
    (∀ t, 7 ≤ t → t ≤ 76 → cell t 0 = false → L t = F (aligned 8 t)) ∧
    (∀ t, L t = decide (t%5 = 0 ∨ t%5 = 4)) := by
  have dual : SelfDual (D:=8) extra := by
    intro r
    have e := (orient_eq r (fun i => !r i)).mpr (Or.inr rfl)
    unfold extra
    rw [←e]
    exact (by decide : ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b)) _ _
  have eq : ∀ i : Fin 77, 7 ≤ i.val → cell i.val 0 = false →
      label i.val = extra (aligned 8 i.val) := by
    unfold aligned
    rw [← Panels.seed]
    decide +kernel
  have keep (t : Nat) (a : 7 ≤ t) (b : t ≤ 76) := eq ⟨t,by omega⟩ a
  refine ⟨extra,label,⟨fullOfDual (by decide) dual,fun t a b w _ => keep t a b w,?_⟩,
    keep,fun _ => rfl⟩
  intro t _ _
  simp [label]

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Six
