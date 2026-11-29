module

public import PhysicalParity
public import PhysicalCertificateHoleData
import all Ruliology.CellularAutomata.Rule30Certificates.FallParityData

/-! A single site with unrestricted falls separates two normalized flank
calendars. A physical tail cannot contain any certified local obstruction. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities
open Rule30FallResidues Rule30StripCertificates

abbrev BothFalls (i : Int) := Cofinal i (0 : Fin 2) ∧ Cofinal i (1 : Fin 2)

/-- Labels 0 and 1 prescribe the absolute time parity. Label 2 is free. -/
def Tail (i : Int) (l : List Nat) : Prop :=
  ∃ T, ∀ j, j<l.length → ∀ t, T≤t → Fall (i+j) t →
    l.getD j 0 = 2 ∨ l.getD j 0 = t%2

private theorem spin_get (p : Fin 2) {l : List Nat} {j : Nat} (hj : j<l.length) :
    (spinWord p l).getD j 0 = if l.getD j 0 = 2 then 2 else (l.getD j 0+p.val)%2 := by
  simp [spinWord,spinNat,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]

theorem append_tail {i : Int} {l r : List Nat} (hl : Tail i l)
    (hr : Tail (i+l.length) r) : Tail i (l++r) := by
  obtain ⟨A,ha⟩ := hl
  obtain ⟨B,hb⟩ := hr
  refine ⟨A+B, fun j hj t ht hit => ?_⟩
  by_cases h : j<l.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left h] using ha j h t (by omega) hit
  · have hlr := List.length_append (as:=l) (bs:=r)
    have e : i+l.length+((j-l.length : Nat) : Int)=i+j := by omega
    have part := hb (j-l.length) (by omega) t (by omega) (e ▸ hit)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : l.length≤j)] using part

theorem tail_part {l w : List Nat} {k : Nat} {i : Int} (h : Tail i l)
    (bound : k+w.length≤l.length) (same : ∀ j, j<w.length → l.getD (k+j) 0=w.getD j 0) :
    Tail (i+k) w := by
  obtain ⟨T,ht⟩ := h
  refine ⟨T,fun j hj t late hit => ?_⟩
  rw [←same _ hj]
  apply ht _ (by omega) _ late
  simpa [Int.add_assoc] using hit

theorem avoid_cover (w : List Nat) (hw : w∈coverWords) (p : Fin 2) (i : Int) :
    ¬ Tail i (spinWord p w) := by
  rintro ⟨T,ht⟩
  let s := 2*T+p.val
  have phase (j : Nat) (hj : j<w.length) (t : Nat) (hit : Fall (i+j) (s+t)) :
      w.getD j 0 = 2 ∨ w.getD j 0 % 2 = t%2 := by
    have a := ht j (by simpa [spinWord,spinNat] using hj) (s+t) (by dsimp [s]; omega) hit
    rw [spin_get p hj] at a
    by_cases f : w.getD j 0=2
    · exact Or.inl f
    · simp only [ite_eq_right f] at a
      right
      dsimp [s] at a
      omega
  have labels : ∀ u ∈ coverWords, ∀ j : Fin u.length, u.getD j.val 0 ≤ 2 := by decide +kernel
  have actual (j : Nat) (hj : j<w.length) (t : Nat) (hit : Fall (i+j) (s+t)) :
      w.getD j 0 = 2 ∨ w.getD j 0 = t%2 := by
    have bound : w.getD j 0 ≤ 2 := labels _ hw ⟨j,hj⟩
    rcases phase j hj t hit with h | h <;> omega
  simp only [coverWords, List.mem_cons] at hw
  rcases hw with rfl | rfl | hole
  · apply no_calendar16 (s:=s) i 0
    apply run_of_physical_falls
    intro j hj t hit
    obtain hh | hh := actual j hj t hit
    · have bits : ∀ j : Fin 16, (calendar16 0).getD j.val 0 < 2 := by decide +kernel
      exact False.elim ((Nat.ne_of_lt (bits ⟨j,hj⟩)) hh)
    · exact hh.symm
  · apply no_calendar16 (s:=s) i 1
    apply run_of_physical_falls
    intro j hj t hit
    obtain hh | hh := actual j hj t hit
    · have bits : ∀ j : Fin 16, (calendar16 1).getD j.val 0 < 2 := by decide +kernel
      exact False.elim ((Nat.ne_of_lt (bits ⟨j,hj⟩)) hh)
    · exact hh.symm
  · apply no_physical_pair w.length s i
    apply all_holeWords w hole _ (fun _ => rowW_lt _ _ _)
    intro t
    refine ⟨physical_successor _ _ _ _,(fits_iff _ _ _).mpr ?_⟩
    intro j on off
    by_cases hj : j<w.length
    · rw [rowW_bit _ _ _ _ hj] at on off
      rw [wordMask_bit, decide_eq_true_eq]
      exact ⟨hj,(actual j hj t ⟨on,by simpa [Nat.add_assoc] using off⟩).symm⟩
    · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w.length (s+t) i)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length≤j)))
      simp [z] at on

private theorem flank_classifies (w : Nat) (lo : 16≤w) (hi : w≤22) : ClassifiesAny w 2 (flankMenu w) := by
  have widths : w=16 ∨ w=17 ∨ w=18 ∨ w=19 ∨ w=20 ∨ w=21 ∨ w=22 := by omega
  rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact cls16 | exact cls17 | exact cls18 | exact cls19 | exact cls20 | exact cls21 | exact cls22

theorem tail_of_classifies {w : Nat} {menu : List (List Nat)} (pos : 0<w)
    (classes : ClassifiesAny w 2 menu) (i : Int)
    (none : ∀ j : Fin w, ¬ BothFalls (i+j.val)) :
    ∃ l ∈ menu, ∃ p : Fin 2, l.length=w ∧ Tail i (spinWord p l) := by
  obtain ⟨s,a,valid,zero,run⟩ := physical_calendar pos i none
  rcases classes a valid zero with good | listed
  · exact (no_physical_pair _ _ _ (good _ run)).elim
  let p : Fin 2 := ⟨s%2,by omega⟩
  refine ⟨_,listed,p,by simp [labelsOf],s,?_⟩
  intro j hj t ht hf
  have hjw : j<w := by simpa [spinWord,spinNat,labelsOf] using hj
  have e := (fits_iff _ _ _).mp (run.edge (t-s)).2 j
  have h := hf.1
  have h' := hf.2
  simp only [rowW_bit _ _ _ _ hjw,show s+(t-s)=t by omega,show s+(t-s+1)=t+1 by omega] at e
  have ph := e h h'
  rw [permit_bit,decide_eq_true_eq] at ph
  have aj := ph.2
  have small := valid j hjw
  right
  rw [spin_get p (by simpa [labelsOf]),labelsOf_getD hjw]
  change (if a j=2 then 2 else (a j+s%2)%2)=t%2
  simp only [ite_eq_right (by omega : a j≠2)]
  omega

theorem flank_tail {w : Nat} (lo : 16≤w) (hi : w≤22) (i : Int)
    (none : ∀ j : Fin w, ¬ BothFalls (i+j.val)) :
    ∃ l ∈ flankMenu w, ∃ p : Fin 2, l.length=w ∧ Tail i (spinWord p l) :=
  tail_of_classifies (by omega) (flank_classifies w lo hi) i none

/-- Two distinct columns with falls cofinal on both parities in every 39. -/
theorem two_sites_every_39 (i : Int) : ∃ a b : Fin 39,
    a≠b ∧ BothFalls (i+a.val) ∧ BothFalls (i+b.val) := by
  obtain ⟨j,hj⟩ := two_parities_every_23 i
  let a : Fin 39 := ⟨j.val,by have := j.isLt; omega⟩
  apply Classical.byContradiction
  intro no
  have only (k : Fin 39) (hk : k.val≠a.val) : ¬BothFalls (i+k.val) :=
    fun h => no ⟨a,k,(fun eq => hk (congrArg Fin.val eq.symm)),hj,h⟩
  have bounds : 16≤a.val ∧ a.val≤22 := by
    have upper := j.isLt
    have low : 16≤a.val := by
      obtain ⟨k,hk⟩ := two_parities_every_23 (i+16)
      apply Classical.byContradiction
      intro bad
      have lim := k.isLt
      apply only ⟨16+k.val,by omega⟩ (by dsimp; omega)
      simpa [Int.add_assoc] using hk
    exact ⟨low,by change j.val≤22; omega⟩
  let b := 38-a.val
  have eqw : a.val+1+b=39 := by dsimp [b]; omega
  obtain ⟨l,hl,p,lenL,L⟩ := flank_tail bounds.1 bounds.2 i (fun k =>
    only ⟨k.val,by have := k.isLt; omega⟩ (by have := k.isLt; dsimp; omega))
  let east := i + a.val + 1
  obtain ⟨r,hr,q,lenR,R⟩ := flank_tail (w:=b) (by omega) (by omega) east (fun k hk =>
    only ⟨a.val+1+k.val,by have := k.isLt; omega⟩ (by dsimp; omega)
      (by simpa [east,Int.add_assoc] using hk))
  have middle : Tail (i+(spinWord p l).length) [2] := by
    refine ⟨0,fun j hj _ _ _ => Or.inl ?_⟩
    have : j=0 := by simpa using hj
    simp [this]
  have whole := append_tail (append_tail L middle)
    (by simpa [spinWord,spinNat,lenL,east,Int.add_assoc] using R :
      Tail (i+((spinWord p l)++[2]).length) (spinWord q r))
  obtain ⟨word,member,k,phase,hk,matchWord⟩ := cover39 eqw bounds.2 (by omega) hl hr p q
  apply avoid_cover word member phase (i+k)
  exact tail_part whole (by simp only [List.length_append,List.length_cons,List.length_nil,spinWord,spinNat,List.length_map,lenL,lenR]; omega)
    (fun j h => matchWord j (by simpa [spinWord,spinNat] using h))

end Ruliology.CellularAutomata.Rule30FallParities
