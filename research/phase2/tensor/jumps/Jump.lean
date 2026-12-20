module
public import Disappear
public import EntryStreams

/-!
# One row, two jump lengths

Read only sites -2, -1 and +1. An edge reports the parity of its endpoint
colours. A trial can use either orientation of the two colours. Different
windows may use unrelated periodic trials.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Jump
open Rule30Jen Rule30Last Rule30Disappear

def dest (t : Nat) := if E t then t+2 else t+1
def bit (t : Nat) := if E t then cell t (-2) ^^ (!W t) else W t
def Pass (a : Nat → Bool) (t : Nat) := (a t ^^ a (dest t)) = bit t
def err (a : Nat → Bool) (t : Nat) := C t ^^ a t

/-- A proposed p-clock need fit only these p+2 reports, with no centre inputs. -/
def Fits (s p : Nat) := ∃ a : Nat → Bool, (∀ t, s ≤ t → a (t+p) = a t) ∧
  ∀ t, s ≤ t → t ≤ s+p+1 → Pass a t

theorem read (t : Nat) : (C t ^^ C (dest t)) = bit t := by
  have h : (if E t then cell t (-2) ^^ C (t+2) else W t) = (C t ^^ C (t+1)) :=
    Rule30EntryStreams.selected (cell t)
  have u : C (t+1) = rule (W t) (C t) (E t) := rfl
  unfold dest bit
  cases e : E t
  · rw [e] at h
    exact h.symm
  · rw [e] at h u
    simp only [ite_true] at h ⊢
    rw [u] at h
    revert h
    cases cell t (-2) <;> cases C t <;> cases W t <;> cases C (t+2) <;> decide

theorem transfer (a : Nat → Bool) (t : Nat) :
    Pass a t ↔ err a t = err a (dest t) := by
  unfold Pass err
  rw [← read]
  cases a t <;> cases a (dest t) <;> cases C t <;> cases C (dest t) <;> decide

/-- Once two consecutive errors differ, every further passing report
is a jump of two and the errors alternate. -/
theorem split {a : Nat → Bool} {s : Nat} (start : err a s ≠ err a (s+1))
    (pass : Pass a s) : E s = true ∧ err a (s+1) ≠ err a (s+2) := by
  have h := (transfer a s).mp pass
  unfold dest at h
  cases e : E s
  · rw [e] at h
    exact False.elim (start h)
  · rw [e] at h
    exact ⟨rfl, fun eq => start (h.trans eq.symm)⟩

theorem stretch {a : Nat → Bool} {s n : Nat} (start : err a s ≠ err a (s+1))
    (pass : ∀ t, s ≤ t → t ≤ n → Pass a t) (le : s ≤ n) :
    E n = true ∧ err a n ≠ err a (n+1) := by
  induction le with
  | refl => exact ⟨(split start (pass s (by omega) (by omega))).1,start⟩
  | @step n hn ih =>
    have u := (split (ih (fun t l r => pass t l (by omega))).2 (pass n hn (by omega))).2
    exact ⟨(split u (pass (n+1) (Nat.le.step hn) (Nat.le_refl _))).1,u⟩

/-- Exactly two possible passing tails, even for trials with black triples. -/
theorem two {a : Nat → Bool} {s : Nat} :
    (∀ t, s ≤ t → Pass a t) ↔ ∀ t, s ≤ t → err a t = err a s := by
  constructor
  · intro h t ht
    induction ht with
    | refl => rfl
    | @step t ht ih =>
      apply Eq.trans _ ih
      apply Eq.symm
      apply Classical.byContradiction
      intro ne
      exact Rule30Prize.no_column_eventually_constant 1
        ⟨t,true,fun n hn => (stretch ne (fun i l _ => h i (Nat.le_trans ht l)) hn).1⟩
  · intro h t ht
    apply (transfer a t).mpr
    rw [h t ht, h (dest t) (by unfold dest; split <;> omega)]

theorem pinned {a : Nat → Bool} {s u : Nat} (pass : ∀ t, s ≤ t → Pass a t)
    (le : s ≤ u) (pin : a u = C u) : ∀ t, s ≤ t → a t = C t := by
  intro t ht
  have h := ((two.mp pass) t ht).trans ((two.mp pass) u le).symm
  unfold err at h
  rw [pin] at h
  revert h
  cases C t <;> cases a t <;> cases C u <;> decide

theorem fall {t : Nat} (e : E t = true) (f : E (t+1) = true) : C t = false := by
  have h : E (t+1) = rule (C t) (E t) (cell t 2) := rfl
  rw [f,e] at h
  revert h
  cases C t <;> cases cell t 2 <;> decide

theorem across {a : Nat → Bool} {i j : Nat} (le : i ≤ j)
    (ne : err a i ≠ err a j) : ∃ t, i ≤ t ∧ t < j ∧ err a t ≠ err a (t+1) := by
  induction le with
  | refl => exact False.elim (ne rfl)
  | @step j hj ih =>
    by_cases e : err a j = err a (j+1)
    · obtain ⟨t,l,r,d⟩ := ih (fun w => ne (w.trans e))
      exact ⟨t,l,by omega,d⟩
    · exact ⟨j,hj,by omega,e⟩

/-- A white-to-black change at lag p is itself a local obstruction. -/
theorem onlyLoss {s p : Nat} (fits : Fits s p) (miss : C (s+p) ≠ C s) :
    C (s+p) = false := by
  obtain ⟨a,clock,pass⟩ := fits
  have ne : err a s ≠ err a (s+p) := by
    unfold err
    rw [clock _ (by omega)]
    exact fun h => miss (Bool.xor_left_inj.mp h.symm)
  obtain ⟨t,l,r,d⟩ := across (by omega) ne
  exact fall (stretch d (fun i u v => pass i (by omega) (by omega)) (by omega : t ≤ s+p)).1
    (stretch d (fun i u v => pass i (by omega) v) (by omega : t ≤ s+p+1)).1

/-- A last wrong tick has a finite refutation without a prescribed trial. -/
theorem last {s p : Nat} (hp : 0 < p) (cl : Clock (s+1) p)
    (bad : C (s+p) ≠ C s) : ¬ Fits s p := by
  rintro ⟨a,clock,pass⟩
  have same (i) (hi : s+1 ≤ i) : err a (i+p) = err a i := by
    unfold err
    rw [cl _ hi, clock _ (by omega)]
  have branch : err a (s+1) ≠ err a (s+2) := by
    intro e
    have start := (transfer a s).mp (pass s (by omega) (by omega))
    have stop := (transfer a (s+p)).mp (pass (s+p) (by omega) (by omega))
    have link : err a s = err a (s+p) := by
      rw [start,stop]
      unfold dest
      rw [show s+p+2=s+2+p by omega,show s+p+1=s+1+p by omega]
      split <;> split <;> rw [same _ (by omega)] <;> first | exact e | exact e.symm | rfl
    unfold err at link
    rw [clock s (by omega)] at link
    exact bad (Bool.xor_left_inj.mp link.symm)
  have east (i) (lo : s+1 ≤ i) (hi : i ≤ s+p+1) : E i = true :=
    (stretch branch (fun j l r => pass j (by omega) (by omega)) lo).1
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨s+1,false,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ s+p
    · exact fall (east n hn (by omega)) (east (n+1) (by omega) (by omega))
    change C n = false
    rw [show n = n-p+p by omega, cl _ (by omega)]
    exact ih (n-p) (by omega) (by omega)

private theorem countShift (s : Nat) : ∀ p : Nat,
    ones C (s+1) p + (if C s then 1 else 0) =
    ones C s p + (if C (s+p) then 1 else 0)
  | 0 => by simp [ones]
  | p+1 => by
    have h := countShift s p
    simp only [ones]
    rw [show s+1+p=s+(p+1) by omega]
    generalize ones C (s+1) p = x at h ⊢
    generalize ones C s p = y at h ⊢
    generalize (if C s then 1 else 0) = a at h ⊢
    generalize (if C (s+p) then 1 else 0) = b at h ⊢
    omega

private theorem cost {s p : Nat} (f : C (s+p) ≠ C s → C (s+p) = false) :
    ones C (s+1) p ≤ ones C s p ∧
      (C (s+p) ≠ C s → ones C (s+1) p < ones C s p) := by
  have h := countShift s p
  by_cases e : C (s+p) = C s
  · rw [e] at h
    exact ⟨by omega,fun bad => False.elim (bad e)⟩
  have z := f e
  have one : C s = true := by
    rw [z] at e
    cases u : C s <;> simp [u] at e ⊢
  rw [z,one] at h
  simp at h
  exact ⟨by omega,fun _ => by omega⟩

theorem settle {s p : Nat} (good : ∀ t, s ≤ t → C (t+p) ≠ C t → C (t+p) = false) :
    ∃ k, s ≤ k ∧ Clock k p := by
  suffices ∀ n t, s ≤ t → ones C t p = n → ∃ k, s ≤ k ∧ Clock k p from
    this _ s (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht h
    by_cases later : ∃ j, t ≤ j ∧ C (j+p) ≠ C j
    · obtain ⟨j,hj,ne⟩ := later
      have mono : ∀ u, t ≤ u → ones C u p ≤ n := by
        intro u hu
        induction hu with
        | refl => exact Nat.le_of_eq h
        | @step v hv prev => exact Nat.le_trans (cost (good v (Nat.le_trans ht hv))).1 prev
      have lt := (cost (good j (by omega))).2 ne
      exact ih _ (Nat.lt_of_lt_of_le lt (mono j hj)) (j+1) (by omega) rfl
    · exact ⟨t,ht,fun i hi => Classical.byContradiction fun ne => later ⟨i,hi,ne⟩⟩

/-- Local-to-global. The trial and its orientation may be chosen afresh on
every window. Even so, success everywhere certifies the exact onset bound. -/
theorem local_iff (s p : Nat) (hp : 0 < p) :
    (∀ t, s ≤ t → Fits t p) ↔ Clock s p := by
  constructor
  · intro good
    obtain ⟨k,le,cl⟩ := settle (p := p) (s := s) (fun t ht => onlyLoss (good t ht))
    induction le with
    | refl => exact cl
    | @step j hj ih =>
      apply ih
      intro t ht
      by_cases h : t = j
      · subst t
        exact Classical.byContradiction fun ne => last hp cl ne (good j hj)
      exact cl _ (by omega)
  · intro h t ht
    exact ⟨C,fun i hi => h i (by omega),fun i _ _ => read i⟩

theorem criterion : Rule30Prize.Problem1 ↔
    ∀ p, 0 < p → ∀ s, ∃ t ≥ s, ¬ Fits t p := by
  constructor
  · intro h p hp s
    apply Classical.byContradiction
    intro no
    exact h ⟨s,p,hp,(local_iff s p hp).mp
      (fun t ht => Classical.byContradiction fun b => no ⟨t,ht,b⟩)⟩
  · rintro h ⟨s,p,hp,c⟩
    obtain ⟨t,ht,b⟩ := h p hp s
    exact b ((local_iff s p hp).mpr c t ht)

end Ruliology.CellularAutomata.Rule30Jump
