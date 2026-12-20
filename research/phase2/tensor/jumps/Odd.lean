module
public import Jump

/-! With an odd lag one fewer report per window suffices. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Jump
open Rule30Last

def Short (s p : Nat) := ∃ a : Nat → Bool, (∀ t, s ≤ t → a (t+p) = a t) ∧
  ∀ t, s ≤ t → t ≤ s+p → Pass a t

theorem ends {s p : Nat} (f : Short s p) (miss : C (s+p) ≠ C s) :
    E (s+p-1) = true ∧ E (s+p) = true := by
  obtain ⟨a,h,ok⟩ := f
  have ne : err a s ≠ err a (s+p) := by
    unfold err
    rw [h _ (by omega)]
    exact fun w => miss (Bool.xor_left_inj.mp w.symm)
  obtain ⟨t,l,r,d⟩ := across (by omega) ne
  exact ⟨(stretch d (fun i u v => ok i (by omega) (by omega)) (by omega : t ≤ s+p-1)).1,
    (stretch d (fun i u v => ok i (by omega) v) (by omega : t ≤ s+p)).1⟩

private theorem toggle {f : Nat → Bool} {s m : Nat}
    (dif : ∀ j, j < m → f (s+j) ≠ f (s+j+1)) :
    f (s+m) = (f s ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => dif j (by omega))
    have ne := dif n (by omega)
    rw [← Nat.add_assoc]
    rw [prev] at ne
    by_cases k : n%2=1
    · have k' : (n+1)%2 ≠ 1 := by omega
      simp [k,k'] at ne ⊢
      revert ne
      cases f s <;> cases f (s+n+1) <;> decide
    · have k' : (n+1)%2=1 := by omega
      simp [k,k'] at ne ⊢
      revert ne
      cases f s <;> cases f (s+n+1) <;> decide

/-- For a short window to hide a lag failure followed by two agreements
requires even lag, and an eastern run of at least p black ticks. -/
theorem exception {s p : Nat} (f : Short s p) (miss : C (s+p) ≠ C s)
    (one : C (s+1+p) = C (s+1)) (two' : C (s+2+p) = C (s+2)) :
    p%2 = 0 ∧ ∀ t, s < t → t ≤ s+p → E t = true := by
  obtain ⟨a,h,ok⟩ := f
  have eq1 : err a (s+1+p) = err a (s+1) := by
    unfold err
    rw [one,h _ (by omega)]
  have eq2 : err a (s+2+p) = err a (s+2) := by
    unfold err
    rw [two',h _ (by omega)]
  have branch : err a (s+1) ≠ err a (s+2) := by
    intro e
    have link : err a s = err a (s+p) := by
      rw [(transfer a s).mp (ok _ (by omega) (by omega)),
        (transfer a (s+p)).mp (ok _ (by omega) (by omega))]
      unfold dest
      rw [show s+p+2=s+2+p by omega,show s+p+1=s+1+p by omega]
      split <;> split <;> simp only [eq1,eq2,e]
    unfold err at link
    rw [h s (by omega)] at link
    exact miss (Bool.xor_left_inj.mp link.symm)
  have force (t) (l : s < t) (r : t ≤ s+p) :=
    stretch branch (fun i u v => ok i (by omega) (by omega)) (show s+1 ≤ t from l)
  refine ⟨?_,fun t l r => (force t l r).1⟩
  have alt := toggle (s := s+1) (m := p) (f := err a)
    (fun j hj => (force _ (by omega) (by omega)).2)
  rw [eq1] at alt
  by_cases e : p%2=1
  · exfalso
    rw [e] at alt
    revert alt
    cases err a (s+1) <;> decide
  omega

theorem odd_iff (s p : Nat) (odd : p%2=1) :
    (∀ t, s ≤ t → Short t p) ↔ Clock s p := by
  constructor
  · intro good
    have loss (t) (ht : s ≤ t) (miss : C (t+p) ≠ C t) : C (t+p)=false := by
      have b := (ends (good t ht) miss).2
      apply fall b
      by_cases v : C (t+1+p) = C (t+1)
      · by_cases w : C (t+2+p) = C (t+2)
        · have := (exception (good t ht) miss v w).1
          omega
        rw [show t+p+1=t+2+p-1 by omega]
        exact (ends (good (t+2) (by omega)) w).1
      rw [show t+p+1=t+1+p by omega]
      exact (ends (good (t+1) (by omega)) v).2
    obtain ⟨k,le,cl⟩ := settle loss
    induction le with
    | refl => exact cl
    | @step j hj ih =>
      apply ih
      intro t ht
      by_cases e : t = j
      · subst t
        apply Classical.byContradiction
        intro ne
        have := (exception (good j hj) ne (cl _ (by omega)) (cl _ (by omega))).1
        omega
      exact cl _ (by omega)
  · intro h t ht
    exact ⟨C,fun i hi => h i (by omega),fun i _ _ => read i⟩

end Ruliology.CellularAutomata.Rule30Jump
