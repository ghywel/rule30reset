module
public import Odd

/-! Loss of a phase for every shift. Different reports can try to
return on different turns, with just their relative phases fixed. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Jump
open Rule30Last

def Returns (p r t : Nat) := ∃ k : Nat,
  E (t+r+k*p) = E t ∧ bit (t+r+k*p) = bit t

private theorem shifts {s p r t : Nat} (cl : Clock (s+1) p) (hr : 0 < r)
    (l : s ≤ t) (h : Returns p r t) : Pass (fun i => C (i+r)) t := by
  obtain ⟨k,e,b⟩ := h
  have same (u : Nat) (hu : s ≤ u) : C (u+r+k*p) = C (u+r) := by
    clear e b
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, cl _ (by omega), ih]
  have eq : dest (t+r+k*p) = dest t+r+k*p := by
    unfold dest
    rw [e]
    split <;> omega
  have lab := read (t+r+k*p)
  rw [eq,b,same t l,same (dest t) (by unfold dest; split <;> omega)] at lab
  exact lab

/-- At first entry, no positive shift of phases recovers all the reports,
even allowing a separate arbitrary later turn for each report. -/
theorem missing {s p : Nat} (hp : 0 < p) (cl : Clock (s+1) p) (miss : C (s+p) ≠ C s)
    {r : Nat} (hr : 0 < r) :
    ∃ t, s ≤ t ∧ t ≤ s+p+1 ∧ ¬ Returns p r t := by
  apply Classical.byContradiction
  intro no
  apply last hp cl miss
  refine ⟨fun i => C (i+r),?_,?_⟩
  · intro t l
    change C (t+p+r) = C (t+r)
    rw [show t+p+r=t+r+p by omega, cl _ (by omega)]
  · intro t l h
    exact shifts cl hr l (Classical.byContradiction fun m => no ⟨t,l,h,m⟩)

/-- A period from a positive start pulls back if for each possible last
tick some common phase shift permits these individual returns. -/
theorem pure {p : Nat} (hp : 0 < p)
    (recur : ∀ s, ∃ r, 0 < r ∧ ∀ t, s ≤ t → t ≤ s+p+1 → Returns p r t) :
    ∀ s, Clock s p → Clock 0 p := by
  intro s
  induction s with
  | zero => exact id
  | succ s ih =>
    intro h
    apply ih
    intro t ht
    by_cases e : s = t
    · subst t
      apply Classical.byContradiction
      intro miss
      obtain ⟨r,hr,re⟩ := recur s
      obtain ⟨u,l,v,b⟩ := missing hp h miss hr
      exact b (re u l v)
    exact h t (by omega)

end Ruliology.CellularAutomata.Rule30Jump
