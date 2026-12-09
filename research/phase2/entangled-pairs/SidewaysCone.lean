import Init

/-! A westward reconstruction cone in coordinates based on two supplied
columns. Column 1 is the nearer supplied column. Column 0 is immediately
east of it, so distance d west of the nearer column is column d+1. -/
namespace SidewaysCone

abbrev Trace := Nat → Bool

def column (near far : Trace) : Nat → Nat → Bool
  | 0, t => far t
  | 1, t => near t
  | d+2, t => xor (column near far (d+1) (t+1))
                   (column near far (d+1) t || column near far d t)

/-- At distance d there are at most d+1 near samples and d far samples.
The final age used at the near boundary is t+d. -/
theorem cone {a b c e : Trace} : ∀ (d t : Nat),
    (∀ i, t ≤ i → i ≤ t+d → a i = c i) →
    (∀ i, t ≤ i → i < t+d → b i = e i) →
    column a b (d+1) t = column c e (d+1) t
  | 0, t, near, _ => near t (by omega) (by omega)
  | 1, t, near, far => by
    simp only [column, near (t+1) (by omega) (by omega),
      near t (by omega) (by omega), far t (by omega) (by omega)]
  | d+2, t, near, far => by
    simp only [column]
    have delayed := cone (d+1) (t+1)
      (fun i lo hi => near i (by omega) (by omega))
      (fun i lo hi => far i (by omega) (by omega))
    have same := cone (d+1) t
      (fun i lo hi => near i (by omega) (by omega))
      (fun i lo hi => far i (by omega) (by omega))
    have east := cone d t
      (fun i lo hi => near i (by omega) (by omega))
      (fun i lo hi => far i (by omega) (by omega))
    change xor (column a b (d+2) (t+1))
        (column a b (d+2) t || column a b (d+1) t) =
      xor (column c e (d+2) (t+1)) (column c e (d+2) t || column c e (d+1) t)
    rw [delayed,same,east]

/-- Holding the older samples in the cone fixed, the last near input bit
unconditionally flips the requested cell. -/
theorem last_near_bit {a b c e : Trace} : ∀ (d t : Nat),
    (∀ i, t ≤ i → i < t+d → a i = c i) →
    (∀ i, t ≤ i → i < t+d → b i = e i) →
    c (t+d) = !(a (t+d)) →
    column c e (d+1) t = !(column a b (d+1) t)
  | 0, t, _, _, flip => by simpa [column] using flip
  | d+1, t, near, far, flip => by
    have delayed := last_near_bit d (t+1)
      (fun i lo hi => near i (by omega) (by omega))
      (fun i lo hi => far i (by omega) (by omega))
      (by simpa only [show t+1+d=t+(d+1) by omega] using flip)
    have same := cone d t
      (fun i lo hi => near i (by omega) (by omega))
      (fun i lo hi => far i (by omega) (by omega))
    have east : column a b d t = column c e d t := by
      cases d with
      | zero => exact far t (by omega) (by omega)
      | succ j =>
        exact cone j t (fun i lo hi => near i (by omega) (by omega))
          (fun i lo hi => far i (by omega) (by omega))
    simp only [column]
    rw [delayed,←same,←east]
    cases column a b (d+1) (t+1) <;>
      cases (column a b (d+1) t || column a b d t) <;> rfl

/-- The same error is invisible outside the backwards temporal interval. -/
theorem single_outside {a b c : Trace} {u d t : Nat}
    (outside : t+d < u ∨ u < t) (elsewhere : ∀ i, i ≠ u → c i = a i) :
    column c b (d+1) t = column a b (d+1) t :=
  cone d t (fun i lo hi => elsewhere i (by rcases outside with h | h <;> omega))
    (fun _ _ _ => rfl)

/-- One damaged near sample has a guaranteed leading edge travelling one
age earlier for every column moved west. -/
theorem single_front {a b c : Trace} {u d : Nat} (fit : d ≤ u)
    (elsewhere : ∀ i, i ≠ u → c i = a i) (flip : c u = !(a u)) :
    column c b (d+1) (u-d) = !(column a b (d+1) (u-d)) := by
  exact last_near_bit d (u-d)
    (fun i lo hi => (elsewhere i (by omega)).symm) (fun _ _ _ => rfl)
    (by simpa only [Nat.sub_add_cancel fit] using flip)

end SidewaysCone
