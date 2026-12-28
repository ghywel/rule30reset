/-! Strikes: the clusters of black cells joined up, down, left or right in a Rule 30 history.
Every black cell has exactly one onward cell, its left neighbour or the cell below. -/

namespace Strikes

/-- A Rule 30 history on the whole line. -/
def Evol (u : Nat → Int → Bool) : Prop :=
  ∀ t x, u (t+1) x = xor (u t (x-1)) (u t x || u t (x+1))

/-- The onward cell: left if that is black, otherwise down. -/
def next (u : Nat → Int → Bool) (p : Nat × Int) : Nat × Int :=
  if u p.1 (p.2-1) then (p.1, p.2-1) else (p.1+1, p.2)

def path (u : Nat → Int → Bool) (p : Nat × Int) : Nat → Nat × Int
  | 0 => p
  | n+1 => next u (path u p n)

variable {u v : Nat → Int → Bool}

/-- Of the left neighbour and the cell below a black cell, exactly one is black. -/
theorem below_eq_not_left (h : Evol u) {t x} (b : u t x = true) : u (t+1) x = !u t (x-1) := by
  rw [h, b]; cases u t (x-1) <;> rfl

/-- A strike never stops. -/
theorem path_black (h : Evol u) {p} (b : u p.1 p.2 = true) : ∀ n, u (path u p n).1 (path u p n).2 = true
  | 0 => b
  | n+1 => by
    have ih := path_black h b n
    show u (next u _).1 (next u _).2 = true
    unfold next; split
    · assumption
    · rename_i w; show u (_+1) _ = true
      rw [below_eq_not_left h ih]; simpa using w

/-- Every join of a cluster is an onward step, so clusters are trees with one way out. -/
theorem horizontal_join {t x} (a : u t (x-1) = true) : next u (t, x) = (t, x-1) := by
  simp [next, a]

theorem vertical_join (h : Evol u) {t x} (a : u t x = true) (b : u (t+1) x = true) :
    next u (t, x) = (t+1, x) := by
  rw [below_eq_not_left h a] at b
  have : u t (x-1) = false := by simpa using b
  simp [next, this]

/-- The seal: two histories that agree on and to the left of a black cell have the same strike from
it, and agree on and to the left of that strike for ever. -/
theorem sealed (h : Evol u) (k : Evol v) {p} (b : u p.1 p.2 = true)
    (e : ∀ y, y ≤ p.2 → u p.1 y = v p.1 y) : ∀ n, path u p n = path v p n ∧
      ∀ y, y ≤ (path u p n).2 → u (path u p n).1 y = v (path u p n).1 y
  | 0 => ⟨rfl, e⟩
  | n+1 => by
    obtain ⟨i, a⟩ := sealed h k b e n
    have c := path_black h b n
    show next u (path u p n) = next v (path v p n) ∧
      ∀ y, y ≤ (next u (path u p n)).2 → u (next u (path u p n)).1 y = v (next u (path u p n)).1 y
    rw [← i]
    generalize path u p n = q at a c
    have l := a (q.2-1) (by omega)
    unfold next
    rw [← l]
    refine ⟨rfl, ?_⟩
    split
    · intro y hy; exact a y (by simp only at hy; omega)
    · intro y hy
      simp only at hy ⊢
      rw [h, k, a (y-1) (by omega), a y hy]
      by_cases z : y = q.2
      · have d := a q.2 (by omega); rw [z, ← d, c]; simp
      · rw [a (y+1) (by omega)]

/-- If every row is white far enough to the left, every strike reaches every column to its west. -/
theorem crosses (h : Evol u) {p} (b : u p.1 p.2 = true)
    (w : ∀ t, p.1 ≤ t → ∃ W : Int, ∀ y, y < W → u t y = false) (c : Int) :
    ∃ n, (path u p n).2 ≤ c := by
  -- a strike held in one column for ever would force black cells arbitrarily far west
  have leaves : ∀ q : Nat × Int, p.1 ≤ q.1 → u q.1 q.2 = true → ∃ m, (path u q m).2 = q.2 - 1 := by
    intro q hq c
    apply Classical.byContradiction; intro no
    have stay : ∀ m, path u q m = (q.1+m, q.2) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have g : u (q.1+m) (q.2-1) = false := by
          apply Classical.byContradiction; intro bad
          apply no; refine ⟨m+1, ?_⟩
          show (next u (path u q m)).2 = _
          have bad' : u (q.1+m) (q.2-1) = true := by simpa using bad
          rw [ih]; simp [next, bad']
        show next u (path u q m) = _
        rw [ih]; simp [next, g]; omega
    have col : ∀ m, u (q.1+m) q.2 = true := fun m => by
      have := path_black h c m; rwa [stay] at this
    have wh : ∀ m, u (q.1+m) (q.2-1) = false := fun m => by
      have := below_eq_not_left h (col m)
      rw [show q.1+m+1 = q.1+(m+1) by omega, col] at this
      simpa using this.symm
    have alt : ∀ j : Nat, (∀ m, u (q.1+m) (q.2-2*j) = true) ∧ ∀ m, u (q.1+m) (q.2-2*j-1) = false := by
      intro j; induction j with
      | zero => exact ⟨fun m => by simpa using col m, fun m => by simpa using wh m⟩
      | succ j ih =>
        have one : ∀ m, u (q.1+m) (q.2-2*(j+1:Nat)) = true := fun m => by
          have := h (q.1+m) (q.2-2*j-1)
          rw [show q.1+m+1 = q.1+(m+1) by omega, ih.2, ih.2, show q.2-2*j-1+1 = q.2-2*j by omega, ih.1] at this
          rw [show q.2-2*((j+1:Nat):Int) = q.2-2*j-1-1 by omega]
          simpa using this.symm
        refine ⟨one, fun m => ?_⟩
        have := below_eq_not_left h (one m)
        rw [show q.1+m+1 = q.1+(m+1) by omega, one] at this
        simpa using this.symm
    obtain ⟨K, hK⟩ := w q.1 hq
    have := (alt (q.2-K+1).toNat).1 0
    rw [Nat.add_zero, hK _ (by omega)] at this
    contradiction
  have later : ∀ n, p.1 ≤ (path u p n).1 := by
    intro n; induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => show _ ≤ (next u _).1; unfold next; split <;> simp only <;> omega
  have add : ∀ n m, path u (path u p n) m = path u p (n+m) := by
    intro n m; induction m with
    | zero => rfl
    | succ m ih => show next u _ = next u (path u p (n+m)); rw [ih]
  have go : ∀ k : Nat, ∃ n, (path u p n).2 = p.2 - k := by
    intro k; induction k with
    | zero => exact ⟨0, by simp [path]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := leaves _ (later n) (path_black h b n)
      exact ⟨n+m, by rw [← add, hm, hn]; omega⟩
  obtain ⟨n, hn⟩ := go (p.2-c).toNat
  exact ⟨n, by omega⟩

#print axioms path_black
#print axioms vertical_join
#print axioms sealed
#print axioms crosses
end Strikes
