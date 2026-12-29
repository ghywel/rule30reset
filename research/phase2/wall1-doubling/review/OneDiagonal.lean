import Wall1Doubling

/-!
# One left-moving diagonal beside an alternating centre

Rows with `Rule30ZeroBoundary.InX` are the left halves beside an alternating centre: column `1` is
black at every even tick and carries one free bit at each odd tick, and `Theta f` is the row with
free word `f`. The diagonal at distance `d` is the set of cells `(t, d + t)`. An antidiagonal is the
set of cells with `t + depth` fixed; every second one carries a free bit.

* `transversal`: choose one cell on every antidiagonal with a free bit. Each colouring of the chosen
  cells is realised by exactly one free word. `even_diagonal` is the case of a diagonal at even
  distance `2 q`: it can carry any sequence.
* `odd_cell_flip`: on an antidiagonal without a free bit, flipping the last free bit changes a cell
  exactly when the number of white cells two antidiagonals back, from the wall up to it, is odd.
  `odd_children` is the resulting count of admissible choices.
* `white_shift`: a white diagonal at distance `d` gives one at `d + 2 j`. So one certificate settles
  every smaller distance of the same parity; `golden_white_le` is an example.
* `two_black_no_run`: if the diagonals at distances `d` and `d + 2 m` are both black, the one at
  `d + 1` never reads `m` equal colours in a row.

The rows and `Theta` are the kit's, and the question about odd distances and the certificate checker
are those of `Rule30Wall1Doubling`. The flips are the kit's too, in other settings: along a column in
`Rule30PrescribedDiagonals.side_flip`, and in the first row in `Rule30FirstCheckDegree.diag`.
-/

namespace Ruliology.CellularAutomata.Rule30OneDiagonal

open Rule30ZeroBoundary
open Rule30ZeroWallDiagonals (freeWord)
open Rule30Wall1Doubling (oddGoldAllDead oddGoldAllDead_sound)

/-! ## The antidiagonals with a free bit -/

/-- The chosen cell of the antidiagonal of free bit `r`, at depth `k r + 1`. -/
def chosen (k : Nat → Nat) (f : Nat → Bool) (r : Nat) : Bool :=
  zrow (Theta f) (2 * r + 1 - k r) (k r + 1)

private theorem alt_agree {f g : Nat → Bool} {r t : Nat} (h : ∀ i, i < r → f i = g i)
    (ht : t < 2 * r + 1) : alt f t = alt g t := by
  unfold alt
  by_cases e : t % 2 = 0
  · simp [e]
  · simp [e, h (t / 2) (by omega)]

private theorem alt_odd (f : Nat → Bool) (r : Nat) : alt f (2 * r + 1) = f r := by
  rw [← Theta_col, Theta_free]

/-- If two free words agree below `r`, their chosen cells differ exactly when their bits `r` do. -/
theorem chosen_pivot {k : Nat → Nat} (hk : ∀ r, k r ≤ 2 * r + 1) {f g : Nat → Bool} {r : Nat}
    (h : ∀ i, i < r → f i = g i) :
    xor (chosen k f r) (chosen k g r) = xor (f r) (g r) := by
  have hr := hk r
  have hp := zrow_pivot (Theta f) (Theta g) (k r) (2 * r + 1 - k r) (fun i hi => by
    rw [Theta_col, Theta_col]
    exact alt_agree h (by omega))
  rw [Theta_col, Theta_col, show 2 * r + 1 - k r + k r = 2 * r + 1 by omega, alt_odd,
    alt_odd] at hp
  exact hp

/-- Successive choices of the free bits. Stage `r + 1` sets bit `r`. -/
def stage (k : Nat → Nat) (w : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | r + 1 => fun i => if i = r then xor (w r) (chosen k (stage k w r) r) else stage k w r i

private theorem stage_above (k : Nat → Nat) (w : Nat → Bool) :
    ∀ r i, r ≤ i → stage k w r i = false
  | 0, _, _ => rfl
  | r + 1, i, h => by
    have hi : i ≠ r := by omega
    simp only [stage, hi, ↓reduceIte]
    exact stage_above k w r i (by omega)

private theorem stage_ne (k : Nat → Nat) (w : Nat → Bool) {r i : Nat} (h : i ≠ r) :
    stage k w (r + 1) i = stage k w r i := by
  simp only [stage, h, ↓reduceIte]

private theorem stage_stable (k : Nat → Nat) (w : Nat → Bool) (i : Nat) :
    ∀ d, stage k w (i + 1 + d) i = stage k w (i + 1) i
  | 0 => rfl
  | d + 1 => (stage_ne k w (show i ≠ i + 1 + d by omega)).trans (stage_stable k w i d)

/-- The free word obtained in the limit. -/
def solution (k : Nat → Nat) (w : Nat → Bool) (i : Nat) : Bool := stage k w (i + 1) i

theorem chosen_solution {k : Nat → Nat} (hk : ∀ r, k r ≤ 2 * r + 1) (w : Nat → Bool) (r : Nat) :
    chosen k (solution k w) r = w r := by
  have hagree : ∀ i, i < r → solution k w i = stage k w r i := by
    intro i hi
    have h := stage_stable k w i (r - (i + 1))
    rw [show i + 1 + (r - (i + 1)) = r by omega] at h
    exact h.symm
  have hp := chosen_pivot hk hagree
  have hb : solution k w r = xor (w r) (chosen k (stage k w r) r) := by simp [solution, stage]
  rw [hb, stage_above k w r r (Nat.le_refl r)] at hp
  revert hp
  cases chosen k (solution k w) r <;> cases chosen k (stage k w r) r <;> cases w r <;> decide

/-- **Free coordinates.** Choose one cell on every antidiagonal with a free bit. Every colouring of
the chosen cells is realised beside an alternating centre, by exactly one free word. -/
theorem transversal {k : Nat → Nat} (hk : ∀ r, k r ≤ 2 * r + 1) (w : Nat → Bool) :
    ∃ f, (∀ r, chosen k f r = w r) ∧ ∀ g, (∀ r, chosen k g r = w r) → g = f := by
  refine ⟨solution k w, chosen_solution hk w, fun g hg => funext fun r => ?_⟩
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have hp := chosen_pivot hk ih
    rw [hg r, chosen_solution hk w r] at hp
    revert hp
    cases w r <;> cases g r <;> cases solution k w r <;> decide

/-- **A diagonal at even distance is unconstrained.** Beside an alternating centre the left-moving
diagonal at distance `2 q` can carry any sequence `w`, together with any first `q - 1` free bits
`p`, and these data determine the row. -/
theorem even_diagonal {q : Nat} (hq : 1 ≤ q) (p w : Nat → Bool) :
    ∃ L, InX L ∧ (∀ r, r + 1 < q → freeWord L r = p r) ∧ (∀ t, zrow L t (2 * q + t) = w t) ∧
      ∀ L', InX L' → (∀ r, r + 1 < q → freeWord L' r = p r) →
        (∀ t, zrow L' t (2 * q + t) = w t) → zrow L' 0 = zrow L 0 := by
  let k : Nat → Nat := fun r => if r + 1 < q then 0 else q + r
  let v : Nat → Bool := fun r => if r + 1 < q then p r else w (r + 1 - q)
  have hk : ∀ r, k r ≤ 2 * r + 1 := by
    intro r
    show (if r + 1 < q then 0 else q + r) ≤ _
    split <;> omega
  have low : ∀ f r, r + 1 < q → chosen k f r = f r := by
    intro f r hr
    have : k r = 0 := by simp [k, hr]
    unfold chosen
    rw [this]
    exact Theta_free f r
  have high : ∀ f t, chosen k f (q + t - 1) = zrow (Theta f) t (2 * q + t) := by
    intro f t
    have : k (q + t - 1) = 2 * q + t - 1 := by
      have h : ¬ (q + t - 1 + 1 < q) := by omega
      simp only [k, h, ↓reduceIte]
      omega
    unfold chosen
    rw [this, show 2 * (q + t - 1) + 1 - (2 * q + t - 1) = t by omega,
      show 2 * q + t - 1 + 1 = 2 * q + t by omega]
  have vlow : ∀ r, r + 1 < q → v r = p r := fun r hr => by simp [v, hr]
  have vhigh : ∀ t, v (q + t - 1) = w t := by
    intro t
    have h : ¬ (q + t - 1 + 1 < q) := by omega
    simp only [v, h, ↓reduceIte]
    rw [show q + t - 1 + 1 - q = t by omega]
  obtain ⟨f, hf, huniq⟩ := transversal hk v
  refine ⟨Theta f, Theta_inX f, fun r hr => ?_, fun t => ?_, fun L' hX hp hw => ?_⟩
  · rw [← vlow r hr, ← hf r, low f r hr]
    exact Theta_free f r
  · rw [← vhigh t, ← hf (q + t - 1), high]
  · have hT : zrow L' 0 = Theta (freeWord L') := Theta_unique hX (fun _ => rfl)
    have hrun : ∀ t d, zrow (Theta (freeWord L')) t d = zrow L' t d := by
      intro t d
      rw [← hT]
      exact zrow_zero_run L' t d
    have hg : freeWord L' = f := by
      refine huniq _ (fun r => ?_)
      by_cases hr : r + 1 < q
      · rw [low _ r hr, vlow r hr]
        exact hp r hr
      · have h := high (freeWord L') (r + 1 - q)
        rw [show q + (r + 1 - q) - 1 = r by omega] at h
        have h' := vhigh (r + 1 - q)
        rw [show q + (r + 1 - q) - 1 = r by omega] at h'
        rw [h, h', hrun]
        exact hw _
    rw [hT, hg, zrow_zero_self (Theta_wall f)]

/-! ## The antidiagonals without a free bit -/

/-- Parity of the number of white cells at depths `0, …, j - 1` on the antidiagonal `n`. -/
def whiteParity (L : Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => false
  | j + 1 => xor (whiteParity L n j) (!zrow L (n - j) j)

/-- **The flip law.** Two rows whose free words agree below `r` and differ at `r`. On the next
antidiagonal, `t + d = 2 r + 3`, the cells at depth `j + 1` differ exactly when the number of white
cells at depths `0, …, j - 1` on the antidiagonal `t + d = 2 r + 1` is odd. -/
theorem odd_cell_flip {f g : Nat → Bool} {r : Nat} (h : ∀ i, i < r → f i = g i)
    (hr : f r ≠ g r) :
    ∀ j, j ≤ 2 * r + 2 →
      xor (zrow (Theta f) (2 * r + 2 - j) (j + 1)) (zrow (Theta g) (2 * r + 2 - j) (j + 1)) =
        whiteParity (Theta f) (2 * r + 1) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have hf := Theta_inX f (r + 1)
    have hg := Theta_inX g (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 2 - 0 by omega] at hf hg
    rw [hf, hg]
    rfl
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have ef := zrow_inv (Theta f) (2 * r + 1 - j) j
    have eg := zrow_inv (Theta g) (2 * r + 1 - j) j
    rw [show 2 * r + 1 - j + 1 = 2 * r + 2 - j by omega] at ef eg
    have hmid : xor (zrow (Theta f) (2 * r + 1 - j) (j + 1))
        (zrow (Theta g) (2 * r + 1 - j) (j + 1)) = true := by
      have hp := zrow_pivot (Theta f) (Theta g) j (2 * r + 1 - j) (fun i hi => by
        rw [Theta_col, Theta_col]
        exact alt_agree h (by omega))
      rw [Theta_col, Theta_col, show 2 * r + 1 - j + j = 2 * r + 1 by omega, alt_odd,
        alt_odd] at hp
      rw [hp]
      revert hr
      cases f r <;> cases g r <;> decide
    have hold : zrow (Theta f) (2 * r + 1 - j) j = zrow (Theta g) (2 * r + 1 - j) j := by
      refine zrow_det (Theta f) (Theta g) j (2 * r + 1 - j) (fun i hi => ?_)
      rw [Theta_col, Theta_col]
      exact alt_agree h (by omega)
    rw [show 2 * r + 2 - (j + 1) = 2 * r + 1 - j by omega, show j + 1 + 1 = j + 2 by omega, ef, eg,
      ← hold]
    show _ = xor (whiteParity (Theta f) (2 * r + 1) j) (!zrow (Theta f) (2 * r + 1 - j) j)
    rw [← ih']
    revert hmid
    cases zrow (Theta f) (2 * r + 2 - j) (j + 1) <;>
      cases zrow (Theta g) (2 * r + 2 - j) (j + 1) <;>
      cases zrow (Theta f) (2 * r + 1 - j) (j + 1) <;>
      cases zrow (Theta g) (2 * r + 1 - j) (j + 1) <;>
      cases zrow (Theta f) (2 * r + 1 - j) j <;> decide

/-- **Admissible choices at odd distance.** Prescribe a colour `b` for a cell without a free bit.
If the white count is odd, exactly one value of the last free bit gives it. If the count is even,
either both values do or neither does. -/
theorem odd_children {f g : Nat → Bool} {r : Nat} (h : ∀ i, i < r → f i = g i)
    (hr : f r ≠ g r) {j : Nat} (hj : j ≤ 2 * r + 2) (b : Bool) :
    (whiteParity (Theta f) (2 * r + 1) j = true →
      (zrow (Theta f) (2 * r + 2 - j) (j + 1) = b ↔
        zrow (Theta g) (2 * r + 2 - j) (j + 1) ≠ b)) ∧
    (whiteParity (Theta f) (2 * r + 1) j = false →
      (zrow (Theta f) (2 * r + 2 - j) (j + 1) = b ↔
        zrow (Theta g) (2 * r + 2 - j) (j + 1) = b)) := by
  rw [← odd_cell_flip h hr j hj]
  cases zrow (Theta f) (2 * r + 2 - j) (j + 1) <;>
    cases zrow (Theta g) (2 * r + 2 - j) (j + 1) <;> cases b <;> decide

/-! ## Shifts, and two black diagonals -/

/-- After `2 j` ticks a permanently white diagonal at distance `d` is one at distance `d + 2 j`,
beside the same alternating centre. -/
theorem white_shift {L : Nat → Bool} {d : Nat} (j : Nat) (hX : InX L)
    (hw : ∀ t, zrow L t (d + t) = false) :
    InX (zrow L (2 * j)) ∧ (∀ t, zrow (zrow L (2 * j)) t (d + 2 * j + t) = false) ∧
      ∀ r, freeWord (zrow L (2 * j)) r = freeWord L (j + r) := by
  refine ⟨fun s => ?_, fun t => ?_, fun r => ?_⟩
  · rw [← zrow_shift, show 2 * j + 2 * s = 2 * (j + s) by omega]
    exact hX (j + s)
  · rw [← zrow_shift, show d + 2 * j + t = d + (2 * j + t) by omega]
    exact hw (2 * j + t)
  · show zrow (zrow L (2 * j)) (2 * r + 1) 1 = zrow L (2 * (j + r) + 1) 1
    rw [← zrow_shift, show 2 * j + (2 * r + 1) = 2 * (j + r) + 1 by omega]

/-- If the free word never reads `00`, no left-moving diagonal at an odd distance up to `21` is
permanently white, whatever the row holds beyond it. One certificate, at distance `21`. -/
theorem golden_white_le {d : Nat} (hd : d ≤ 21) (hodd : d % 2 = 1) :
    ¬ ∃ L : Nat → Bool, InX L ∧ (∀ t, zrow L t (d + t) = false) ∧
      ∀ r, ¬ (freeWord L r = false ∧ freeWord L (r + 1) = false) := by
  rintro ⟨L, hX, hw, hg⟩
  obtain ⟨hX', hw', hf'⟩ := white_shift ((21 - d) / 2) hX hw
  refine oddGoldAllDead_sound (k0 := 21) (fuel := 20) (by decide) (by decide) (by decide +kernel)
    ⟨_, hX', fun t => ?_, fun r => ?_⟩
  · have h := hw' t
    rwa [show d + 2 * ((21 - d) / 2) + t = 21 + t by omega] at h
  · rw [hf', hf', show (21 - d) / 2 + (r + 1) = (21 - d) / 2 + r + 1 by omega]
    exact hg _

/-- **Two black diagonals.** If the diagonals at distances `d` and `d + 2 m` are black at every
tick, the diagonal at distance `d + 1` never shows one colour `m` times in a row. -/
theorem two_black_no_run {L : Nat → Bool} {d m : Nat} (hm : 1 ≤ m)
    (h0 : ∀ t, zrow L t (d + t) = true) (h1 : ∀ t, zrow L t (d + 2 * m + t) = true)
    (t : Nat) (b : Bool) : ¬ ∀ i, i < m → zrow L (t + i) (d + 1 + (t + i)) = b := by
  intro hrun
  have step : ∀ r s, zrow L s (d + (r + 2) + s) =
      xor (zrow L (s + 1) (d + r + (s + 1))) (zrow L s (d + (r + 1) + s) || zrow L s (d + r + s)) := by
    intro r s
    have h := zrow_inv L s (d + r + s)
    rw [show d + r + s + 2 = d + (r + 2) + s by omega,
      show d + r + s + 1 = d + (r + 1) + s by omega] at h
    rw [h, show d + r + (s + 1) = d + (r + 1) + s by omega]
  have key : ∀ j, j < m →
      (∃ c, ∀ i, i + j < m → zrow L (t + i) (d + (2 * j + 1) + (t + i)) = c) ∧
        ∀ i, i + j < m → zrow L (t + i) (d + (2 * j + 2) + (t + i)) = false := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨b, fun i hi => hrun i (by omega)⟩, fun i _ => ?_⟩
      rw [show 2 * 0 + 2 = 0 + 2 by omega, step 0 (t + i)]
      have a : zrow L (t + i + 1) (d + 0 + (t + i + 1)) = true := h0 (t + i + 1)
      have c : zrow L (t + i) (d + 0 + (t + i)) = true := h0 (t + i)
      rw [a, c, Bool.or_true]
      rfl
    | succ j ih =>
      intro hj
      obtain ⟨⟨c, hc⟩, hw⟩ := ih (by omega)
      have odd : ∀ i, i + (j + 1) < m →
          zrow L (t + i) (d + (2 * (j + 1) + 1) + (t + i)) = false := by
        intro i hi
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, step (2 * j + 1) (t + i),
          show 2 * j + 1 + 1 = 2 * j + 2 by omega, hw i (by omega), hc i (by omega),
          show t + i + 1 = t + (i + 1) by omega, hc (i + 1) (by omega)]
        cases c <;> rfl
      refine ⟨⟨false, odd⟩, fun i hi => ?_⟩
      have ho := odd i hi
      rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by omega] at ho
      rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega, step (2 * j + 2) (t + i), ho,
        hw i (by omega), show t + i + 1 = t + (i + 1) by omega, hw (i + 1) (by omega)]
      rfl
  have h := (key (m - 1) (by omega)).2 0 (by omega)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega, Nat.add_zero, h1 t] at h
  exact Bool.noConfusion h

end Ruliology.CellularAutomata.Rule30OneDiagonal
