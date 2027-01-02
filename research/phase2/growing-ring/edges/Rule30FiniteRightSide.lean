module

public import Ruliology.CellularAutomata.Rule30DrivenLeftWindows
import Ruliology.CellularAutomata.Rule30NoGroupCover

/-!
# Rule 30 beside a machine with finitely many states

Keep the left half of Rule 30, the cells `p < 0`, and let a machine take the place of everything to its right. The machine has a state
`q t`. It reads the last cell `-1`, moves by a fixed rule `step`, and shows one cell `out (q t)`, which the cell `-1` uses as its right
neighbour. A closed ring of `W` cells hung on the half-line is an example with `2 ^ W` states. Ordinary Rule 30 is the same picture with a
right half whose number of states is not bounded. The start has finitely many black cells on the left.

* `no_periodic_column`: beside a machine with finitely many states no column of the left half is eventually periodic, unless the left
  half and the machine's output stay white for ever.
* `states_bound`: if the cell `-1` has period `P` at the ticks `a, …, b`, and a fixed machine runs the right side during these ticks, then
  the machine passes through at least `(b + 2 - 2 a - m) / (2 P)` states, where `-m` is the leftmost black cell of the start. What the right
  side does before `a` and after `b` does not matter.
* `clock`: so the number of states has to grow in proportion to time, and that is enough. For every start with a white cell `-1` a machine
  that only counts the ticks keeps the cell `-1` white for ever.
* `news`, for ordinary rows: if the centre has period `P` at the ticks `a, …, b`, then no fixed guess of the cell `W + 1` from the cells
  `0, …, W` stays right when `b` is larger than `2 a + 2 P 2 ^ W + m`.
* `cells_no_periodic_column`, `cells_bound`: the first two statements for `W` cells under any rule.
* `not_periodic_of_slow_memory`: a right side whose memory grows, with long enough quiet windows, still excludes an eventually periodic
  cell `-1`.

**Proof.** At equal phase of a periodic column the machine, with the cells between, moves by a fixed map. With finitely many states it
returns, so the output is periodic from then on. Two neighbouring periodic columns contradict the moving left edge (Jen's argument,
`Rule30DrivenLeft`, `Rule30DrivenLeftWindows`).

`Rule30MachineFolds` has machines that watch an ordinary row. Its `finite_state` is `news` without a bound, and its `clock` is a machine that
hides a column. Here the machine stands in place of the right half and acts on the left one.

**Limits.** In ordinary Rule 30 the right half has room for about `t` bits at tick `t`, and about `log₂ t` bits are enough for a machine
made for the purpose (`clock`). So counting states alone cannot exclude a periodic centre.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiniteRightSide

open Rule30Jen Rule30DrivenLeft

variable {S : Type} {step : S → Bool → S} {out : S → Bool} {c : Nat → Bool} {s : Int → Bool}
  {q : Nat → S}

/-- The cells `p < 0` are driven by the output of a machine that reads the cell `-1`, at the ticks
`a, …, b`. -/
structure Runs (step : S → Bool → S) (out : S → Bool) (c : Nat → Bool) (s : Int → Bool) (q : Nat → S)
    (a b : Nat) : Prop where
  shows : ∀ t, a ≤ t → t ≤ b + 1 → c t = out (q t)
  moves : ∀ t, a ≤ t → t ≤ b → q (t + 1) = step (q t) (L c s t (-1))

/-- **How many states a periodic column needs.** Let the cell `-1` have period `P` at the ticks
`a, …, b`, and let a fixed machine run the right side during these ticks, with its states in the list `l`.
Then `b + 2 ≤ 2 a + 2 P |l| + m`, where `-m` is the leftmost black cell of the start. -/
theorem states_bound {a b P m : Nat} (hr : Runs step out c s q a b) (hP : 0 < P) (hm : 0 < m)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (l : List S) (hl : ∀ t, a ≤ t → t ≤ b → q t ∈ l)
    (hper : ∀ t, a ≤ t → t + P ≤ b → L c s (t + P) (-1) = L c s t (-1)) :
    b + 2 ≤ 2 * a + 2 * (l.length * P) + m := by
  by_cases hshort : b < a + l.length * P
  · omega
  have hlong : a + l.length * P ≤ b := Nat.le_of_not_lt hshort
  have hle : ∀ k, k ≤ l.length → k * P ≤ l.length * P := fun k hk => Nat.mul_le_mul_right P hk
  obtain ⟨i, j, hij, hj, he⟩ := Rule30NoGroupCover.pigeon_le l
    (fun k => if k ≤ l.length then q (a + k * P) else q a) (fun k => by
      by_cases hk : k ≤ l.length
      · simp only [hk, ite_true]; exact hl _ (by omega) (by have := hle k hk; omega)
      · simp only [hk, ite_false]; exact hl _ (Nat.le_refl _) (by omega))
  simp only [show i ≤ l.length by omega, hj, ite_true] at he
  have hjP := hle j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [Nat.add_mul] at he hjP
  have hdP : 0 < d * P := Nat.mul_pos (by omega) hP
  -- the column repeats with period `d * P` inside the window
  have hcol : ∀ k t, a ≤ t → t + k * P ≤ b → L c s (t + k * P) (-1) = L c s t (-1) := by
    intro k
    induction k with
    | zero => intro t _ _; simp
    | succ k ih =>
      intro t h1 h2
      rw [Nat.succ_mul] at h2 ⊢
      rw [← Nat.add_assoc, hper (t + k * P) (by omega) (by omega), ih t h1 (by omega)]
  -- so does the state
  have hq : ∀ e, a + i * P + e + d * P ≤ b + 1 → q (a + i * P + e + d * P) = q (a + i * P + e) := by
    intro e
    induction e with
    | zero => intro _; rw [Nat.add_zero, Nat.add_assoc, ← he]
    | succ e ih =>
      intro h
      rw [show a + i * P + (e + 1) + d * P = a + i * P + e + d * P + 1 by omega,
        show a + i * P + (e + 1) = a + i * P + e + 1 by omega,
        hr.moves _ (by omega) (by omega), hr.moves _ (by omega) (by omega), ih (by omega),
        hcol d _ (by omega) (by omega)]
  have hN := Rule30DrivenLeftWindows.column_neg_one_period_window_bound_local c s (P := d * P) (m := m)
    (T := a + i * P) (N := b + 1 - (a + i * P + d * P)) hdP hm
    (fun t h1 h2 => by
      rw [hr.shows _ (by omega) (by omega), hr.shows _ (by omega) (by omega)]
      have := hq (t - (a + i * P)) (by omega)
      rw [show a + i * P + (t - (a + i * P)) = t by omega] at this
      rw [this])
    hs0 hs1 (fun t h1 h2 => hcol d t (by omega) (by omega))
  omega

/-- All lists of `n` colours. -/
private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem mem_words : ∀ (n : Nat) (w : List Bool), w.length = n → w ∈ words n
  | 0, [], _ => by simp [words]
  | n + 1, x :: w, h => by
    have := mem_words n w (by simpa using h)
    cases x <;> simp [words, this]

/-- **No finite right side gives a repeating column.** Let a machine with finitely many states run the
right side for ever, and let the start have finitely many black cells on the left. If the left half or the
output is ever black, then no column `j < 0` is eventually periodic. -/
theorem no_periodic_column {M : Nat} (hs : ∀ p : Int, p < -(M : Int) → s p = false)
    (hq : ∀ t, q (t + 1) = step (q t) (L c s t (-1))) (hc : ∀ t, c t = out (q t))
    (l : List S) (hl : ∀ t, q t ∈ l)
    (hblack : (∃ p : Int, p < 0 ∧ s p = true) ∨ ∃ t, c t = true) {j : Int} (hj : j < 0) :
    ¬ EventuallyPeriodic fun t => L c s t j := by
  intro hcol
  obtain ⟨T, P, hP, h⟩ := id hcol
  obtain ⟨n, hn⟩ : ∃ n : Nat, j = -(n : Int) - 1 := ⟨(-j - 1).toNat, by omega⟩
  -- the column at equal phase
  have hmul : ∀ k t, T ≤ t → L c s (t + k * P) j = L c s t j := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (h _ (by omega)).trans (ih t ht)
  -- the machine and the cells between `j` and `0` return at equal phase
  obtain ⟨i, k, hik, -, he⟩ := Rule30NoGroupCover.pigeon_le
    (l.flatMap fun u => (words n).map fun w => (u, w))
    (fun k => (q (T + k * P), (List.range n).map fun e : Nat => L c s (T + k * P) (-(e : Int) - 1)))
    (fun k => List.mem_flatMap.mpr ⟨_, hl _, List.mem_map.mpr ⟨_, mem_words n _ (by simp), rfl⟩⟩)
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  have hall : ∀ e, q (T + i * P + e + d * P) = q (T + i * P + e) ∧
      ∀ p : Int, j < p → p < 0 → L c s (T + i * P + e + d * P) p = L c s (T + i * P + e) p := by
    intro e
    induction e with
    | zero =>
      rw [Nat.add_mul, ← Nat.add_assoc] at he1 he2
      refine ⟨he1.symm, fun p h1 h2 => ?_⟩
      have := List.map_inj_left.mp he2 (-p - 1).toNat (List.mem_range.mpr (by omega))
      rw [show -(((-p - 1).toNat : Nat) : Int) - 1 = p by omega] at this
      exact this.symm
    | succ e ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hj' := hmul d (T + i * P + e) (by omega)
      -- the cells `j, …, 0` agree
      have hp : ∀ p : Int, j ≤ p → p ≤ 0 →
          L c s (T + i * P + e + d * P) p = L c s (T + i * P + e) p := by
        intro p h1 h2
        by_cases hpj : p = j
        · rw [hpj]; exact hj'
        by_cases hp0 : p = 0
        · rw [hp0, L_col0, L_col0, hc, hc, ih1]
        · exact ih2 p (by omega) (by omega)
      rw [show T + i * P + (e + 1) + d * P = T + i * P + e + d * P + 1 by omega,
        show T + i * P + (e + 1) = T + i * P + e + 1 by omega]
      refine ⟨by rw [hq, hq, ih1, hp (-1) (by omega) (by omega)], fun p h1 h2 => ?_⟩
      rw [L_succ h2, L_succ h2, hp (p - 1) (by omega) (by omega), hp p (by omega) (by omega),
        hp (p + 1) (by omega) (by omega)]
  refine no_periodic_column_of_bounded hs hblack
    ⟨T + i * P, d * P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩ hj hcol
  have := (hall (t - (T + i * P))).1
  rw [show T + i * P + (t - (T + i * P)) = t by omega] at this
  rw [hc, hc, this]

/-- **A clock is enough.** For every start with a white cell `-1` there is an output sequence, and so a
machine that only counts the ticks, for which the cell `-1` is white for ever. -/
theorem clock (s : Int → Bool) (hs : s (-1) = false) :
    ∃ c : Nat → Bool, ∀ t, L c s t (-1) = false := by
  -- the half to the left of the cell `-1`, driven by white
  let y := L (fun _ => false) fun p => s (p - 1)
  refine ⟨fun t => y t (-1), ?_⟩
  have key : ∀ t, L (fun t => y t (-1)) s t (-1) = false ∧
      ∀ p : Int, p < -1 → L (fun t => y t (-1)) s t p = y t (p + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by rw [L_zero (by omega)]; exact hs, fun p hp => ?_⟩
      rw [L_zero (by omega)]
      show _ = L _ _ 0 (p + 1)
      rw [L_zero (by omega), show p + 1 - 1 = p by omega]
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, fun p hp => ?_⟩
      · rw [L_succ (by omega), ih2 _ (by omega), ih1, show (-1 : Int) + 1 = 0 by omega, L_col0,
          show (-1 : Int) - 1 + 1 = -1 by omega]
        show rule (y t (-1)) false (y t (-1)) = false
        cases y t (-1) <;> rfl
      · have hr : L (fun t => y t (-1)) s t (p + 1) = y t (p + 1 + 1) := by
          by_cases h : p + 1 = -1
          · rw [h, ih1]; exact (L_col0 (c := fun _ => false) t).symm
          · exact ih2 _ (by omega)
        rw [L_succ (by omega), ih2 _ (by omega), ih2 p hp, hr]
        show _ = L _ _ (t + 1) (p + 1)
        rw [L_succ (by omega), show p + 1 - 1 = p - 1 + 1 by omega]
  exact fun t => (key t).1

/-! ### Ordinary rows -/

/-- Cut an ordinary history of Rule 30 at any column `j`: the cells to its west are a driven half-line. -/
private theorem cut {F : Nat → Int → Bool} (hF : ∀ t x, F (t + 1) x = rule (F t (x - 1)) (F t x) (F t (x + 1))) (j : Int) (t : Nat) :
    ∀ p : Int, p ≤ 0 → L (fun t => F t j) (fun p => F 0 (j + p)) t p = F t (j + p) := by
  induction t with
  | zero =>
    intro p hp
    by_cases h : p < 0
    · rw [L_zero h]
    · rw [show p = 0 by omega, L_col0, Int.add_zero]
  | succ t ih =>
    intro p hp
    by_cases h : p < 0
    · rw [L_succ h, ih (p - 1) (by omega), ih p hp, ih (p + 1) (by omega), hF, Int.add_sub_assoc, Int.add_assoc]
    · rw [show p = 0 by omega, L_col0, Int.add_zero]

private theorem length_words : ∀ n, (words n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [words, length_words n, Nat.pow_succ]; omega

/-- **A repeating centre needs news from every distance.** Take an ordinary history of Rule 30 with leftmost black cell `-m` at tick 0, and
any rule of thumb `guess` that says the colour of the cell `W + 1` from the centre and the cells `1, …, W`. If the centre has period `P` at the
ticks `a, …, b` and `2 a + 2 P 2 ^ W + m < b + 1`, then the guess is wrong at one of these ticks, and at a tick with a white cell `W`, when the cell
`W + 1` matters. For example, a black cell `W + 1` comes up beside a white cell `W`. -/
theorem news {F : Nat → Int → Bool} (hF : ∀ t x, F (t + 1) x = rule (F t (x - 1)) (F t x) (F t (x + 1)))
    {m W P a b : Nat} (hW : 0 < W) (hP : 0 < P) (h0 : ∀ x : Int, x < -(m : Int) → F 0 x = false) (h1 : F 0 (-(m : Int)) = true)
    (hper : ∀ t, a ≤ t → t + P ≤ b → F (t + P) 0 = F t 0) (hlong : 2 * a + 2 * (2 ^ W * P) + m < b + 1)
    (guess : Bool → List Bool → Bool) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ F t W = false ∧
      F t (W + 1) ≠ guess (F t 0) ((List.range W).map fun i : Nat => F t (i + 1)) := by
  apply Classical.byContradiction
  intro hno
  let q : Nat → List Bool := fun t => (List.range W).map fun i : Nat => F t (i + 1)
  have hget : ∀ t i, i < W → (q t).getD i false = F t (i + 1) := by
    intro t i hi; simp [q, List.getD, hi]
  have hL := cut hF 1
  have hc : ∀ t, L (fun t => F t 1) (fun p => F 0 (1 + p)) t (-1) = F t 0 := fun t => hL t (-1) (by omega)
  have hr : Runs (fun v e => (List.range W).map fun i : Nat => rule (if i = 0 then e else v.getD (i - 1) false) (v.getD i false)
      (if i + 1 < W then v.getD (i + 1) false else guess e v)) (fun v => v.getD 0 false)
      (fun t => F t 1) (fun p => F 0 (1 + p)) q a b := by
    refine ⟨fun t _ _ => by rw [hget t 0 hW]; rfl, fun t h1 h2 => ?_⟩
    refine List.map_inj_left.mpr fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [hc, hget t i hi, hF, show (i : Int) + 1 - 1 = i by omega]
    have hleft : (if i = 0 then F t 0 else (q t).getD (i - 1) false) = F t i := by
      by_cases h : i = 0
      · subst h; rfl
      · rw [ite_eq_right h, hget t (i - 1) (by omega)]; congr 1; omega
    rw [hleft]
    by_cases h : i + 1 < W
    · rw [ite_eq_left h, hget t (i + 1) h]; rfl
    · rw [ite_eq_right h]
      obtain rfl : W = i + 1 := by omega
      cases hw : F t ((i : Int) + 1)
      · have : F t ((i : Int) + 1 + 1) = guess (F t 0) (q t) := Classical.byContradiction fun hne =>
          hno ⟨t, h1, h2, by exact_mod_cast hw, by exact_mod_cast hne⟩
        rw [this]
      · cases F t i <;> cases F t ((i : Int) + 1 + 1) <;> cases guess (F t 0) (q t) <;> rfl
  have := states_bound hr hP (m := m + 1) (by omega) (fun p hp => h0 _ (by omega))
    (show F 0 (1 + -((m + 1 : Nat) : Int)) = true by rw [show (1 : Int) + -((m + 1 : Nat) : Int) = -(m : Int) by omega]; exact h1)
    (words W) (fun t _ _ => mem_words W _ (by simp [q])) (fun t h1 h2 => by rw [hc, hc]; exact hper t h1 h2)
  rw [length_words] at this
  omega

/-! ### `W` cells under any rule -/

/-- All states of `W` cells. -/
private def states (W : Nat) : List (BitVec W) := (List.range (2 ^ W)).map (BitVec.ofNat W)

private theorem mem_states {W : Nat} (v : BitVec W) : v ∈ states W :=
  List.mem_map.mpr ⟨v.toNat, List.mem_range.mpr v.isLt, by simp⟩

/-- `W` cells to the right of the half-line, closed to a ring or joined in any other way, under any rule
that may read the cell `-1`: no column `j < 0` is eventually periodic. -/
theorem cells_no_periodic_column {W M : Nat} {step : BitVec W → Bool → BitVec W} {out : BitVec W → Bool}
    {q : Nat → BitVec W} (hs : ∀ p : Int, p < -(M : Int) → s p = false)
    (hq : ∀ t, q (t + 1) = step (q t) (L c s t (-1))) (hc : ∀ t, c t = out (q t))
    (hblack : (∃ p : Int, p < 0 ∧ s p = true) ∨ ∃ t, c t = true) {j : Int} (hj : j < 0) :
    ¬ EventuallyPeriodic fun t => L c s t j :=
  no_periodic_column hs hq hc (states W) (fun _ => mem_states _) hblack hj

/-- `W` cells on the right allow period `P` at the ticks `a, …, b` only if
`b + 2 ≤ 2 a + 2 P 2 ^ W + m`. -/
theorem cells_bound {W a b P m : Nat} {step : BitVec W → Bool → BitVec W} {out : BitVec W → Bool}
    {q : Nat → BitVec W} (hr : Runs step out c s q a b) (hP : 0 < P) (hm : 0 < m)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hper : ∀ t, a ≤ t → t + P ≤ b → L c s (t + P) (-1) = L c s t (-1)) :
    b + 2 ≤ 2 * a + 2 * (2 ^ W * P) + m := by
  have := states_bound hr hP hm hs0 hs1 (states W) (fun _ _ _ => mem_states _) hper
  simpa [states] using this

/-- **Slowly growing memory.** Suppose that for every `P` and `T` there is a window `a, …, b` with
`T ≤ a` during which a fixed machine on `W` cells runs the right side, and `2 a + 2 P 2 ^ W + m < b + 2`.
The number of cells, the rule and the machine may differ from window to window. Then the cell `-1` is not
eventually periodic. -/
theorem not_periodic_of_slow_memory {m : Nat} (hm : 0 < m)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hwin : ∀ P T : Nat, 0 < P → ∃ (W a b : Nat) (step : BitVec W → Bool → BitVec W)
      (out : BitVec W → Bool) (q : Nat → BitVec W),
      T ≤ a ∧ 2 * a + 2 * (2 ^ W * P) + m < b + 2 ∧ Runs step out c s q a b) :
    ¬ EventuallyPeriodic fun t => L c s t (-1) := by
  rintro ⟨T, P, hP, h⟩
  obtain ⟨W, a, b, step, out, q, hTa, hlt, hr⟩ := hwin P T hP
  have := cells_bound hr hP hm hs0 hs1 fun t h1 _ => h t (by omega)
  omega

end Ruliology.CellularAutomata.Rule30FiniteRightSide
