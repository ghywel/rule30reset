import Ruliology.CellularAutomata.Rule30WindowPeriods
/-! The statements of the two earlier S56 modules (gptM5's proposal, R362, and geminiM5's strengthened form, E5) that the
kit module keeps, each derived from the theorem that replaces it. The constants are those of the earlier statements,
except where a note says that the new one is better. -/
open Ruliology.CellularAutomata Rule30WindowPeriods Rule30Realization
open Rule30DrivenWindow.Carpet (History)
open Rule30DrivenLogWindow (LeftmostAt)
namespace Old

/-- E5 `moving_periods_set`. -/
theorem moving_periods_set {α : Type} (x : Nat → α) {P : Nat → Prop} {a M L B : Nat}
    (len : 0 < L) (room : a + L + M ≤ B + 1) (hpos : ∀ p, P p → 0 < p) (hcap : ∀ p, P p → p ≤ M)
    (hfw : ∀ p q, P p → P q → p ≠ q → p + q - Nat.gcd p q ≤ M)
    (bad : ∀ p, P p → ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + M ≤ B + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, P p → ¬ Fits x j (min (M + L) (B + 1 - j)) p :=
  moving_periods len room (fun p h => ⟨hpos p h, hcap p h⟩)
    (fun p q h g e => by have := hfw p q h g e; omega) bad

/-- R362 and E5 `moving_periods`, all periods up to Q. -/
theorem moving_periods {α : Type} (x : Nat → α) {a Q L B : Nat} (pos : 2 ≤ Q) (len : 0 < L)
    (room : a + L + 2 * Q ≤ B + 3)
    (bad : ∀ p, 0 < p → p ≤ Q → ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + 2 * Q ≤ B + 3 ∧ ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
      ¬ Fits x j (min (2 * Q - 2 + L) (B + 1 - j)) p := by
  obtain ⟨s, h1, h2, h3⟩ := Rule30WindowPeriods.moving_periods (x := x) (P := fun p => 0 < p ∧ p ≤ Q)
    (M := 2 * Q - 2) len (by omega) (fun p h => by omega)
    (fun p q h g e => by have := Nat.gcd_pos_of_pos_left q h.1; omega) (fun p h => bad p h.1 h.2)
  exact ⟨s, h1, by omega, fun j l u p a b => h3 j l u p ⟨a, b⟩⟩

/-- E5 `moving_periods_multiples`: the multiples of g up to gk need only width 2gk − 2g + L. -/
theorem multiples {α : Type} (x : Nat → α) {a g k L B : Nat} (hg : 0 < g) (hk : 2 ≤ k) (len : 0 < L)
    (room : a + L + (2 * (g * k) - 2 * g) ≤ B + 1)
    (bad : ∀ m, 0 < m → m ≤ k → ∃ i, a + L - 1 ≤ i ∧ i + g * m ≤ B ∧ x i ≠ x (i + g * m)) :
    ∃ s, a ≤ s ∧ s + L + (2 * (g * k) - 2 * g) ≤ B + 1 ∧ ∀ j, s ≤ j → j < s + L → ∀ m, 0 < m → m ≤ k →
      ¬ Fits x j (min (2 * (g * k) - 2 * g + L) (B + 1 - j)) (g * m) := by
  have two := Nat.mul_le_mul_left g hk
  obtain ⟨s, h1, h2, h3⟩ := Rule30WindowPeriods.moving_periods (x := x)
    (P := fun p => ∃ m, 0 < m ∧ m ≤ k ∧ p = g * m) (M := 2 * (g * k) - 2 * g) len room
    (fun p ⟨m, m1, m2, e⟩ => by
      have := Nat.mul_pos hg m1; have := Nat.mul_le_mul_left g m2; omega)
    (fun p q ⟨m, m1, m2, e⟩ ⟨l, l1, l2, f⟩ ne => by
      subst e f
      have := Nat.gcd_mul_left g m l
      have := Nat.mul_le_mul_left g (Nat.gcd_pos_of_pos_left l m1)
      have : m ≠ l := fun e => ne (by rw [e])
      have := Nat.mul_le_mul_left g (show m + l + 1 ≤ 2 * k by omega)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm] at this
      omega)
    (fun p ⟨m, m1, m2, e⟩ => e ▸ bad m m1 m2)
  exact ⟨s, h1, h2, fun j l u m a b => h3 j l u _ ⟨m, a, b, rfl⟩⟩

/-- E5 `moving_periods_odd`: odd periods up to 2k+1 need only width 4k − 1 + L + … : distinct odd p, q have p + q ≤ 4k. -/
theorem odd {α : Type} (x : Nat → α) {a k L B : Nat} (hk : 1 ≤ k) (len : 0 < L)
    (room : a + L + (4 * k - 1) ≤ B + 1)
    (bad : ∀ p, 0 < p → p ≤ 2 * k + 1 → p % 2 = 1 → ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + (4 * k - 1) ≤ B + 1 ∧ ∀ j, s ≤ j → j < s + L →
      ∀ p, 0 < p → p ≤ 2 * k + 1 → p % 2 = 1 → ¬ Fits x j (min (4 * k - 1 + L) (B + 1 - j)) p := by
  obtain ⟨s, h1, h2, h3⟩ := Rule30WindowPeriods.moving_periods (x := x)
    (P := fun p => 0 < p ∧ p ≤ 2 * k + 1 ∧ p % 2 = 1) (M := 4 * k - 1) len room (fun p h => by omega)
    (fun p q h g e => by have := Nat.gcd_pos_of_pos_left q h.1; omega) (fun p h => bad p h.1 h.2.1 h.2.2)
  exact ⟨s, h1, h2, fun j l u p a b c => h3 j l u p ⟨a, b, c⟩⟩

/-- A row with leftmost black cell lo, read at column i, is a driven history with d = i − lo. -/
def at_ (x : Int → Bool) (i : Int) : History := fun t j => evol x t (i + j)

theorem west_at (x : Int → Bool) (i : Int) : Rule30DrivenWindow.Carpet.West (at_ x i) := fun t j _ => by
  change Rule30Jen.rule (evol x t (i + j - 1)) (evol x t (i + j)) (evol x t (i + j + 1)) = _
  rw [show i + j - 1 = i + (j - 1) by omega, show i + j + 1 = i + (j + 1) by omega]; rfl

theorem edge_at {x : Int → Bool} {lo i : Int} (hlo : x lo = true) (hzero : ∀ j < lo, x j = false)
    (hcol : lo ≤ i) : LeftmostAt (at_ x i) 0 (-((i - lo).toNat : Int)) :=
  ⟨by change x _ = true; rw [show i + -((i - lo).toNat : Int) = lo by omega]; exact hlo,
   fun j hj => hzero _ (by omega)⟩

/-- E5 `obsAt`. -/
def obsAt (x : Int → Bool) (i : Int) (t : Nat) : Bool × Bool := (evol x t i, evol x t i || evol x t (i + 1))

theorem obs_eq (x : Int → Bool) (i : Int) : observation (at_ x i) = obsAt x i := by
  funext t; simp [observation, at_, obsAt]

/-- E5 `leftmost_run_any` allowed one more tick. -/
theorem leftmost_run_any {x : Int → Bool} {lo i : Int} (hlo : x lo = true) (hzero : ∀ j < lo, x j = false)
    (hcol : lo ≤ i) (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2 * a + L + (i - lo).toNat ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q → ¬ Fits (obsAt x i) j (2 * Q - 2 + L) p :=
  obs_eq x i ▸ run (west_at x i) (edge_at hlo hzero hcol) pos len

/-- E5 `leftmost_repeat_deficit_explicit`, with a smaller threshold. -/
theorem leftmost_repeat_deficit {x : Int → Bool} {lo i : Int} (hlo : x lo = true)
    (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i) (D : Nat) {u s n : Nat} (hs : deficitAge D ≤ s)
    (hu : u < s) (eq : ∀ k < n, obsAt x i (u + k) = obsAt x i (s + k)) : n + D ≤ s + (i - lo).toNat :=
  repeat_deficit (west_at x i) (edge_at hlo hzero hcol) hs hu (obs_eq x i ▸ eq)

/-- E5 `leftmost_run_uniform_explicit`, likewise. -/
theorem leftmost_run_uniform {x : Int → Bool} {lo i : Int} (hlo : x lo = true) (hzero : ∀ j < lo, x j = false)
    (hcol : lo ≤ i) (D : Nat) {a Q L : Nat} (late : deficitAge (D + 1) ≤ a + L) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s + D ≤ 2 * a + L + (i - lo).toNat ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q → ¬ Fits (obsAt x i) j (2 * Q - 2 + L) p := by
  obtain ⟨s, h1, h2, h3⟩ := run_late (west_at x i) (edge_at hlo hzero hcol) late pos len
  exact ⟨s, h1, by omega, obs_eq x i ▸ h3⟩

/-- R362 and E5 `observed_run_any`: the single seed. -/
theorem observed_run_any (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2 * a + L ∧ ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
      ¬ Fits Rule30EdgeLocation.observed j (2 * Q - 2 + L) p :=
  run (h := Rule30Jen.cell) (d := 0) (fun _ _ _ => rfl)
    ⟨rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩ pos len

/-- R362 `eastern_run_uniform` (`Uniform.lean`), with an explicit threshold: the centre is white exactly on T + rk. The
stretch where this is asked is r ticks longer than in R362, since `eastern` reads whole cycles. -/
theorem eastern_run_uniform (D : Nat) {T r a Q L : Nat} (late : deficitAge D ≤ T + r * (a + L - 1) + 1)
    (hr : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (white : ∀ t, T + r * a ≤ t → t + D ≤ 2 * (T + r * (a + L - 1)) + 2 * (r * Q) + r * L →
      (Rule30Jen.cell t 0 = false ↔ ∃ k : Nat, t = T + r * k)) :
    ∃ s, a ≤ s ∧ T + r * (s + L - 1) + D ≤ 2 * (T + r * (a + L - 1)) + 2 * r ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => Rule30Jen.cell (T + r * k) 1) j (2 * Q - 2 + L) p := by
  have early := Nat.mul_le_mul_left r (show a ≤ a + L - 1 by omega)
  have bit (t : Nat) (h1 : T + r * (a + L - 1) ≤ t) (h2 : t + r + D ≤ 2 * (T + r * (a + L - 1)) + 2 * (r * Q)) :
      Rule30Jen.cell (t + r) 0 = Rule30Jen.cell t 0 := by
    have e : Rule30Jen.cell (t + r) 0 = false ↔ Rule30Jen.cell t 0 = false := by
      rw [white _ (by omega) (by omega), white t (by omega) (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => have := Nat.zero_le (r * (a + L - 1)); omega
        | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
    cases h : Rule30Jen.cell (t + r) 0 <;> cases g : Rule30Jen.cell t 0 <;> simp [h, g] at e ⊢
  obtain ⟨s, h1, h2, h3⟩ := eastern_run (h := Rule30Jen.cell) (d := 0) (D := D) (T := T) (a := a) (fun _ _ _ => rfl)
    ⟨rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩ late hr pos len (fun t l u => bit t l (by omega))
  refine ⟨s, h1, by omega, fun j l u p p1 p2 ok => h3 j l u p p1 p2 fun i i1 i2 => funext fun v => ?_⟩
  have e := ok i i1 i2
  have far : r * (i + p) ≤ r * (s + L - 1) + r * (2 * Q + L - 3) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left r (by omega)
  have cut : r * (2 * Q + L - 3) + 3 * r = 2 * (r * Q) + r * L := by
    rw [Nat.mul_left_comm 2, Nat.mul_comm 3 r, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  have v2 := v.isLt
  have near := Nat.mul_le_mul_left r (show i ≤ i + p by omega)
  have start := Nat.mul_le_mul_left r (show a ≤ i by omega)
  have read (k : Nat) (k1 : r * a ≤ r * k) (k2 : r * k ≤ r * (i + p)) : eastern Rule30Jen.cell T r k v =
      (decide (v.val = 0) && Rule30Jen.cell (T + r * k) 1) := by
    have w := white (T + r * k + v) (by omega) (by omega)
    unfold eastern
    by_cases zero : v.val = 0
    · rw [zero] at w ⊢
      rw [w.2 ⟨k, rfl⟩]; simp
    · cases c : Rule30Jen.cell (T + r * k + v) 0 with
      | true => simp [zero]
      | false =>
        obtain ⟨l, hl⟩ := w.1 c
        have e : r * k + v = r * l := by omega
        have := congrArg (· % r) e
        simp only [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt v2] at this
        exact absurd this zero
  rw [read i start near, read (i + p) (by omega) (Nat.le_refl _)]
  exact congrArg (decide (v.val = 0) && ·) e
end Old
