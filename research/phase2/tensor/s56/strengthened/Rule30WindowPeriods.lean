module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30Quiet
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30DrivenClockWindow
public import Ruliology.CellularAutomata.Rule30MaskedRepeatLags
public import Ruliology.CellularAutomata.Rule30SettledRepeats
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# Consecutive Rule 30 windows rejecting arbitrary short period sets

This module strengthens S56 (`Rule30WindowPeriods`) in five directions:

1. Classical Fine-Wilf lemma (`fine_wilf`) and a general period-set window theorem
   (`moving_periods_set`) over arbitrary alphabets `α`: any finite period set `P` whose
   pairwise Fine-Wilf threshold is at most `M` is rejected across `L` consecutive windows
   of width `M + L`. This recovers `2Q - 2 + L` for `[1, Q]` (`moving_periods`) and
   strictly narrower windows for restricted period sets such as multiples of `g`
   (`moving_periods_multiples`, width `2Q - 2g + L`) and odd periods (`moving_periods_odd`,
   width `2Q - 3 + L`), alongside sharpness (`moving_periods_sharp`, `moving_deadline_sharp`).
2. Local forbidden factors of Rule 30's three-symbol masked observation (`obsAt_no_10`,
   `obsAt_no_121`) and single-seed genesis sharpness for both `L = 1` (`initial_sharp`)
   and `L = 2` (`initial_sharp_L2`, answering S56's open question on `L ≥ 2`).
3. Extension from the single seed to every left-bounded configuration at every column
   `i ≥ lo` (`leftmost_run_any`, `leftmost_run_log`, `leftmost_run_uniform_explicit`).
4. Explicit logarithmic `-14 ⌊log₂(a + L - 1)⌋` deadlines via `Rule30DrivenClockWindow`
   (`leftmost_run_log`, `observed_run_log`) and a completely constructive, explicit
   uniform-in-`Q` repeat deficit (`explicitAge`, `leftmost_repeat_deficit_explicit`,
   `leftmost_run_uniform_explicit`) built from `Rule30ClockReach.prefix_or_anchor`,
   `Rule30SettledRepeats.lemma_B3_sharp`, and `Rule30DrivenClockWindow` with zero
   dependency on `Rule30Orbit.Returns`.
5. Eastern-only sampling generalized from single-white cycles (`01^(r-1)`) to every
   periodic centre pattern of arbitrary period `r ≥ 1` (`eastCycle`,
   `eastern_cycle_run_of_witness`, `eastern_cycle_run_of_settled`,
   `eastern_cycle_run_log`, `eastern_cycle_run_uniform_explicit`), with single-bit
   specializations (`eastern_run_of_settled`, `eastern_run_log`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WindowPeriods

set_option autoImplicit false

/-! ## Section 1: Fine-Wilf lemma and general period-set window theorem -/

section General

/-- A local period `p` on the window `[s, s + w)`. -/
def Fits {α : Type} (x : Nat → α) (s w p : Nat) : Prop :=
  ∀ i, s ≤ i → i + p < s + w → x i = x (i + p)

private theorem fits_mul {α : Type} (x : Nat → α) {s w g : Nat}
    (fg : Fits x s w g) (i k : Nat) (hi : s ≤ i) (hk : i + k * g < s + w) :
    x i = x (i + k * g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by rw [Nat.succ_mul] at hk; omega)
    have h2 := fg (i + k * g) (by omega) (by rw [Nat.succ_mul] at hk; omega)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact h1.trans h2

private theorem fine_wilf_le {α : Type} (x : Nat → α) :
    ∀ n p q, p + q = n → 0 < p → p ≤ q →
      ∀ s w, p + q - Nat.gcd p q ≤ w → Fits x s w p → Fits x s w q →
      Fits x s w (Nat.gcd p q) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hsum hp hle s w hw fp fq
    by_cases heq : p = q
    · subst heq; simpa using fp
    · let r := q - p
      let g := Nat.gcd p q
      have hr : 0 < r := by dsimp [r]; omega
      have hgcd : Nat.gcd p r = g := by
        have h := Nat.gcd_add_self_right p r
        rw [show r + p = q by dsimp [r]; omega] at h
        exact h.symm
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
      have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left p q
      have hg_dvd_r : g ∣ r := hgcd ▸ Nat.gcd_dvd_right p r
      have hg_le_r : g ≤ r := Nat.le_of_dvd hr hg_dvd_r
      have h2p : 2 * p ≤ w := by dsimp [r] at hg_le_r; omega
      have fp' : Fits x (s + p) (w - p) p := fun i hi1 hi2 =>
        fp i (by omega) (by omega)
      have fr' : Fits x (s + p) (w - p) r := fun i hi1 hi2 => by
        have e1 := fp (i - p) (by omega) (by omega)
        have e2 := fq (i - p) (by omega) (by dsimp [r] at hi2; omega)
        rw [show i - p + p = i by omega] at e1
        rw [show i - p + q = i + r by dsimp [r]; omega] at e2
        exact e1.symm.trans e2
      have fg' : Fits x (s + p) (w - p) g := by
        by_cases hpr : p ≤ r
        · rw [← hgcd]
          exact ih (p + r) (by dsimp [r]; omega) p r rfl hp hpr (s + p) (w - p)
            (by dsimp [r] at hgcd ⊢; rw [hgcd]; omega) fp' fr'
        · rw [← hgcd, Nat.gcd_comm]
          exact ih (r + p) (by dsimp [r]; omega) r p rfl hr (by omega) (s + p) (w - p)
            (by rw [Nat.gcd_comm, hgcd]; dsimp [r]; omega) fr' fp'
      intro i hi1 hi2
      by_cases hge : s + p ≤ i
      · exact fg' i hge (by omega)
      · have hip : i + p < s + w := by omega
        have e1 : x i = x (i + p) := fp i hi1 hip
        by_cases hig : s + p ≤ i + g
        · obtain ⟨k, hk⟩ := hg_dvd_p
          have hk1 : 1 ≤ k := by
            rcases k with _ | k
            · simp at hk; omega
            · omega
          have hstep : i + p = (i + g) + (k - 1) * g := by
            have hmul : (k - 1) * g + g = k * g := by
              rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
            rw [Nat.mul_comm] at hk
            omega
          have e2 := fits_mul x fg' (i + g) (k - 1) hig (by omega)
          rw [← hstep] at e2
          exact e1.trans e2.symm
        · have higp : i + g + p < s + w := by omega
          have e2 : x (i + g) = x (i + g + p) := fp (i + g) (by omega) higp
          have e3 : x (i + p) = x (i + p + g) := fg' (i + p) (by omega) (by omega)
          rw [show i + p + g = i + g + p by omega] at e3
          exact e1.trans (e3.trans e2.symm)

/-- Classical Fine-Wilf theorem on a finite window `[s, s + w)`. -/
theorem fine_wilf {α : Type} (x : Nat → α) {s w p q : Nat}
    (hp : 0 < p) (hq : 0 < q) (hw : p + q - Nat.gcd p q ≤ w)
    (fp : Fits x s w p) (fq : Fits x s w q) : Fits x s w (Nat.gcd p q) := by
  by_cases hle : p ≤ q
  · exact fine_wilf_le x (p + q) p q rfl hp hle s w hw fp fq
  · rw [Nat.gcd_comm]
    exact fine_wilf_le x (q + p) q p rfl hq (by omega) s w (by rw [Nat.gcd_comm]; omega) fq fp

private theorem fine_wilf_step {α : Type} (x : Nat → α) {k w p q i : Nat}
    (hp : 0 < p) (hq : 0 < q) (hfw : p + q - Nat.gcd p q ≤ i + p - k)
    (hki : k ≤ i) (hipw : i + p < k + w)
    (fp : Fits x k (i + p - k) p) (fq : Fits x k w q) : x i = x (i + p) := by
  let g := Nat.gcd p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hg_le_q : g ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hkq : k + q ≤ i + p := by omega
  have fq_ov : Fits x k (i + p - k) q := fun t ht1 ht2 => fq t ht1 (by omega)
  have fg : Fits x k (i + p - k) g := fine_wilf x hp hq hfw fp fq_ov
  have eq_q : x (i + p - q) = x (i + p) := by
    have h := fq (i + p - q) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : q ≤ i + p)] at h
  have eq_mod : x i = x (i + p - q) := by
    by_cases hpq : q ≤ p
    · obtain ⟨a, ha⟩ := Nat.gcd_dvd_left p q
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right p q
      have hdiff : i + p - q = i + (a - b) * g := by
        have hba : b ≤ a := by
          apply Nat.le_of_not_gt; intro hgt
          have := Nat.mul_lt_mul_of_pos_left hgt hg_pos
          dsimp [g] at this; omega
        rw [Nat.sub_mul, Nat.mul_comm a g, Nat.mul_comm b g]
        dsimp [g]; rw [← ha, ← hb]
        omega
      rw [hdiff]
      exact fits_mul x fg i (a - b) hki (by omega)
    · obtain ⟨a, ha⟩ := Nat.gcd_dvd_left p q
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right p q
      have hdiff : i = (i + p - q) + (b - a) * g := by
        have hab : a ≤ b := by
          apply Nat.le_of_not_gt; intro hgt
          have := Nat.mul_lt_mul_of_pos_left hgt hg_pos
          dsimp [g] at this; omega
        rw [Nat.sub_mul, Nat.mul_comm b g, Nat.mul_comm a g]
        dsimp [g]; rw [← ha, ← hb]
        omega
      have h := fits_mul x fg (i + p - q) (b - a) (by omega) (by omega)
      rw [← hdiff] at h
      exact h.symm
  exact eq_mod.trans eq_q

/-- General period-set moving-window theorem: if every period `p` in `P` has a
mismatch in `[a + L - 1, B]` and every distinct pair `p, q ∈ P` satisfies
`p + q - gcd(p, q) ≤ M`, then some start `s` with `a ≤ s` and `s + L + M ≤ B + 1`
begins `L` consecutive windows of clipped width `min (M + L) (B + 1 - j)` that
each reject every `p ∈ P`. -/
theorem moving_periods_set {α : Type} (x : Nat → α) {P : Nat → Prop} {a M L B : Nat}
    (len : 0 < L) (room : a + L + M ≤ B + 1)
    (hpos : ∀ p, P p → 0 < p)
    (hcap : ∀ p, P p → p ≤ M)
    (hfw : ∀ p q, P p → P q → p ≠ q → p + q - Nat.gcd p q ≤ M)
    (bad : ∀ p, P p → ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + M ≤ B + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, P p → ¬ Fits x j (min (M + L) (B + 1 - j)) p := by
  apply Classical.byContradiction
  intro no
  have find (s : Nat) (u : a ≤ s) (v : s + L + M ≤ B + 1) :
      ∃ j p, s ≤ j ∧ j < s + L ∧ P p ∧ Fits x j (min (M + L) (B + 1 - j)) p := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨s, u, v, fun j h g p hp fit => miss ⟨j, p, h, g, hp, fit⟩⟩
  obtain ⟨j, p, hj, ju, hp, f⟩ := find a (Nat.le_refl a) room
  have hp0 : 0 < p := hpos p hp
  have hpM : p ≤ M := hcap p hp
  have extend (i : Nat) (lo : j ≤ i) (hi : i + p ≤ B) : x i = x (i + p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i + p < j + (M + L)
      · exact f i lo (by omega)
      obtain ⟨k, q, hk1, hk2, hq, r⟩ := find (i + p + 1 - (M + L)) (by omega) (by omega)
      by_cases same : p = q
      · subst same
        exact r i (by omega) (by omega)
      · have hq0 : 0 < q := hpos q hq
        have hfw_pq : p + q - Nat.gcd p q ≤ M := hfw p q hp hq same
        have hg_le : Nat.gcd p q ≤ q := Nat.le_of_dvd hq0 (Nat.gcd_dvd_right p q)
        have hki : k ≤ i := by omega
        have fp_ov : Fits x k (i + p - k) p := fun t ht1 ht2 =>
          ih t (by omega) (by omega) (by omega)
        exact fine_wilf_step x hp0 hq0 (by omega) hki (by omega) fp_ov r
  obtain ⟨i, lo, hi, d⟩ := bad p hp
  exact d (extend i (by omega) hi)

/-- Specialization to all periods `1 ≤ p ≤ Q` (`Q ≥ 2`), width `2Q - 2 + L`. -/
theorem moving_periods {α : Type} (x : Nat → α) {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a + L + 2 * Q ≤ B + 3)
    (bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + 2 * Q ≤ B + 3 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q → ¬ Fits x j (min (2 * Q - 2 + L) (B + 1 - j)) p := by
  have h := moving_periods_set x (P := fun p => 0 < p ∧ p ≤ Q) (M := 2 * Q - 2)
    len (by omega) (fun _ hp => hp.1) (fun _ hp => by omega)
    (fun p q hp hq ne => by
      have hg : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.1
      omega)
    (fun p hp => bad p hp.1 hp.2)
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, by omega, fun j hj1 hj2 p hp1 hp2 => h3 j hj1 hj2 p ⟨hp1, hp2⟩⟩

/-- Multiples of `g` up to `g * k` (`g ≥ 1, k ≥ 2`) need width only `2*g*k - 2*g + L`,
saving `2 * g - 2` letters over `moving_periods` (for even periods: `2Q - 4 + L`). -/
theorem moving_periods_multiples {α : Type} (x : Nat → α) {a g k L B : Nat}
    (hg : 0 < g) (hk : 2 ≤ k) (len : 0 < L) (room : a + L + 2 * g * k ≤ B + 2 * g + 1)
    (bad : ∀ m, 0 < m → m ≤ k →
      ∃ i, a + L - 1 ≤ i ∧ i + g * m ≤ B ∧ x i ≠ x (i + g * m)) :
    ∃ s, a ≤ s ∧ s + L + 2 * g * k ≤ B + 2 * g + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ m, 0 < m → m ≤ k →
        ¬ Fits x j (min (2 * g * k - 2 * g + L) (B + 1 - j)) (g * m) := by
  let P : Nat → Prop := fun p => ∃ m, 0 < m ∧ m ≤ k ∧ p = g * m
  have h2g : 2 * g ≤ 2 * g * k := by
    have := Nat.mul_le_mul_left (2 * g) hk; omega
  have h2gk : 2 * g * k = 2 * (g * k) := Nat.mul_assoc 2 g k
  have hgk_ge : 2 * g ≤ g * k := by
    have := Nat.mul_le_mul_left g hk; rw [Nat.mul_comm g 2] at this; omega
  have h := moving_periods_set x (P := P) (a := a) (M := 2 * g * k - 2 * g) (L := L) (B := B)
    len (by omega)
    (by rintro _ ⟨m, hm, _, rfl⟩; exact Nat.mul_pos hg hm)
    (by
      rintro _ ⟨m, _, hmk, rfl⟩
      have h1 : g * m ≤ g * k := Nat.mul_le_mul_left g hmk
      omega)
    (by
      rintro _ _ ⟨m1, hm1, hm1k, rfl⟩ ⟨m2, hm2, hm2k, rfl⟩ ne
      have hne : m1 ≠ m2 := fun e => ne (e ▸ rfl)
      have hdvd : g ∣ Nat.gcd (g * m1) (g * m2) :=
        Nat.dvd_gcd (Nat.dvd_mul_right g m1) (Nat.dvd_mul_right g m2)
      have hgp : 0 < Nat.gcd (g * m1) (g * m2) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hg hm1)
      have hge : g ≤ Nat.gcd (g * m1) (g * m2) := Nat.le_of_dvd hgp hdvd
      have hsum : m1 + m2 ≤ 2 * k - 1 := by omega
      have hmul := Nat.mul_le_mul_left g hsum
      rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm g 2] at hmul
      omega)
    (by rintro _ ⟨m, hm1, hm2, rfl⟩; exact bad m hm1 hm2)
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, by omega, fun j hj1 hj2 m hm1 hm2 => h3 j hj1 hj2 (g * m) ⟨m, hm1, hm2, rfl⟩⟩

/-- Odd periods up to `2k + 1` (`k ≥ 1`) need width only `4k - 1 + L = 2Q - 3 + L`,
saving one letter over `moving_periods`. -/
theorem moving_periods_odd {α : Type} (x : Nat → α) {a k L B : Nat}
    (hk : 1 ≤ k) (len : 0 < L) (room : a + L + 4 * k ≤ B + 2)
    (bad : ∀ p, 0 < p → p ≤ 2 * k + 1 → p % 2 = 1 →
      ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) :
    ∃ s, a ≤ s ∧ s + L + 4 * k ≤ B + 2 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ 2 * k + 1 → p % 2 = 1 →
        ¬ Fits x j (min (4 * k - 1 + L) (B + 1 - j)) p := by
  have h := moving_periods_set x (P := fun p => 0 < p ∧ p ≤ 2 * k + 1 ∧ p % 2 = 1)
    (M := 4 * k - 1) len (by omega)
    (fun _ hp => hp.1) (fun _ hp => by omega)
    (fun p q hp hq ne => by
      have hg : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.1
      have hsum : p + q ≤ 4 * k := by omega
      omega)
    (fun p hp => bad p hp.1 hp.2.1 hp.2.2)
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, by omega, fun j hj1 hj2 p hp1 hp2 hp3 => h3 j hj1 hj2 p ⟨hp1, hp2, hp3⟩⟩

/-- Width sharpness of `moving_periods` on binary streams (`Q` vs `Q - 1` pulses). -/
theorem moving_periods_sharp {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, L - 1 ≤ i ∧ i + p ≤ L + 2 * Q - 2 ∧ x i ≠ x (i + p)) ∧
      ∀ s, ∃ j p, s ≤ j ∧ j < s + L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (2 * Q - 3 + L) p := by
  let c := L + Q - 1
  let x := fun t => if t < c then decide ((c - t) % Q = 0) else decide ((t - c) % (Q - 1) = 0)
  have white (t : Nat) (lo : c - Q < t) (hi : t < c + Q - 1) (ne : t ≠ c) : x t = false := by
    unfold x
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
  refine ⟨x, ?_, ?_⟩
  · intro p g u
    by_cases e : p = Q
    · refine ⟨c - 1, by omega, by omega, ?_⟩
      rw [white _ (by omega) (by omega) (by omega)]
      simp [x, show ¬ c - 1 + p < c by omega, show c - 1 + p - c = Q - 1 by omega]
    · refine ⟨c - Q, by omega, by omega, ?_⟩
      rw [white (c - Q + p) (by omega) (by omega) (by omega)]
      simp [x, show c - Q < c by omega, show c - (c - Q) = Q by omega]
  intro s
  by_cases early : s ≤ 1
  · refine ⟨s, Q, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi hu
    by_cases e : i + Q < c
    · simp [x, e, show i < c by omega, show c - i = c - (i + Q) + Q by omega, Nat.add_mod_right]
    by_cases h : i + Q = c
    · simp [x, h, show i < c by omega, show c - i = Q by omega]
    rw [white i (by omega) (by omega) (by omega), white (i + Q) (by omega) (by omega) (by omega)]
  · refine ⟨s + L - 1, Q - 1, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi hu
    by_cases e : i < c
    · rw [white i (by omega) (by omega) (by omega),
          white (i + (Q - 1)) (by omega) (by omega) (by omega)]
    simp [x, e, show ¬ i + (Q - 1) < c by omega,
          show i + (Q - 1) - c = i - c + (Q - 1) by omega, Nat.add_mod_right]

/-- Deadline sharpness of `moving_periods` on binary streams (lone pulse at `B`). -/
theorem moving_deadline_sharp {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a + L + 2 * Q ≤ B + 3) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p)) ∧
      ∀ s, s + L + 2 * Q < B + 3 → Fits x s (2 * Q - 2 + L) 1 := by
  refine ⟨fun t => decide (t = B), ?_, ?_⟩
  · intro p hp pq
    refine ⟨B - p, by omega, by omega, ?_⟩
    simp [show B - p ≠ B by omega, show B - p + p = B by omega]
  · intro s hs i lo hi
    simp [show i ≠ B by omega, show i + 1 ≠ B by omega]

/-- Any uniform repeat-length deficit transfers directly to `moving_periods_set`. -/
theorem observed_run_of_margin {α : Type} (x : Nat → α) {P : Nat → Prop} {a Q M L D : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (width : D ≤ a + L)
    (hpos : ∀ p, P p → 0 < p) (hleQ : ∀ p, P p → p ≤ Q)
    (hcap : ∀ p, P p → p ≤ M) (hM : M ≤ 2 * Q - 2)
    (hfw : ∀ p q, P p → P q → p ≠ q → p + q - Nat.gcd p q ≤ M)
    (margin : ∀ p d, P p → 2 ≤ d →
      (∀ k < d, x (a + L - 1 + k) = x (a + L - 1 + p + k)) → d + D ≤ a + L - 1 + p) :
    ∃ s, a ≤ s ∧ s + D + M ≤ 2 * a + L + 2 * Q - 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, P p → ¬ Fits x j (M + L) p := by
  let B := 2 * a + 2 * L + 2 * Q - D - 2
  have bad : ∀ p, P p → ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ x i ≠ x (i + p) := by
    intro p hp
    have hp0 := hpos p hp
    have hpQ := hleQ p hp
    let d := B + 1 - (a + L - 1 + p)
    apply Classical.byContradiction
    intro no
    have h := margin p d hp (by unfold d B; omega) (by
      intro k hk
      rw [show a + L - 1 + p + k = a + L - 1 + k + p by omega]
      exact Classical.byContradiction fun ne =>
        no ⟨_, by omega, by unfold d at hk; omega, ne⟩)
    unfold d B at h
    omega
  obtain ⟨s, h1, h2, h3⟩ := moving_periods_set x len (by unfold B; omega) hpos hcap hfw bad
  refine ⟨s, h1, by unfold B at h2; omega, ?_⟩
  exact fun j l u p hp ok => h3 j l u p hp (fun i i1 i2 => ok i i1 (by omega))

end General

/-! ## Section 2: Rule 30 forbidden factors and genesis sharpness (`L = 1` and `L = 2`) -/

section ForbiddenAndGenesis

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30EdgeLocation (observed)

/-- The three-symbol masked observation at column `i` of any configuration `x`. -/
def obsAt (x : Int → Bool) (i : Int) (t : Nat) : Bool × Bool :=
  (evol x t i, evol x t i || evol x t (i + 1))

/-- Symbol `1` (`(false, true)`) is never followed by symbol `0` (`(false, false)`)
in any Rule 30 evolution. -/
theorem obsAt_no_10 (x : Int → Bool) (i : Int) (t : Nat) :
    ¬ (obsAt x i t = (false, true) ∧ obsAt x i (t + 1) = (false, false)) := by
  rintro ⟨h1, h2⟩
  have c0 : evol x t i = false := congrArg Prod.fst h1
  have c1 : evol x t (i + 1) = true := by
    have hs := congrArg Prod.snd h1; simp [obsAt, c0] at hs; exact hs
  have n1 : evol x (t + 1) (i + 1) = true := by
    change rule (evol x t (i + 1 - 1)) (evol x t (i + 1)) (evol x t (i + 1 + 1)) = true
    rw [show i + 1 - 1 = i by omega, c0, c1]; simp [rule]
  have hn := congrArg Prod.snd h2
  simp [obsAt, n1] at hn

/-- Factor `121` never occurs in the masked observation of any Rule 30 evolution. -/
theorem obsAt_no_121 (x : Int → Bool) (i : Int) (t : Nat) :
    ¬ (obsAt x i t = (false, true) ∧ obsAt x i (t + 1) = (true, true) ∧
       obsAt x i (t + 2) = (false, true)) := by
  rintro ⟨h1, h2, h3⟩
  have c0 : evol x t i = false := congrArg Prod.fst h1
  have c1 : evol x t (i + 1) = true := by
    have hs := congrArg Prod.snd h1; simp [obsAt, c0] at hs; exact hs
  have n0 : evol x (t + 1) i = true := congrArg Prod.fst h2
  have n1 : evol x (t + 1) (i + 1) = true := by
    change rule (evol x t (i + 1 - 1)) (evol x t (i + 1)) (evol x t (i + 1 + 1)) = true
    rw [show i + 1 - 1 = i by omega, c0, c1]; simp [rule]
  have m1 : evol x (t + 2) (i + 1) = false := by
    change rule (evol x (t + 1) (i + 1 - 1)) (evol x (t + 1) (i + 1))
      (evol x (t + 1) (i + 1 + 1)) = false
    rw [show i + 1 - 1 = i by omega, n0, n1]; simp [rule]
  have hm0 : evol x (t + 2) i = false := congrArg Prod.fst h3
  have hms := congrArg Prod.snd h3
  simp [obsAt, hm0, m1] at hms

/-- Genesis sharpness at `a = 0, L = 1, Q = 3`: `obs[0..4] = 22022` has period `3`. -/
theorem initial_sharp : Fits observed 0 5 3 := by
  intro i _ hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide

/-- Genesis sharpness at `a = 0, L = 2, Q = 2` (answering S56's open question on `L ≥ 2`):
at width `2Q - 3 + L = 3`, every candidate `s ≤ 2 * 0 + 2` contains a window in `[s, s + 2)`
fitting period `1` or `2` (`obs[1..3] = 202`, `obs[3..5] = 222`). -/
theorem initial_sharp_L2 :
    ∀ s ≤ 2, ∃ j p, s ≤ j ∧ j < s + 2 ∧ 0 < p ∧ p ≤ 2 ∧ Fits observed j 3 p := by
  intro s hs
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · refine ⟨1, 2, by decide, by decide, by decide, by decide, fun i hi1 hi2 => ?_⟩
    have : i = 1 := by omega
    subst this; decide
  · refine ⟨1, 2, by decide, by decide, by decide, by decide, fun i hi1 hi2 => ?_⟩
    have : i = 1 := by omega
    subst this; decide
  · refine ⟨3, 1, by decide, by decide, by decide, by decide, fun i hi1 hi2 => ?_⟩
    rcases (by omega : i = 3 ∨ i = 4) with rfl | rfl <;> decide

end ForbiddenAndGenesis

/-! ## Section 3: Left-bounded configurations, logarithmic deadlines, and uniform deficit -/

section LeftBounded

open Rule30Realization (evol)
open Rule30FiniteConfigs (evol_left_edge evol_eq_false_of_lt)
open Rule30MaskedRepeatLags (MaskedWindowAgree masked_repeat_prefix_lower_bound)
open Rule30EdgeLocation (Settled observed repeat_bound of_return white_witness settled_later)
open Rule30ClockReach (depth onset boundary prefix_or_anchor)
open Rule30AgedLeftDiagonals (Recurrence Ld_recurrence)
open Rule30FiniteDiagonals (Ld)
open Rule30DrivenWindow.Carpet (History West Window)
open Rule30DrivenLogWindow (LeftmostAt)
open Rule30DrivenClockWindow (leftmost_masked_margin_log_fourteen)

private theorem obsAt_agree_to_masked {x : Int → Bool} {i : Int} {t t' n : Nat}
    (h : ∀ k < n, obsAt x i (t + k) = obsAt x i (t' + k)) :
    MaskedWindowAgree x i t t' n := by
  refine ⟨fun s hs => congrArg Prod.fst (h s hs), fun s hs => ?_⟩
  exact congrArg Prod.snd (h s (by omega))

/-- Unconditional consecutive period-rejection run for EVERY left-bounded configuration `x`
at every column `i ≥ lo` (`d₀ = (i - lo).toNat`), generalizing `observed_run_any`. -/
theorem leftmost_run_any {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i)
    {a Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    let d₀ := (i - lo).toNat
    ∃ s, a ≤ s ∧ s ≤ 2 * a + L + d₀ + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (obsAt x i) j (2 * Q - 2 + L) p := by
  intro d₀
  let B := 2 * a + 2 * L + 2 * Q + d₀ - 2
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ t, a + L - 1 ≤ t ∧ t + p ≤ B ∧ obsAt x i t ≠ obsAt x i (t + p) := by
    intro p hp1 hp2
    apply Classical.byContradiction
    intro no
    let n := B + 1 - (a + L - 1 + p)
    have hagree : ∀ k < n, obsAt x i (a + L - 1 + k) = obsAt x i (a + L - 1 + p + k) := by
      intro k hk
      rw [show a + L - 1 + p + k = a + L - 1 + k + p by omega]
      exact Classical.byContradiction fun ne =>
        no ⟨a + L - 1 + k, by omega, by dsimp [n] at hk; omega, ne⟩
    have hm := masked_repeat_prefix_lower_bound hlo hzero hcol
      (by omega : a + L - 1 < a + L - 1 + p)
      (by dsimp [n, B, d₀]; omega)
      (obsAt_agree_to_masked hagree)
    dsimp [n, B, d₀] at hm
    omega
  obtain ⟨s, h1, h2, h3⟩ := moving_periods (obsAt x i) pos len (by dsimp [B]; omega) bad
  refine ⟨s, h1, by dsimp [B] at h2; omega, ?_⟩
  exact fun j hj1 hj2 p hp1 hp2 ok => h3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))

private theorem observed_miss {j p K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ j + p) (old : S ≤ j + p) (cp : 0 < p) :
    ∃ i, j ≤ i ∧ i + p + K < 2 * (j + p) + 2 * P ∧ observed i ≠ observed (i + p) := by
  apply Classical.byContradiction
  intro no
  have rep : ∀ k < j + p + 2 * P - K, observed (j + p + k) = observed (j + k) := by
    intro k hk
    rw [show j + p + k = j + k + p by omega]
    exact Eq.symm (Classical.byContradiction fun e => no ⟨j + k, by omega, by omega, e⟩)
  have e := repeat_bound hp width cert old (by omega : j < j + p) rep
  omega

/-- Settled-strip deadline on the single seed (for any period set `P_set` capped by `Q`). -/
theorem observed_run_of_settled {a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ a + L) (old : S ≤ a + L)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s + K ≤ 2 * a + L + 2 * P ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2 * Q - 2 + L) p := by
  let B := 2 * a + 2 * L + 2 * Q + 2 * P - K - 3
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ observed i ≠ observed (i + p) := by
    intro p cp dq
    obtain ⟨i, h, g, d⟩ := observed_miss (j := a + L - 1) cert hp (by omega) (by omega) cp
    exact ⟨i, h, by unfold B; omega, d⟩
  obtain ⟨s, h, g, r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s, h, by unfold B at g; omega, ?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-- Single-seed deadline saving `87,834` ticks from `Rule30Quiet.front`. -/
theorem observed_run_front {a Q L : Nat} (old : 176968 ≤ a + L)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s + 87834 ≤ 2 * a + L ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2 * Q - 2 + L) p := by
  obtain ⟨s, h1, h2, h3⟩ := observed_run_of_settled Rule30Quiet.front (by decide)
    (by omega) old pos len
  exact ⟨s, h1, by omega, h3⟩

private theorem initial_check : ∀ j p : Fin 4, 0 < p.val → j.val + p.val < 4 →
    ∃ i : Fin 6, j.val ≤ i.val ∧ i.val + p.val < 2 * (j.val + max p.val 2) ∧
      observed i.val ≠ observed (i.val + p.val) := by
  decide +kernel

/-- Sharp single-seed deadline from genesis (`s ≤ 2a + L`). -/
theorem observed_run_any (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2 * a + L ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2 * Q - 2 + L) p := by
  let B := 2 * a + 2 * L + 2 * Q - 3
  have cert : Settled 2 1 4 := of_return (T := 2) (by decide)
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a + L - 1 ≤ i ∧ i + p ≤ B ∧ observed i ≠ observed (i + p) := by
    intro p cp dq
    by_cases early : a + L - 1 + p < 4
    · obtain ⟨i, h, g, d⟩ := initial_check ⟨a + L - 1, by omega⟩ ⟨p, by omega⟩ cp early
      change i.val + p < 2 * (a + L - 1 + max p 2) at g
      exact ⟨i.val, h, by unfold B; omega, d⟩
    obtain ⟨i, h, g, d⟩ := observed_miss (j := a + L - 1) cert (by decide) (by omega) (by omega) cp
    exact ⟨i, h, by unfold B; omega, d⟩
  obtain ⟨s, h, g, r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s, h, by unfold B at g; omega, ?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

private theorem log_room (a : Nat) (h20 : 2 ^ 20 ≤ a) : 14 * a.log2 + 87558 ≤ a := by
  have ha1 : 2 ^ a.log2 ≤ a :=
    Nat.log2_self_le (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 20) h20))
  have hlog20 : 20 ≤ a.log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 20) h20))).2 h20
  have hpow_lin : ∀ m : Nat, 20 ≤ m → 14 * m ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h19 : m = 19
      · subst h19; decide
      · have hprev := ih (by omega)
        rcases m with _ | m
        · omega
        · simp only [Nat.add_sub_cancel, Nat.pow_succ] at hprev ⊢; omega
  have h14 := hpow_lin a.log2 hlog20
  have hhalf : 2 * 2 ^ (a.log2 - 1) = 2 ^ a.log2 := by
    rcases h : a.log2 with _ | k
    · omega
    · simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega
  omega

/-- Explicit logarithmic `-14 ⌊log₂(a + L - 1)⌋` deadline for every driven left-bounded west
`West h` (with leftmost black cell at `-d₀`), via `Rule30DrivenClockWindow`. -/
theorem leftmost_run_log {h : History} (west : West h)
    {d₀ : Nat} (edge : LeftmostAt h 0 (-(d₀ : Int)))
    {a Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L)
    (large : 2 ^ (2 * Q + 18) ≤ a + L - 1) :
    let obs := fun t => (h t 0, h t 0 || h t 1)
    ∃ s, a ≤ s ∧
      s + 14 * (a + L - 1).log2 + 87558 ≤ 2 * a + L + 26 * Q + 2 * (Q * 4 ^ Q) + d₀ + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits obs j (2 * Q - 2 + L) p := by
  intro obs
  let u := a + L - 1
  have h20 : 2 ^ 20 ≤ u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
  have hlr := log_room u h20
  let B := 2 * u + 28 * Q + 2 * (Q * 4 ^ Q) + d₀ - (14 * u.log2 + 87558)
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, u ≤ i ∧ i + p ≤ B ∧ obs i ≠ obs (i + p) := by
    intro p hp1 hp2
    have hlp : 2 ^ (2 * p + 18) ≤ u :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
    have h4 : 4 ^ p ≤ 4 ^ Q := Nat.pow_le_pow_right (by decide) hp2
    have hp4 : p * 4 ^ p ≤ Q * 4 ^ Q := Nat.mul_le_mul hp2 h4
    apply Classical.byContradiction
    intro no
    have centre : Window h 0 u (B + 1) p := fun t ht1 ht2 =>
      (Classical.byContradiction fun ne =>
        no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.fst e)⟩).symm
    have mask : ∀ t, u ≤ t → t + p < B + 1 → (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1) :=
      fun t ht1 ht2 =>
        (Classical.byContradiction fun ne =>
          no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.snd e)⟩).symm
    have bound := leftmost_masked_margin_log_fourteen west edge hp1 hlp centre mask
    dsimp [B] at bound
    omega
  obtain ⟨s, h1, h2, h3⟩ := moving_periods obs pos len (by dsimp [B, u] at hlr ⊢; omega) bad
  refine ⟨s, h1, by dsimp [B, u] at h2 hlr ⊢; omega, ?_⟩
  exact fun j hj1 hj2 p hp1 hp2 ok => h3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))

/-- Single-seed logarithmic `-14 ⌊log₂(a + L - 1)⌋` deadline. -/
theorem observed_run_log {a Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L)
    (large : 2 ^ (2 * Q + 18) ≤ a + L - 1) :
    ∃ s, a ≤ s ∧
      s + 14 * (a + L - 1).log2 + 87558 ≤ 2 * a + L + 26 * Q + 2 * (Q * 4 ^ Q) + 1 ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2 * Q - 2 + L) p := by
  have west : West Rule30Jen.cell := fun _ _ _ => rfl
  have edge : LeftmostAt Rule30Jen.cell 0 (-((0 : Nat) : Int)) :=
    ⟨rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩
  obtain ⟨s, h1, h2, h3⟩ := leftmost_run_log west edge pos len large
  exact ⟨s, h1, by omega, h3⟩

/-! ### Constructive explicit uniform-in-`Q` repeat deficit (every left-bounded configuration) -/

/-- Explicit constructive age threshold guaranteeing a repeat deficit of `D` across ALL lags
simultaneously for every left-bounded configuration. -/
def explicitAge (D : Nat) : Nat :=
  let m := D / 28 + 1
  let B := 2 ^ (4 + m)
  let H := depth m + 2 * B + 3
  let E := max (2 * H + 20) ((depth m + 26 * H + 2 * (H * 4 ^ H)) / 14 + 1)
  max (onset B + (2 * B + 6) * B) (H + 2 ^ E)

private theorem last_black_at (f : Int → Bool) (a : Int) (d : Nat)
    (h : f (a - d) = true) (ha : f a = false) :
    ∃ g : Int, a - d ≤ g ∧ g < a ∧ f g = true ∧ ∀ k, g < k → k ≤ a → f k = false := by
  induction d with
  | zero => simp_all
  | succ d ih =>
    by_cases z : ∃ e : Nat, e ≤ d ∧ f (a - e) = true
    · clear ih
      obtain ⟨e, he, hf⟩ := z
      induction e using Nat.strongRecOn with
      | ind e ih =>
        by_cases y : ∃ e' < e, f (a - e') = true
        · obtain ⟨e', l, hf'⟩ := y; exact ih e' l (by omega) hf'
        · refine ⟨a - e, by omega, ?_, hf, fun k h1 h2 => ?_⟩
          · by_cases e0 : e = 0
            · subst e0; simp_all
            · omega
          · by_cases q : f k = true
            · exact absurd ⟨(a - k).toNat, by omega, by
                rw [show a - ((a - k).toNat : Int) = k by omega]; exact q⟩ y
            · simpa using q
    · refine ⟨a - (d + 1 : Nat), by omega, by omega, h, fun k h1 h2 => ?_⟩
      by_cases q : f k = true
      · exact absurd ⟨(a - k).toNat, by omega, by
          rw [show a - ((a - k).toNat : Int) = k by omega]; exact q⟩ z
      · simpa using q

private theorem black_witness_in_band {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (m s : Nat)
    (hs : onset (2 ^ (4 + m)) + (2 * 2 ^ (4 + m) + 6) * 2 ^ (4 + m) ≤ s) :
    ∃ j, depth m ≤ j ∧ j < depth m + 2 * 2 ^ (4 + m) + 3 ∧
      evol x s (lo - s + j) = true := by
  let b := Rule30FiniteDiagonals.Ld x lo
  let B := 2 ^ (4 + m)
  have hB : 0 < B := Nat.two_pow_pos _
  have law : Recurrence b := Ld_recurrence hzero
  have root : b 0 0 = true := by simpa [b, Rule30FiniteDiagonals.Ld, evol] using hlo
  have ladder := boundary law root m
  have hstep : onset B + (2 * B + 1) * B + B ≤ s := by
    have hmul : (2 * B + 1) * B + B = (2 * B + 2) * B := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    have hle : (2 * B + 2) * B ≤ (2 * B + 6) * B := Nat.mul_le_mul_right B (by omega)
    change onset B + (2 * B + 6) * B ≤ s at hs
    omega
  rcases prefix_or_anchor law root (by unfold depth; omega) hB ladder (2 * B + 1) with
    hpref | ⟨w, hw1, hw2, _, hblk⟩
  · apply Classical.byContradiction
    intro no
    have hwhite : ∀ j, depth m ≤ j → j < depth m + 2 * B → evol x s (lo - s + j) = false := by
      intro j hj1 hj2
      cases hv : evol x s (lo - s + j) with
      | false => rfl
      | true => exact absurd ⟨j, hj1, by omega, hv⟩ no
    have hedge : evol x s (lo - s) = true := by simpa using evol_left_edge hlo hzero s
    let a : Int := lo - s + (depth m + 2 * B - 1 : Nat)
    obtain ⟨g, hg1, hg2, hgT, hgW⟩ :=
      last_black_at (evol x s) a (depth m + 2 * B - 1)
        (by
          dsimp [a]
          have hsub : lo - ↑s + ↑(depth m + 2 * B - 1) - ↑(depth m + 2 * B - 1) = lo - ↑s := by
            omega
          rwa [hsub])
        (by dsimp [a]; exact hwhite (depth m + 2 * B - 1) (by omega) (by omega))
    have hg_lt : g < lo - s + depth m := by
      apply Int.lt_of_not_ge; intro hge
      have hidx : (g - (lo - s)).toNat < depth m + 2 * B := by dsimp [a] at hg2; omega
      have hw := hwhite (g - (lo - s)).toNat (by omega) hidx
      rw [show lo - ↑s + ↑((g - (lo - ↑s)).toNat) = g by omega, hgT] at hw
      contradiction
    have hB3 := Rule30SettledRepeats.lemma_B3_sharp x lo s B
      (g - (lo - s)) (depth m + 2 * B - 1) (depth m + 2 * B - 1) hB (by omega)
      (by omega) (Int.le_refl _) (fun k hk => by
        unfold Rule30ClockNearSquares.D
        by_cases kn : k < 0
        · rw [evol_eq_false_of_lt hzero s _ (by omega),
              evol_eq_false_of_lt hzero (s - B) _ (by omega)]
        · have hk_le : k.toNat ≤ depth m + (2 * B + 1) := by omega
          have hp := hpref k.toNat hk_le (s - B) (by dsimp [B] at hstep ⊢; omega)
          rw [show s - B + B = s by omega] at hp
          simpa [b, Rule30FiniteDiagonals.Ld, Int.toNat_of_nonneg (Int.not_lt.mp kn)] using hp.symm)
      (by unfold Rule30ClockNearSquares.D; rw [show lo - ↑s + (g - (lo - ↑s)) = g by omega]; exact hgT)
      (fun k hk1 hk2 => by
        unfold Rule30ClockNearSquares.D
        exact hgW (lo - s + k) (by omega) (by dsimp [a]; omega))
    omega
  · have hage : onset B + (w - depth m + 4) * B ≤ s := by
      have hle : (w - depth m + 4) * B ≤ (2 * B + 6) * B := Nat.mul_le_mul_right B (by omega)
      change onset B + (2 * B + 6) * B ≤ s at hs
      omega
    have hb := hblk s hage
    exact ⟨w + 2, by omega, by omega, by simpa [b, Rule30FiniteDiagonals.Ld] using hb⟩

/-- Constructive, explicit uniform-in-lag repeat deficit for EVERY left-bounded
configuration `x` at every column `i ≥ lo` (`d₀ = (i - lo).toNat`): once `s ≥ explicitAge D`,
every earlier repeat `u < s` of `obsAt x i` loses at least `D` ticks (`n + D ≤ s + d₀`).
Requires zero compactness and zero `Rule30Orbit.Returns` import. -/
theorem leftmost_repeat_deficit_explicit {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i)
    (D : Nat) {u s n : Nat} (hs : explicitAge D ≤ s) (hu : u < s)
    (eq : ∀ k < n, obsAt x i (u + k) = obsAt x i (s + k)) :
    n + D ≤ s + (i - lo).toNat := by
  let d₀ := (i - lo).toNat
  let m := D / 28 + 1
  let B := 2 ^ (4 + m)
  let H := depth m + 2 * B + 3
  let E := max (2 * H + 20) ((depth m + 26 * H + 2 * (H * 4 ^ H)) / 14 + 1)
  have hDm : D ≤ depth m := by
    unfold depth; dsimp [m]; omega
  have hs1 : onset B + (2 * B + 6) * B ≤ s :=
    Nat.le_trans (Nat.le_max_left _ _) hs
  have hs2 : H + 2 ^ E ≤ s :=
    Nat.le_trans (Nat.le_max_right _ _) hs
  let h := s - u
  by_cases hsmall : h ≤ H
  · -- Small lag `1 ≤ h ≤ H`: apply `Rule30DrivenClockWindow.leftmost_masked_margin_log_fourteen`
    have huE : 2 ^ E ≤ u := by dsimp [h] at hsmall; omega
    have hu_large : 2 ^ (2 * h + 18) ≤ u :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)) huE
    have hlogE : E ≤ u.log2 :=
      (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos E) huE))).2 huE
    let f : History := fun t q => evol x t (q + i)
    have hfW : West f := fun t q _ => by
      dsimp [f]
      change Rule30Jen.rule (evol x t (q + i - 1)) (evol x t (q + i)) (evol x t (q + i + 1)) =
        Rule30Jen.rule (evol x t (q - 1 + i)) (evol x t (q + i)) (evol x t (q + 1 + i))
      rw [show q - 1 + i = q + i - 1 by omega, show q + 1 + i = q + i + 1 by omega]
    have hfEdge : LeftmostAt f 0 (-(d₀ : Int)) := by
      refine ⟨?_, ?_⟩
      · dsimp [f, d₀]; rw [show -((i - lo).toNat : Int) + i = lo by omega]; exact hlo
      · intro q hq; dsimp [f, d₀]; exact hzero (q + i) (by omega)
    have hcentre : Window f 0 u (u + n + h) h := fun t ht1 ht2 => by
      dsimp [f]; rw [Int.zero_add]
      have hk : t - u < n := by omega
      have e := congrArg Prod.fst (eq (t - u) hk)
      rw [show u + (t - u) = t by omega, show s + (t - u) = t + h by dsimp [h]; omega] at e
      exact e.symm
    have hmask : ∀ t, u ≤ t → t + h < u + n + h →
        (f (t + h) 0 || f (t + h) 1) = (f t 0 || f t 1) := fun t ht1 ht2 => by
      dsimp [f]; rw [Int.zero_add, Int.add_comm 1 i]
      have hk : t - u < n := by omega
      have e := congrArg Prod.snd (eq (t - u) hk)
      rw [show u + (t - u) = t by omega, show s + (t - u) = t + h by dsimp [h]; omega] at e
      exact e.symm
    have hbound := leftmost_masked_margin_log_fourteen hfW hfEdge (by dsimp [h]; omega)
      hu_large hcentre hmask
    have h4 : 4 ^ h ≤ 4 ^ H := Nat.pow_le_pow_right (by decide) hsmall
    have hh4 : h * 4 ^ h ≤ H * 4 ^ H := Nat.mul_le_mul hsmall h4
    have hE14 : depth m + 26 * H + 2 * (H * 4 ^ H) ≤ 14 * E := by dsimp [E]; omega
    dsimp [h, d₀] at hbound hsmall hh4 ⊢
    omega
  · -- Large lag `H < s - u`: black witness in `[depth m, H)` lies strictly outside `u`'s light cone
    obtain ⟨j, hj1, hj2, hblk⟩ := black_witness_in_band hlo hzero m s hs1
    let p : Int := lo - s + j
    have hp_le : p ≤ i := by dsimp [p]; omega
    have hwhite_u : evol x u p = false :=
      evol_eq_false_of_lt hzero u p (by dsimp [p, h, H] at hsmall hj2 ⊢; omega)
    have hne : evol x u p ≠ evol x s p := by rw [hwhite_u, hblk]; decide
    apply Nat.le_of_not_gt
    intro hbig
    have hmd : (i - p).toNat < n := by dsimp [p, d₀] at hbig ⊢; omega
    have hdet := (Rule30FiniteMaskedJen.determine x (i := i) (t₁ := u) (t₂ := s) (i - p).toNat
      (fun k hk => congrArg Prod.fst (eq k (by omega)))
      (fun k hk => congrArg Prod.snd (eq k (by omega)))
      (i - p).toNat 0 (by omega)).1
    rw [Nat.add_zero, Nat.add_zero, show i - ↑((i - p).toNat) = p by omega] at hdet
    exact hne hdet

/-- Constructive explicit uniform-in-`Q` consecutive period rejection for EVERY left-bounded
configuration `x` at every column `i ≥ lo`: once `a + L ≥ explicitAge (D + 1) + D + 1`,
the saving `s + D ≤ 2a + L + d₀` holds simultaneously for ALL `Q ≥ 2` and `L ≥ 1`. -/
theorem leftmost_run_uniform_explicit {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i)
    (D : Nat) {a Q L : Nat} (late : explicitAge (D + 1) + D + 1 ≤ a + L)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s + D ≤ 2 * a + L + (i - lo).toNat ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (obsAt x i) j (2 * Q - 2 + L) p := by
  let d₀ := (i - lo).toNat
  let B := 2 * a + 2 * L + 2 * Q + d₀ - D - 3
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ t, a + L - 1 ≤ t ∧ t + p ≤ B ∧ obsAt x i t ≠ obsAt x i (t + p) := by
    intro p hp1 hp2
    apply Classical.byContradiction
    intro no
    let n := B + 1 - (a + L - 1 + p)
    have hdef := leftmost_repeat_deficit_explicit hlo hzero hcol (D + 1)
      (u := a + L - 1) (s := a + L - 1 + p) (n := n)
      (by omega) (by omega) (fun k hk => by
        rw [show a + L - 1 + p + k = a + L - 1 + k + p by omega]
        exact Classical.byContradiction fun ne =>
          no ⟨a + L - 1 + k, by omega, by dsimp [n] at hk; omega, ne⟩)
    dsimp [n, B, d₀] at hdef
    omega
  obtain ⟨s, h1, h2, h3⟩ := moving_periods (obsAt x i) pos len (by dsimp [B]; omega) bad
  refine ⟨s, h1, by dsimp [B, d₀] at h2 ⊢; omega, ?_⟩
  exact fun j hj1 hj2 p hp1 hp2 ok => h3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))

/-- Single-seed constructive explicit uniform-in-`Q` deadline (`d₀ = 0`). -/
theorem observed_run_uniform_explicit (D : Nat) {a Q L : Nat}
    (late : explicitAge (D + 1) + D + 1 ≤ a + L) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s + D ≤ 2 * a + L ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2 * Q - 2 + L) p := by
  have h := leftmost_run_uniform_explicit (x := Rule30Realization.seed) (lo := 0) (i := 0)
    (by decide) (fun j hj => by simp [Rule30Realization.seed, show j ≠ 0 by omega])
    (Int.le_refl 0) D late pos len
  have hobs : obsAt Rule30Realization.seed 0 = observed := by
    funext t
    simp only [obsAt, observed, Rule30EdgeLocation.mask, Rule30Realization.evol_seed]
  rw [hobs] at h
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, by omega, h3⟩

end LeftBounded

/-! ## Section 4: Eastern-only projection for every periodic centre pattern -/

section EasternCycle

open Rule30Realization (evol)
open Rule30EdgeLocation (Settled white_witness settled_later)
open Rule30DrivenWindow.Carpet (History West Window)
open Rule30DrivenLogWindow (LeftmostAt)
open Rule30DrivenClockWindow (leftmost_masked_margin_log_fourteen)

/-- Cycle-`k` eastern readout at column `i + 1` masked by white centre dates on a
period-`r` cycle: depends ONLY on `evol x (T + r * k + j) (i + 1)` at those residues `j`
where column `i` is white (`false`). -/
def eastCycle (x : Int → Bool) (i : Int) (T r k : Nat) (j : Fin r) : Bool :=
  if evol x (T + r * k + j.val) i then false else evol x (T + r * k + j.val) (i + 1)

private theorem eastCycle_ne_of_obsAt_ne {x : Int → Bool} {i : Int} {T r k p : Nat}
    {j : Fin r} (hc : evol x (T + r * k + j.val) i = evol x (T + r * (k + p) + j.val) i)
    (hne : obsAt x i (T + r * k + j.val) ≠ obsAt x i (T + r * (k + p) + j.val)) :
    eastCycle x i T r k ≠ eastCycle x i T r (k + p) := by
  intro eq
  have hj := congrFun eq j
  unfold eastCycle at hj
  apply hne
  unfold obsAt
  cases h0 : evol x (T + r * k + j.val) i with
  | true =>
    have h0' : evol x (T + r * (k + p) + j.val) i = true := hc.symm.trans h0
    simp [h0']
  | false =>
    have h0' : evol x (T + r * (k + p) + j.val) i = false := hc.symm.trans h0
    simp [h0, h0'] at hj ⊢
    exact hj

/-- Eastern-only consecutive period rejection on ANY period-`r` centre pattern (`pat`)
for EVERY left-bounded configuration `x` at column `i ≥ lo`, with explicit logarithmic
`-14 ⌊log₂ u⌋` saving. Covers `001`, `0011`, `0101`, `0110`, `0001`, `0111`, and every
other periodic centre pattern simultaneously. -/
theorem eastern_cycle_run_log {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i)
    {T r a Q L : Nat} (stride : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (large : 2 ^ (2 * (r * Q) + 18) ≤ T + r * (a + L - 1))
    (pat : Nat → Bool) (hpat : ∀ t, pat (t + r) = pat t)
    (run : ∀ t, T + r * (a + L - 1) ≤ t →
      t + 14 * (T + r * (a + L - 1)).log2 + 87558 ≤
        2 * (T + r * (a + L - 1)) + 28 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) +
          (i - lo).toNat + r →
      evol x t i = pat t) :
    let u := T + r * (a + L - 1)
    ∃ s, a ≤ s ∧
      T + r * (s + L - 1) + 14 * u.log2 + 87558 ≤
        2 * u + 26 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) + (i - lo).toNat + 2 * r ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (eastCycle x i T r) j (2 * Q - 2 + L) p := by
  intro u
  let d₀ := (i - lo).toNat
  have h20 : 2 ^ 20 ≤ u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
      have : 2 ≤ r * Q := by
        have := Nat.mul_le_mul stride pos; omega
      omega)) large
  have hlr := log_room u h20
  have hpat_mul : ∀ m t, pat (t + r * m) = pat t := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih => intro t; rw [Nat.mul_succ, ← Nat.add_assoc, hpat, ih]
  let B_phys := 2 * u + 28 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) + d₀ - (14 * u.log2 + 87558)
  let B := (B_phys - T) / r
  have hB_phys_ge : u + 2 * (r * Q) ≤ B_phys := by
    dsimp [B_phys]
    have h4 : 1 ≤ 4 ^ (r * Q) := Nat.one_le_pow _ 4 (by decide)
    omega
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ k, a + L - 1 ≤ k ∧ k + p ≤ B ∧ eastCycle x i T r k ≠ eastCycle x i T r (k + p) := by
    intro p hp1 hp2
    have hrp_le : r * p ≤ r * Q := Nat.mul_le_mul_left r hp2
    have hrp_pos : 0 < r * p := Nat.mul_pos stride hp1
    have hlp : 2 ^ (2 * (r * p) + 18) ≤ u :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
    have h4 : 4 ^ (r * p) ≤ 4 ^ (r * Q) := Nat.pow_le_pow_right (by decide) hrp_le
    have hp4 : (r * p) * 4 ^ (r * p) ≤ (r * Q) * 4 ^ (r * Q) := Nat.mul_le_mul hrp_le h4
    let f : History := fun t q => evol x t (q + i)
    have hfW : West f := fun t q _ => by
      dsimp [f]
      change Rule30Jen.rule (evol x t (q + i - 1)) (evol x t (q + i)) (evol x t (q + i + 1)) =
        Rule30Jen.rule (evol x t (q - 1 + i)) (evol x t (q + i)) (evol x t (q + 1 + i))
      rw [show q - 1 + i = q + i - 1 by omega, show q + 1 + i = q + i + 1 by omega]
    have hfEdge : LeftmostAt f 0 (-(d₀ : Int)) := by
      refine ⟨?_, ?_⟩
      · dsimp [f, d₀]; rw [show -((i - lo).toNat : Int) + i = lo by omega]; exact hlo
      · intro q hq; dsimp [f, d₀]; exact hzero (q + i) (by omega)
    have hex : ∃ t, u ≤ t ∧ t + r * p ≤ B_phys ∧ obsAt x i t ≠ obsAt x i (t + r * p) := by
      apply Classical.byContradiction
      intro no
      have hcen : Window f 0 u (B_phys + 1) (r * p) := fun t ht1 ht2 => by
        dsimp [f]; rw [Int.zero_add]
        exact (Classical.byContradiction fun ne =>
          no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.fst e)⟩).symm
      have hmsk : ∀ t, u ≤ t → t + r * p < B_phys + 1 →
          (f (t + r * p) 0 || f (t + r * p) 1) = (f t 0 || f t 1) := fun t ht1 ht2 => by
        dsimp [f]; rw [Int.zero_add, Int.add_comm 1 i]
        exact (Classical.byContradiction fun ne =>
          no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.snd e)⟩).symm
      have bound := leftmost_masked_margin_log_fourteen hfW hfEdge hrp_pos hlp hcen hmsk
      dsimp [B_phys] at bound
      omega
    obtain ⟨t, ht1, ht2, hne⟩ := hex
    let k := (t - T) / r
    let rem := (t - T) % r
    have ht_eq : t = T + r * k + rem := by
      have hdiv := Nat.div_add_mod (t - T) r
      dsimp [k, rem]; dsimp [u] at ht1; omega
    have hrem_lt : rem < r := Nat.mod_lt (t - T) stride
    have hk_lo : a + L - 1 ≤ k := by
      dsimp [k]
      exact (Nat.le_div_iff_mul_le stride).mpr (by rw [Nat.mul_comm]; dsimp [u] at ht1; omega)
    have hk_hi : k + p ≤ B := by
      dsimp [B]
      apply (Nat.le_div_iff_mul_le stride).mpr
      rw [Nat.mul_comm, Nat.mul_add]
      dsimp [u] at ht1; omega
    have hc_eq : evol x (T + r * k + rem) i = evol x (T + r * (k + p) + rem) i := by
      have h1 := run (T + r * k + rem) (by dsimp [u] at ht1 ⊢; omega)
        (by dsimp [B_phys, d₀, u] at ht2 ⊢; omega)
      have h2 := run (T + r * (k + p) + rem) (by rw [Nat.mul_add]; dsimp [u] at ht1 ⊢; omega)
        (by rw [Nat.mul_add]; dsimp [B_phys, d₀, u] at ht2 ⊢; omega)
      rw [h1, h2, Nat.mul_add, show T + (r * k + r * p) + rem = (T + r * k + rem) + r * p by omega,
          hpat_mul]
    have hne' : obsAt x i (T + r * k + rem) ≠ obsAt x i (T + r * (k + p) + rem) := by
      rwa [← ht_eq, show T + r * (k + p) + rem = t + r * p by rw [Nat.mul_add]; omega]
    exact ⟨k, hk_lo, hk_hi, eastCycle_ne_of_obsAt_ne (j := ⟨rem, hrem_lt⟩) hc_eq hne'⟩
  have hroom : a + L + 2 * Q ≤ B + 3 := by
    suffices a + L + 2 * Q - 3 ≤ B by omega
    dsimp [B]
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_add]
    have h2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
    have h3 : r * 3 = 3 * r := Nat.mul_comm r 3
    have haL : r * (a + L) = r * (a + L - 1) + r := by
      rw [← Nat.mul_succ]; congr 1; omega
    dsimp [u] at hB_phys_ge ⊢
    omega
  obtain ⟨s, hs1, hs2, hs3⟩ := moving_periods (eastCycle x i T r) pos len hroom bad
  have hmul := Nat.mul_le_mul_left r hs2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
  have hrB : r * B ≤ B_phys - T := by
    dsimp [B]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hTB : T ≤ B_phys := by dsimp [u] at hB_phys_ge; omega
  have hr2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
  have hrL : r * (s + L - 1) + r = r * s + r * L := by
    rw [← Nat.mul_succ, show (s + L - 1).succ = s + L by omega, Nat.mul_add]
  have hr3 : r * 3 = 3 * r := Nat.mul_comm r 3
  refine ⟨s, hs1, ?_, fun j hj1 hj2 p hp1 hp2 ok =>
    hs3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))⟩
  dsimp [B_phys, d₀] at hrB hTB ⊢
  omega

/-- Constructive explicit uniform-in-`Q` eastern-only rejection for ANY period-`r` centre
pattern on EVERY left-bounded configuration `x` at column `i ≥ lo`. -/
theorem eastern_cycle_run_uniform_explicit {x : Int → Bool} {lo i : Int}
    (hlo : x lo = true) (hzero : ∀ j < lo, x j = false) (hcol : lo ≤ i)
    (D : Nat) {T r a Q L : Nat} (stride : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (late : explicitAge (D + 1) + D + 1 ≤ T + r * (a + L - 1))
    (pat : Nat → Bool) (hpat : ∀ t, pat (t + r) = pat t)
    (run : ∀ t, T + r * (a + L - 1) ≤ t →
      t + D + 1 ≤ 2 * (T + r * (a + L - 1) + r * Q) + (i - lo).toNat + r →
      evol x t i = pat t) :
    let u := T + r * (a + L - 1)
    ∃ s, a ≤ s ∧ T + r * (s + L - 1) + D + 1 ≤ 2 * u + (i - lo).toNat + 3 * r ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (eastCycle x i T r) j (2 * Q - 2 + L) p := by
  intro u
  let d₀ := (i - lo).toNat
  have hpat_mul : ∀ m t, pat (t + r * m) = pat t := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih => intro t; rw [Nat.mul_succ, ← Nat.add_assoc, hpat, ih]
  let B_phys := 2 * (u + r * Q) + d₀ - D - 1
  let B := (B_phys - T) / r
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ k, a + L - 1 ≤ k ∧ k + p ≤ B ∧ eastCycle x i T r k ≠ eastCycle x i T r (k + p) := by
    intro p hp1 hp2
    have hrp_le : r * p ≤ r * Q := Nat.mul_le_mul_left r hp2
    have hrp_pos : 0 < r * p := Nat.mul_pos stride hp1
    have hage : D + 2 ≤ u := by
      have h1 : 1 ≤ explicitAge (D + 1) := by
        unfold explicitAge
        exact Nat.le_trans (by decide : 1 ≤ 176679)
          (Nat.le_trans (by unfold Rule30ClockReach.onset; omega) (Nat.le_max_left _ _))
      dsimp [u]; omega
    have hex : ∃ t, u ≤ t ∧ t + r * p ≤ B_phys ∧ obsAt x i t ≠ obsAt x i (t + r * p) := by
      apply Classical.byContradiction
      intro no
      let n := B_phys + 1 - (u + r * p)
      have hdef := leftmost_repeat_deficit_explicit hlo hzero hcol (D + 1)
        (u := u) (s := u + r * p) (n := n) (by dsimp [u]; omega) (by omega) (fun k hk => by
          rw [show u + r * p + k = u + k + r * p by omega]
          exact Classical.byContradiction fun ne =>
            no ⟨u + k, by omega, by dsimp [n] at hk; omega, ne⟩)
      have hbig : D + 2 ≤ 2 * (u + r * Q) + d₀ := by omega
      dsimp [n, B_phys, d₀] at hdef hbig
      omega
    obtain ⟨t, ht1, ht2, hne⟩ := hex
    let k := (t - T) / r
    let rem := (t - T) % r
    have ht_eq : t = T + r * k + rem := by
      have hdiv := Nat.div_add_mod (t - T) r
      dsimp [k, rem]; dsimp [u] at ht1; omega
    have hrem_lt : rem < r := Nat.mod_lt (t - T) stride
    have hk_lo : a + L - 1 ≤ k := by
      dsimp [k]
      exact (Nat.le_div_iff_mul_le stride).mpr (by rw [Nat.mul_comm]; dsimp [u] at ht1; omega)
    have hk_hi : k + p ≤ B := by
      dsimp [B]
      apply (Nat.le_div_iff_mul_le stride).mpr
      rw [Nat.mul_comm, Nat.mul_add]
      dsimp [u] at ht1; omega
    have hc_eq : evol x (T + r * k + rem) i = evol x (T + r * (k + p) + rem) i := by
      have h1 := run (T + r * k + rem) (by dsimp [u] at ht1 ⊢; omega)
        (by dsimp [B_phys, d₀, u] at ht2 ⊢; omega)
      have h2 := run (T + r * (k + p) + rem) (by rw [Nat.mul_add]; dsimp [u] at ht1 ⊢; omega)
        (by rw [Nat.mul_add]; dsimp [B_phys, d₀, u] at ht2 ⊢; omega)
      rw [h1, h2, Nat.mul_add, show T + (r * k + r * p) + rem = (T + r * k + rem) + r * p by omega,
          hpat_mul]
    have hne' : obsAt x i (T + r * k + rem) ≠ obsAt x i (T + r * (k + p) + rem) := by
      rwa [← ht_eq, show T + r * (k + p) + rem = t + r * p by rw [Nat.mul_add]; omega]
    exact ⟨k, hk_lo, hk_hi, eastCycle_ne_of_obsAt_ne (j := ⟨rem, hrem_lt⟩) hc_eq hne'⟩
  have hage_u : D + 2 ≤ u := by
    have h1 : 1 ≤ explicitAge (D + 1) := by
      unfold explicitAge
      exact Nat.le_trans (by decide : 1 ≤ 176679)
        (Nat.le_trans (by unfold Rule30ClockReach.onset; omega) (Nat.le_max_left _ _))
    dsimp [u]; omega
  have hroom : a + L + 2 * Q ≤ B + 3 := by
    suffices a + L + 2 * Q - 3 ≤ B by omega
    dsimp [B]
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_add]
    have h2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
    have h3 : r * 3 = 3 * r := Nat.mul_comm r 3
    have haL : r * (a + L) = r * (a + L - 1) + r := by
      rw [← Nat.mul_succ]; congr 1; omega
    dsimp [B_phys, u] at *
    omega
  obtain ⟨s, hs1, hs2, hs3⟩ := moving_periods (eastCycle x i T r) pos len hroom bad
  have hmul := Nat.mul_le_mul_left r hs2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
  have hrB : r * B ≤ B_phys - T := by
    dsimp [B]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hTB : T ≤ B_phys := by dsimp [B_phys, u] at hage_u ⊢; omega
  have hr2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
  have hrL : r * (s + L - 1) + r = r * s + r * L := by
    rw [← Nat.mul_succ, show (s + L - 1).succ = s + L by omega, Nat.mul_add]
  have hr3 : r * 3 = 3 * r := Nat.mul_comm r 3
  refine ⟨s, hs1, ?_, fun j hj1 hj2 p hp1 hp2 ok =>
    hs3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))⟩
  dsimp [B_phys, d₀] at hrB hTB ⊢
  omega

/-- Single-bit specialization when the centre has a single white date per cycle
(`01^(r-1)`, e.g. `0111` at `r = 4`), with explicit logarithmic `-14 ⌊log₂ u⌋` saving. -/
theorem eastern_run_log {T r a Q L : Nat} (stride : 0 < r) (pos : 2 ≤ Q) (len : 0 < L)
    (large : 2 ^ (2 * (r * Q) + 18) ≤ T + r * (a + L - 1))
    (run : ∀ t, T + r * (a + L - 1) ≤ t →
      t + 14 * (T + r * (a + L - 1)).log2 + 87558 ≤
        2 * (T + r * (a + L - 1)) + 28 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) →
      (Rule30Jen.cell t 0 = false ↔ ∃ k : Nat, t = T + r * k)) :
    let u := T + r * (a + L - 1)
    ∃ s, a ≤ s ∧
      T + r * (s + L - 1) + 14 * u.log2 + 87558 ≤
        2 * u + 26 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) + 2 * r ∧
      ∀ j, s ≤ j → j < s + L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => Rule30Jen.cell (T + r * k) 1) j (2 * Q - 2 + L) p := by
  intro u
  have h20 : 2 ^ 20 ≤ u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
      have := Nat.mul_le_mul stride pos; omega)) large
  have hlr := log_room u h20
  let B_phys := 2 * u + 28 * (r * Q) + 2 * (r * Q * 4 ^ (r * Q)) - (14 * u.log2 + 87558)
  let B := (B_phys - T) / r
  have hB_phys_ge : u + 2 * (r * Q) ≤ B_phys := by
    dsimp [B_phys]
    have h4 : 1 ≤ 4 ^ (r * Q) := Nat.one_le_pow _ 4 (by decide)
    omega
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ k, a + L - 1 ≤ k ∧ k + p ≤ B ∧
        Rule30Jen.cell (T + r * k) 1 ≠ Rule30Jen.cell (T + r * (k + p)) 1 := by
    intro p hp1 hp2
    have hrp_le : r * p ≤ r * Q := Nat.mul_le_mul_left r hp2
    have hrp_pos : 0 < r * p := Nat.mul_pos stride hp1
    have hlp : 2 ^ (2 * (r * p) + 18) ≤ u :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
    have h4 : 4 ^ (r * p) ≤ 4 ^ (r * Q) := Nat.pow_le_pow_right (by decide) hrp_le
    have hp4 : (r * p) * 4 ^ (r * p) ≤ (r * Q) * 4 ^ (r * Q) := Nat.mul_le_mul hrp_le h4
    have hex : ∃ t, u ≤ t ∧ t + r * p ≤ B_phys ∧
        Rule30EdgeLocation.observed t ≠ Rule30EdgeLocation.observed (t + r * p) := by
      apply Classical.byContradiction
      intro no
      have hcen : Window Rule30Jen.cell 0 u (B_phys + 1) (r * p) := fun t ht1 ht2 =>
        (Classical.byContradiction fun ne =>
          no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.fst e)⟩).symm
      have hmsk : ∀ t, u ≤ t → t + r * p < B_phys + 1 →
          (Rule30Jen.cell (t + r * p) 0 || Rule30Jen.cell (t + r * p) 1) =
            (Rule30Jen.cell t 0 || Rule30Jen.cell t 1) := fun t ht1 ht2 =>
        (Classical.byContradiction fun ne =>
          no ⟨t, ht1, by omega, fun e => ne (congrArg Prod.snd e)⟩).symm
      have bound := Rule30DrivenClockWindow.free_masked_margin_log_fourteen hrp_pos hlp hcen hmsk
      dsimp [B_phys] at bound
      omega
    obtain ⟨t, ht1, ht2, hne⟩ := hex
    have hsame : Rule30Jen.cell t 0 = Rule30Jen.cell (t + r * p) 0 := by
      have hiff : Rule30Jen.cell t 0 = false ↔ Rule30Jen.cell (t + r * p) 0 = false := by
        rw [run t ht1 (by dsimp [B_phys, u] at ht2 ⊢; omega),
            run (t + r * p) (by omega) (by dsimp [B_phys, u] at ht2 ⊢; omega)]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + p, by rw [Nat.mul_add]; omega⟩
        · rintro ⟨k, hk⟩
          have hTu : T ≤ t := by dsimp [u] at ht1; omega
          have hpk : p ≤ k := Nat.le_of_mul_le_mul_left (by omega : r * p ≤ r * k) stride
          exact ⟨k - p, by rw [Nat.mul_sub]; omega⟩
      cases c1 : Rule30Jen.cell t 0 <;> cases c2 : Rule30Jen.cell (t + r * p) 0 <;>
        simp [c1, c2] at hiff ⊢
    have hwhite : Rule30Jen.cell t 0 = false := by
      cases c1 : Rule30Jen.cell t 0 with
      | false => rfl
      | true =>
        exfalso; apply hne
        simp [Rule30EdgeLocation.observed, Rule30EdgeLocation.mask, ← hsame, c1]
    have heast : Rule30Jen.cell t 1 ≠ Rule30Jen.cell (t + r * p) 1 := by
      intro eq; apply hne
      simp [Rule30EdgeLocation.observed, Rule30EdgeLocation.mask, ← hsame, hwhite, eq]
    obtain ⟨k, hk⟩ := (run t ht1 (by dsimp [B_phys, u] at ht2 ⊢; omega)).mp hwhite
    have hk_lo : a + L - 1 ≤ k := Nat.le_of_mul_le_mul_left (by dsimp [u] at ht1; omega) stride
    have hk_hi : k + p ≤ B := by
      dsimp [B]
      apply (Nat.le_div_iff_mul_le stride).mpr
      rw [Nat.mul_comm, Nat.mul_add]
      omega
    refine ⟨k, hk_lo, hk_hi, ?_⟩
    rw [hk] at heast
    rwa [show T + r * k + r * p = T + r * (k + p) by rw [Nat.mul_add]; omega] at heast
  have hroom : a + L + 2 * Q ≤ B + 3 := by
    suffices a + L + 2 * Q - 3 ≤ B by omega
    dsimp [B]
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_add]
    have h2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
    have h3 : r * 3 = 3 * r := Nat.mul_comm r 3
    have haL : r * (a + L) = r * (a + L - 1) + r := by
      rw [← Nat.mul_succ]; congr 1; omega
    dsimp [u] at hB_phys_ge ⊢
    omega
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    moving_periods (fun k => Rule30Jen.cell (T + r * k) 1) pos len hroom bad
  have hmul := Nat.mul_le_mul_left r hs2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
  have hrB : r * B ≤ B_phys - T := by
    dsimp [B]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hTB : T ≤ B_phys := by dsimp [u] at hB_phys_ge; omega
  have hr2Q : r * (2 * Q) = 2 * (r * Q) := by rw [Nat.mul_left_comm]
  have hrL : r * (s + L - 1) + r = r * s + r * L := by
    rw [← Nat.mul_succ, show (s + L - 1).succ = s + L by omega, Nat.mul_add]
  have hr3 : r * 3 = 3 * r := Nat.mul_comm r 3
  refine ⟨s, hs1, ?_, fun j hj1 hj2 p hp1 hp2 ok =>
    hs3 j hj1 hj2 p hp1 hp2 (fun t ht1 ht2 => ok t ht1 (by omega))⟩
  dsimp [B_phys] at hrB hTB ⊢
  omega

end EasternCycle

end Ruliology.CellularAutomata.Rule30WindowPeriods
