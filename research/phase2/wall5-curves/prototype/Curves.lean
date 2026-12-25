import Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity
import Ruliology.CellularAutomata.Rule30RightPeriods
import Ruliology.CellularAutomata.Rule30Problem3Bounds
import Ruliology.CellularAutomata.Rule30SuperluminalWaves
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30WhiteSpacing
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30FrontLaw

/-! Prototype (claudeM5, Direction 5): two Rule 30 curves at logarithmic depth are not automatic. -/

namespace D5Curves

open Ruliology.CellularAutomata Rule30Diagonals Rule30RightPeriods
open Rule30UniversalRadixAutomaticity (IsRadixAutomatic)
open Rule30Problem3Bounds (bitLen lt_two_pow_bitLen two_pow_le_of_lt_bitLen)
open Rule30SuperluminalWaves (fact fact_pos dvd_fact)

/-! ### Pumping zeros in a finite kernel -/

section Pump

variable {b : Nat} (hb : 2 ≤ b) {m : Nat} (G : Fin (m + 1) → Nat → Bool) (tr : Fin (m + 1) → Fin b → Fin (m + 1))

/-- The state after reading the `a` lowest base-`b` digits of `t`. -/
def readDigits : Fin (m + 1) → Nat → Nat → Fin (m + 1)
  | s, _, 0 => s
  | s, t, a + 1 => readDigits (tr s ⟨t % b, Nat.mod_lt t (by omega)⟩) (t / b) a

/-- `z` zero digits read from `s`. -/
def zeros : Fin (m + 1) → Nat → Fin (m + 1)
  | s, 0 => s
  | s, z + 1 => zeros (tr s ⟨0, by omega⟩) z

variable {G tr}

theorem G_low (law : ∀ s (d : Fin b) n, G s (b * n + d.val) = G (tr s d) n) :
    ∀ (a : Nat) (s : Fin (m + 1)) (t u : Nat), t < b ^ a →
      G s (t + b ^ a * u) = G (readDigits hb tr s t a) u
  | 0, s, t, u, h => by
    have : t = 0 := by simp at h; omega
    subst this; simp [readDigits]
  | a + 1, s, t, u, h => by
    have hb0 : 0 < b := by omega
    have e : t + b ^ (a + 1) * u = b * (t / b + b ^ a * u) + t % b := by
      rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b (b ^ a)]
      have := Nat.div_add_mod t b; omega
    rw [e]
    have := law s ⟨t % b, Nat.mod_lt t hb0⟩ (t / b + b ^ a * u)
    simp only at this
    rw [this, G_low law a _ (t / b) u (by
      rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))]
    rfl

theorem zeros_add : ∀ (a c : Nat) (s : Fin (m + 1)), zeros hb tr s (a + c) = zeros hb tr (zeros hb tr s a) c
  | 0, c, s => by simp [zeros]
  | a + 1, c, s => by rw [show a + 1 + c = (a + c) + 1 by omega, zeros, zeros, zeros_add a c]

theorem readDigits_zero : ∀ (z : Nat) (s : Fin (m + 1)), readDigits hb tr s 0 z = zeros hb tr s z
  | 0, s => rfl
  | z + 1, s => by simp only [readDigits, zeros, Nat.zero_mod, Nat.zero_div]; exact readDigits_zero z _

theorem readDigits_add : ∀ (a z : Nat) (s : Fin (m + 1)) (t : Nat),
    readDigits hb tr s t (a + z) = readDigits hb tr (readDigits hb tr s t a) (t / b ^ a) z
  | 0, z, s, t => by simp [readDigits]
  | a + 1, z, s, t => by
    rw [show a + 1 + z = (a + z) + 1 by omega, readDigits, readDigits, readDigits_add a z,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (b ^ a) b]

/-- From the state count on, `fact (m + 1)` more zeros change nothing. -/
theorem zeros_period (s : Fin (m + 1)) :
    ∀ z, m + 1 ≤ z → zeros hb tr s (z + fact (m + 1)) = zeros hb tr s z := by
  have hcoll : ∃ i j, i < j ∧ j < m + 2 ∧ zeros hb tr s i = zeros hb tr s j := by
    refine Classical.byContradiction fun h => ?_
    have := Rule30LeftUnbounded.pigeonhole (m + 1) (m + 2) (fun i => (zeros hb tr s i).val)
      (fun i _ => (zeros hb tr s i).isLt) (fun i j hi hj hf => by
        rcases Nat.lt_trichotomy i j with h1 | h1 | h1
        · exact absurd ⟨i, j, h1, hj, Fin.ext hf⟩ h
        · exact h1
        · exact absurd ⟨j, i, h1, hi, (Fin.ext hf).symm⟩ h)
    omega
  obtain ⟨i, j, hij, hj, he⟩ := hcoll
  have step : ∀ z, i ≤ z → zeros hb tr s (z + (j - i)) = zeros hb tr s z := by
    intro z hz
    obtain ⟨c, rfl⟩ : ∃ c, z = i + c := ⟨z - i, by omega⟩
    rw [show i + c + (j - i) = j + c by omega, zeros_add, zeros_add, he]
  have mul : ∀ c z, i ≤ z → zeros hb tr s (z + c * (j - i)) = zeros hb tr s z := by
    intro c
    induction c with
    | zero => intro z _; simp
    | succ c ih =>
      intro z hz
      rw [show z + (c + 1) * (j - i) = (z + c * (j - i)) + (j - i) by
        rw [Nat.succ_mul]; omega, step _ (by omega), ih z hz]
  intro z hz
  obtain ⟨c, hc⟩ := dvd_fact (p := j - i) (n := m + 1) (by omega) (by omega)
  rw [hc, Nat.mul_comm, mul c z (by omega)]

end Pump

/-- **Pumping zeros.** If `f` has a finite base-`b` kernel, there are `N` and `P > 0` such that
between the low digits `t < b^a` and a high part `u`, a run of at least `N` zeros can be
lengthened by any multiple of `P`. -/
theorem pump {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool}
    (hf : Rule30UniversalRadixAutomaticity.HasFiniteRadixKernel b hb f) :
    ∃ N P, 0 < P ∧ ∀ a t z c u, t < b ^ a → N ≤ z →
      f (t + b ^ (a + z + c * P) * u) = f (t + b ^ (a + z) * u) := by
  obtain ⟨m, init, G, tr, hinit, law⟩ := hf
  refine ⟨m + 1, fact (m + 1), fact_pos _, fun a t z c u ht hz => ?_⟩
  have key : ∀ w, f (t + b ^ (a + w) * u) =
      G (zeros hb tr (readDigits hb tr init t a) w) u := by
    intro w
    rw [← hinit, Nat.pow_add, Nat.mul_assoc, G_low hb law a _ t _ ht]
    have := G_low hb law w (readDigits hb tr init t a) 0 u (Nat.pow_pos (by omega))
    rw [Nat.zero_add] at this
    rw [this, readDigits_zero]
  have hc : ∀ c, zeros hb tr (readDigits hb tr init t a) (z + c * fact (m + 1)) =
      zeros hb tr (readDigits hb tr init t a) z := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show z + (c + 1) * fact (m + 1) = (z + c * fact (m + 1)) + fact (m + 1) by
        rw [Nat.succ_mul]; omega, zeros_period hb _ _ (by omega), ih]
  rw [show a + z + c * fact (m + 1) = a + (z + c * fact (m + 1)) by omega, key, key, hc]

/-- Pumping in base two, for an automatic `f`. -/
theorem pump_two {f : Nat → Bool} (hf : IsRadixAutomatic 2 (Nat.le_refl 2) f) :
    ∃ N P, 0 < P ∧ ∀ a t z c u, t < 2 ^ a → N ≤ z →
      f (t + 2 ^ (a + z + c * P) * u) = f (t + 2 ^ (a + z) * u) :=
  pump (Nat.le_refl 2)
    (((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases 2
      (Nat.le_refl 2) f).1).1 hf)

/-! ### Bit length -/

theorem bitLen_add_two_pow {k t : Nat} (ht : t < 2 ^ k) : bitLen (t + 2 ^ k) = k + 1 := by
  have hlt : t + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h1 : bitLen (t + 2 ^ k) ≤ k + 1 := by
    refine Nat.le_of_not_lt fun h => ?_
    have := two_pow_le_of_lt_bitLen h; omega
  have h2 : k < bitLen (t + 2 ^ k) := by
    have := lt_two_pow_bitLen (t + 2 ^ k)
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  omega

/-! ### The eastern curve -/

/-- The cell at depth `bitLen n` from the right edge of row `n`. -/
def eastCurve (n : Nat) : Bool := R (bitLen n) n

theorem eastCurve_block {k t : Nat} (hk : 3 ≤ k) (ht : t < 2 ^ k) :
    eastCurve (t + 2 ^ k) = R (k + 1) t := by
  unfold eastCurve
  rw [bitLen_add_two_pow ht]
  exact (per_upper (k + 1) (by omega)).pow_mono (by omega) t

theorem not_isRadixAutomatic_eastCurve : ¬ IsRadixAutomatic 2 (Nat.le_refl 2) eastCurve := by
  intro hf
  obtain ⟨N, P, hP, hpump⟩ := pump_two hf
  have ht : (4 * N + 8 + 2) / 2 < 2 ^ (3 * N + 8) :=
    Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
  have h := hpump (3 * N + 8) _ N 2 1 ht (Nat.le_refl _)
  rw [Nat.mul_one, Nat.mul_one, show 3 * N + 8 + N = 4 * N + 8 by omega,
    eastCurve_block (by omega) (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))),
    eastCurve_block (by omega) (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))),
    R_lt (by omega), R_half (by omega)] at h
  exact absurd h (by decide)

/-! ### The western curve -/

open Rule30LeftReset (EvPer whiteCount D_evper_pow_whiteCount)
open Rule30FrontLaw (frontBound D_periodic_from_frontBound)

/-- The cell at depth `bitLen n` from the left edge of row `n`. -/
def westCurve (n : Nat) : Bool := D (Rule30Problem3Bounds.bitLen n) n

theorem westCurve_block {k t : Nat} (ht : t < 2 ^ k) : westCurve (t + 2 ^ k) = D (k + 1) (2 ^ k + t) := by
  unfold westCurve; rw [bitLen_add_two_pow ht, Nat.add_comm t]

/-- A sequence periodic from `s₀` is periodic with every multiple of its period. -/
theorem per_mul {f : Nat → Bool} {s₀ p : Nat} (h : ∀ s, s₀ ≤ s → f (s + p) = f s) :
    ∀ c s, s₀ ≤ s → f (s + c * p) = f s := by
  intro c
  induction c with
  | zero => intro s _; simp
  | succ c ih =>
    intro s hs
    rw [show s + (c + 1) * p = (s + c * p) + p by rw [Nat.succ_mul]; omega, h _ (by omega), ih s hs]

/-- Any eventual period of a left diagonal holds from `frontBound`. -/
theorem D_per_from_front {j L : Nat} (h : EvPer (D j) L) :
    ∀ s, frontBound j ≤ s → D j (s + L) = D j s := by
  obtain ⟨T, hT⟩ := h
  have big := per_mul (D_periodic_from_frontBound j) T
  intro s hs
  have hj := Nat.one_le_two_pow (n := j)
  rw [← big (s + L) (by omega), show s + L + T * 2 ^ j = (s + T * 2 ^ j) + L by omega,
    hT _ (by have := Nat.le_mul_of_pos_right T hj; omega), big s hs]

/-- **Window transfer.** If `g` has period `L` beyond `x`, `h` has period `L'` beyond `y`, and they
agree on a window of length `L + L'`, then `h` has period `L` beyond `y`. -/
theorem transfer {g h : Nat → Bool} {x y L L' : Nat} (hL' : 0 < L')
    (hg : ∀ u, g (x + u + L) = g (x + u)) (hh : ∀ u, h (y + u + L') = h (y + u))
    (heq : ∀ u, u < L + L' → g (x + u) = h (y + u)) : ∀ u, h (y + u + L) = h (y + u) := by
  have hm : ∀ m v, h (y + v + L' * m) = h (y + v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [show y + v + L' * (m + 1) = y + (v + L' * m) + L' by rw [Nat.mul_succ]; omega, hh,
        show y + (v + L' * m) = y + v + L' * m by omega, ih]
  intro u
  have hu := Nat.mod_add_div u L'
  have hlt := Nat.mod_lt u hL'
  rw [show y + u + L = y + (u % L' + L) + L' * (u / L') by omega,
    show y + u = y + u % L' + L' * (u / L') by omega, hm, hm,
    ← heq _ (by omega), ← heq _ (by omega), show x + (u % L' + L) = x + u % L' + L by omega, hg]

theorem two_pow_ge (b : Nat) (hb : 3 ≤ b) : 2 * b + 2 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b = 2
    · subst h; decide
    · have := ih (by omega); rw [Nat.pow_succ]; omega

/-- The western diagonals settle in time: `frontBound (k + 1) ≤ 2 ^ k` from `k = 12`. -/
theorem frontBound_le {k : Nat} (hk : 12 ≤ k) : frontBound (k + 1) ≤ 2 ^ k := by
  have h := Rule30SettledBarrierEffective.frontBound_le_count (m := k + 1) (c := (k + 5) / 6)
    (fun i hi => by have := Rule30WhiteSpacing.whiteCount_bound i; omega)
  generalize hc : (k + 5) / 6 = c at h
  have hb := two_pow_ge (k - c) (by omega)
  have hsplit : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by rw [← Nat.pow_add]; congr 1; omega
  have hX := Nat.one_le_two_pow (n := c)
  have h1 : (k + 2) * 2 ^ c ≤ 2 ^ k := by
    rw [hsplit, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : (k + 2) * 2 ^ c = (k + 1) * 2 ^ c + 2 ^ c := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

/-- One pumping step: a period `2^e` of the western diagonal `k + 1` passes to diagonal `k + 1 + P`. -/
theorem west_step {N P : Nat} (hP : 0 < P) (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ s, frontBound (k + 1 + P) ≤ s → D (k + 1 + P) (s + 2 ^ e) = D (k + 1 + P) s := by
  have f1 := frontBound_le (k := k) (by omega)
  have f2 := frontBound_le (k := k + P) (by omega)
  rw [show k + P + 1 = k + 1 + P by omega] at f2
  have wc := Rule30WhiteSpacing.whiteCount_bound (k + 1 + P)
  have hL1 : 2 ^ e ≤ 2 ^ (k - N - 1) := two_pow_le_two_pow (by omega)
  have hL2 : 2 ^ whiteCount (k + 1 + P) ≤ 2 ^ (k - N - 1) := two_pow_le_two_pow (by omega)
  have hW : 2 ^ (k - N) = 2 * 2 ^ (k - N - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, k - N = r + 1 := ⟨k - N - 1, by omega⟩
    rw [hr, show r + 1 - 1 = r by omega, Nat.pow_succ]; omega
  have tr := transfer (g := D (k + 1)) (h := D (k + 1 + P)) (x := 2 ^ k) (y := 2 ^ (k + P))
    (L := 2 ^ e) (L' := 2 ^ whiteCount (k + 1 + P)) (Nat.two_pow_pos _)
    (fun u => hper _ (by omega))
    (fun u => D_per_from_front (D_evper_pow_whiteCount _) _ (by
      have := two_pow_le_two_pow (show k ≤ k + P by omega); omega))
    (fun u hu => by
      have hu' : u < 2 ^ (k - N) := by omega
      have h := hpump (k - N) u N 1 1 hu' (Nat.le_refl _)
      rw [show k - N + N = k by omega, Nat.one_mul, Nat.mul_one, Nat.mul_one,
        westCurve_block (Nat.lt_of_lt_of_le hu' (two_pow_le_two_pow (by omega))),
        westCurve_block (Nat.lt_of_lt_of_le hu' (two_pow_le_two_pow (by omega))),
        show k + P + 1 = k + 1 + P by omega] at h
      exact h.symm)
  intro s hs
  have hj := D_periodic_from_frontBound (k + 1 + P)
  have hy : 2 ^ (k + P) ≤ s + 2 ^ (k + 1 + P) := by
    have := two_pow_le_two_pow (show k + P ≤ k + 1 + P by omega); omega
  rw [← hj (s + 2 ^ e) (Nat.le_trans hs (Nat.le_add_right _ _)),
    show s + 2 ^ e + 2 ^ (k + 1 + P) = s + 2 ^ (k + 1 + P) + 2 ^ e by omega]
  have := tr (s + 2 ^ (k + 1 + P) - 2 ^ (k + P))
  rw [show 2 ^ (k + P) + (s + 2 ^ (k + 1 + P) - 2 ^ (k + P)) = s + 2 ^ (k + 1 + P) by omega] at this
  rw [this, hj s hs]

theorem west_iter {N P : Nat} (hP : 0 < P) (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ i s, frontBound (k + 1 + i * P) ≤ s → D (k + 1 + i * P) (s + 2 ^ e) = D (k + 1 + i * P) s := by
  intro i
  induction i with
  | zero => simpa using hper
  | succ i ih =>
    have := west_step hP hpump (k := k + i * P) (e := e) (by omega)
      (by have := Nat.zero_le (i * P); omega)
      (by rw [show k + i * P + 1 = k + 1 + i * P by omega]; exact ih)
    rw [show k + i * P + 1 + P = k + 1 + (i + 1) * P by rw [Nat.succ_mul]; omega] at this
    exact this

theorem not_isRadixAutomatic_westCurve : ¬ IsRadixAutomatic 2 (Nat.le_refl 2) westCurve := by
  intro hf
  obtain ⟨N, P, hP, hpump⟩ := pump_two hf
  generalize hk : 6 * (N + P + 8) = k
  have w1 := Rule30WhiteSpacing.whiteCount_bound (k + 1)
  have w2 := Rule30WhiteSpacing.whiteCount_bound (k + 2)
  let e := max (whiteCount (k + 1)) (whiteCount (k + 2))
  have he : e ≤ (k + 7) / 6 := by simp only [e]; omega
  have up : ∀ j, whiteCount j ≤ e → ∀ s, frontBound j ≤ s → D j (s + 2 ^ e) = D j s := by
    intro j hj s hs
    have base := D_per_from_front (D_evper_pow_whiteCount j)
    have := per_mul base (2 ^ (e - whiteCount j)) s hs
    rwa [← Nat.pow_add, show e - whiteCount j + whiteCount j = e by omega] at this
  have i1 := west_iter hP hpump (k := k) (e := e) (by omega) (by omega)
    (up (k + 1) (Nat.le_max_left _ _))
  have i2 := west_iter hP hpump (k := k + 1) (e := e) (by omega) (by omega)
    (up (k + 1 + 1) (Nat.le_max_right _ _))
  have bound := Rule30LeftAntiPeriod.D_pair_period_bound (m := k + 1 + 2 ^ (2 * 2 ^ e) * P)
    (Nat.two_pow_pos e) ⟨_, i1 (2 ^ (2 * 2 ^ e))⟩
    ⟨_, by rw [show k + 1 + 2 ^ (2 * 2 ^ e) * P + 1 = k + 1 + 1 + 2 ^ (2 * 2 ^ e) * P by omega]
           exact i2 (2 ^ (2 * 2 ^ e))⟩
  have := Nat.le_mul_of_pos_right (2 ^ (2 * 2 ^ e)) hP
  omega

end D5Curves
