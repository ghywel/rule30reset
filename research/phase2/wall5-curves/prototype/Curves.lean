import Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity
import Ruliology.CellularAutomata.Rule30RightPeriods
import Ruliology.CellularAutomata.Rule30Problem3Bounds
import Ruliology.CellularAutomata.Rule30SuperluminalWaves
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30WhiteSpacing
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30FrontLaw
import Ruliology.CellularAutomata.Rule30CrossingSequences

/-! Prototype (claudeM5, Direction 5): two Rule 30 curves at logarithmic depth are not automatic. -/

namespace D5Curves

open Ruliology.CellularAutomata Rule30Diagonals Rule30RightPeriods
open Rule30UniversalRadixAutomaticity (IsRadixAutomatic)
open Rule30Problem3Bounds (bitLen lt_two_pow_bitLen two_pow_le_of_lt_bitLen)
open Rule30SuperluminalWaves (fact fact_pos dvd_fact)
open Rule30Jen (cell)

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

theorem bitLen_eq {n m : Nat} (h1 : 2 ^ m ≤ n) (h2 : n < 2 ^ (m + 1)) : bitLen n = m + 1 := by
  have a : bitLen n ≤ m + 1 := by
    refine Nat.le_of_not_lt fun h => ?_
    have := two_pow_le_of_lt_bitLen h; omega
  have b : m < bitLen n := by
    have := lt_two_pow_bitLen n
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  omega

theorem bitLen_pos {x : Nat} (hx : 1 ≤ x) : 1 ≤ bitLen x := by
  unfold bitLen; split <;> omega

theorem two_pow_bitLen_pred {x : Nat} (hx : 1 ≤ x) : 2 ^ (bitLen x - 1) ≤ x :=
  two_pow_le_of_lt_bitLen (by have := bitLen_pos hx; omega)

theorem bitLen_add_two_pow {k t : Nat} (ht : t < 2 ^ k) : bitLen (t + 2 ^ k) = k + 1 :=
  bitLen_eq (by omega) (by rw [Nat.pow_succ]; omega)

/-- Low digits below `2^E` do not change the length: `bitLen (t + 2^E x) = E + bitLen x`. -/
theorem bitLen_add_mul {t E x : Nat} (ht : t < 2 ^ E) (hx : 1 ≤ x) :
    bitLen (t + 2 ^ E * x) = E + bitLen x := by
  have h1 := two_pow_bitLen_pred hx
  have h2 := lt_two_pow_bitLen x
  have hb := bitLen_pos hx
  rw [show E + bitLen x = (E + (bitLen x - 1)) + 1 by omega]
  apply bitLen_eq
  · rw [Nat.pow_add]; have := Nat.mul_le_mul_left (2 ^ E) h1; omega
  · rw [show E + (bitLen x - 1) + 1 = E + bitLen x by omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ E) (show x + 1 ≤ 2 ^ bitLen x by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem bitLen_mono {x y : Nat} (hx : 1 ≤ x) (h : x ≤ y) : bitLen x ≤ bitLen y := by
  have h1 := two_pow_bitLen_pred hx
  have h2 := lt_two_pow_bitLen y
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (show 2 ^ (bitLen x - 1) < 2 ^ bitLen y by omega)
  have := bitLen_pos hx; omega

theorem bitLen_mul_le (x y : Nat) : bitLen (x * y) ≤ bitLen x + bitLen y := by
  refine Nat.le_of_not_lt fun h => ?_
  have h1 := two_pow_le_of_lt_bitLen h
  have h2 := Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitLen x) (lt_two_pow_bitLen y)
  rw [← Nat.pow_add] at h2; omega

theorem bitLen_pow_le {b : Nat} (hb : 1 ≤ b) : ∀ j, bitLen (b ^ j) ≤ j * bitLen b + 1
  | 0 => by simp [bitLen]
  | j + 1 => by
    have := bitLen_mul_le (b ^ j) b
    rw [Nat.pow_succ]; have := bitLen_pow_le hb j; rw [Nat.succ_mul]; omega

theorem bitLen_four_mul {x : Nat} (hx : 1 ≤ x) : bitLen x + 2 ≤ bitLen (4 * x) := by
  have h1 := two_pow_bitLen_pred hx
  have hb := bitLen_pos hx
  have := bitLen_eq (n := 4 * x) (m := bitLen x + 1)
    (by rw [show bitLen x + 1 = (bitLen x - 1) + 2 by omega, Nat.pow_add]; omega)
    (by rw [show bitLen x + 1 + 1 = bitLen x + 2 by omega, Nat.pow_add]
        have := lt_two_pow_bitLen x; omega)
  omega

theorem two_pow_ge (b : Nat) (hb : 3 ≤ b) : 2 * b + 2 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b = 2
    · subst h; decide
    · have := ih (by omega); rw [Nat.pow_succ]; omega

theorem sq_le_two_pow : ∀ w, 4 ≤ w → w * w ≤ 2 ^ w
  | 0, h | 1, h | 2, h | 3, h => absurd h (by omega)
  | 4, _ => by decide
  | w + 5, _ => by
    have := sq_le_two_pow (w + 4) (by omega)
    rw [Nat.pow_succ]
    have e : (w + 5) * (w + 5) = (w + 4) * (w + 4) + 2 * (w + 4) + 1 := by
      rw [show w + 5 = (w + 4) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul,
        Nat.mul_one]; omega
    have : 4 * (w + 4) ≤ (w + 4) * (w + 4) := Nat.mul_le_mul_right (w + 4) (by omega)
    omega

/-- A linear function falls below `2^w`. -/
theorem exists_lin_lt (A B c : Nat) : ∃ w, c ≤ w ∧ A * w + B < 2 ^ w := by
  refine ⟨A + B + c + 4, by omega, ?_⟩
  generalize hw : A + B + c + 4 = w
  have h1 : A * w ≤ (w - 1) * w := Nat.mul_le_mul_right _ (by omega)
  have h2 : (w - 1) * w + w = w * w := by
    rw [Nat.sub_mul, Nat.one_mul]; have : w ≤ w * w := Nat.le_mul_self w; omega
  have := sq_le_two_pow w (by omega)
  omega

/-! ### The eastern curve -/

/-- The cell at depth `bitLen n` from the right edge of row `n`. -/
def eastCurve (n : Nat) : Bool := R (bitLen n) n

theorem eastCurve_block {k t : Nat} (hk : 3 ≤ k) (ht : t < 2 ^ k) :
    eastCurve (t + 2 ^ k) = R (k + 1) t := by
  unfold eastCurve
  rw [bitLen_add_two_pow ht]
  exact (per_upper (k + 1) (by omega)).pow_mono (by omega) t

/-- **The curve passes through the centre column**: `eastCurve (2^(ℓ-1) + ℓ + x) = cell (ℓ + x) x`. -/
theorem eastCurve_cell {l x : Nat} (hl : 4 ≤ l) (hx : l + x < 2 ^ (l - 1)) :
    eastCurve (2 ^ (l - 1) + (l + x)) = cell (l + x) x := by
  have := eastCurve_block (k := l - 1) (t := l + x) (by omega) hx
  rw [Nat.add_comm, this, show l - 1 + 1 = l by omega]
  unfold R; exact cell_congr (by omega)

theorem eastCurve_center {l : Nat} (hl : 4 ≤ l) : eastCurve (2 ^ (l - 1) + l) = Rule30Prize.center l := by
  have := eastCurve_cell (x := 0) hl (by have := two_pow_ge (l - 1) (by omega); omega)
  simpa [Rule30Prize.center] using this

/-! ### Any depth that grows -/

/-- The last `i < n` with `p i`, or `0`. -/
def lastBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p n then n else lastBelow p n

theorem lastBelow_spec (p : Nat → Bool) : ∀ n, (∃ i, i < n ∧ p i = true) →
    p (lastBelow p n) = true ∧ ∀ j, lastBelow p n < j → j < n → p j = false
  | 0, ⟨i, hi, _⟩ => absurd hi (by omega)
  | n + 1, ⟨i, hi, hpi⟩ => by
    by_cases hn : p n = true
    · have e : lastBelow p (n + 1) = n := by simp only [lastBelow, hn, ↓reduceIte]
      rw [e]; exact ⟨hn, fun j h1 h2 => absurd h2 (by omega)⟩
    · simp only [lastBelow, hn, Bool.false_eq_true, ↓reduceIte]
      have hi' : i < n := by
        refine Nat.lt_of_le_of_ne (by omega) fun e => ?_
        subst e; exact hn hpi
      obtain ⟨h1, h2⟩ := lastBelow_spec p n ⟨i, hi', hpi⟩
      refine ⟨h1, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_or_ge j n with h | h
      · exact h2 j hj1 h
      · have e : j = n := by omega
        subst e; simpa using hn

/-- The cell at depth `g (bitLen n)` from the right edge of row `n`. -/
def eastCurveAt (g : Nat → Nat) (n : Nat) : Bool := R (g (bitLen n)) n

/-- The curve on a block whose high part is `2^E x`, with `2^E` above the period. -/
theorem eastCurveAt_high {g : Nat → Nat} (hle : ∀ l, g l ≤ l) {t E x : Nat} (ht : t < 2 ^ E)
    (hx : 1 ≤ x) (hE : 2 * bitLen x + 1 ≤ E) (hg : 2 ≤ g (E + bitLen x)) :
    eastCurveAt g (t + 2 ^ E * x) = R (g (E + bitLen x)) t := by
  unfold eastCurveAt
  rw [bitLen_add_mul ht hx]
  have := hle (E + bitLen x)
  have hp := ((per_upper (g (E + bitLen x)) hg).pow_mono (b := E) (by omega)).mul x
  rw [Nat.mul_comm]; exact hp t

/-- **Any depth that grows gives a curve automatic in no base**: if `g ℓ ≤ ℓ` and `g ℓ → ∞`, the
cell at depth `g (bitLen n)` from the right edge of row `n` is `b`-automatic for no `b ≥ 2`. -/
theorem not_isRadixAutomatic_eastCurveAt {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (hle : ∀ l, g l ≤ l) (hinf : ∀ K, ∃ L, ∀ l, L ≤ l → K ≤ g l) :
    ¬ IsRadixAutomatic b hb (eastCurveAt g) := by
  classical
  intro hf
  obtain ⟨N, P, hP, hpump⟩ := pump hb
    (((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases b hb
      (eastCurveAt g)).1).1 hf)
  obtain ⟨L2, hL2⟩ := hinf 2
  obtain ⟨w, hw, hlin⟩ := exists_lin_lt (3 * bitLen b) (3 * ((1 + N + 2 * P) * bitLen b) + 6) L2
  -- the last length `lam - 1` at which the first black tick `⌈g/2⌉` is at most `2^w`
  obtain ⟨L, hL⟩ := hinf (2 * 2 ^ w + 1)
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  let p : Nat → Bool := fun l => decide ((g l + 1) / 2 ≤ 2 ^ w)
  obtain ⟨hp0, hp1⟩ := lastBelow_spec p (L + 2 * 2 ^ w) ⟨0, by omega, by
    have := hle 0; simp only [p, decide_eq_true_eq]; omega⟩
  generalize hl : lastBelow p (L + 2 * 2 ^ w) + 1 = lam at hp0 hp1
  have hlam : ∀ l, lam ≤ l → 2 ^ w < (g l + 1) / 2 := by
    intro l hl'
    rcases Nat.lt_or_ge l (L + 2 * 2 ^ w) with h | h
    · have := hp1 l (by omega) h; simp only [p, decide_eq_false_iff_not] at this; omega
    · have := hL l (by omega); omega
  have hbig : 2 * 2 ^ w ≤ lam := by
    refine Nat.le_of_not_lt fun h => ?_
    have := hlam (2 * 2 ^ w - 1) (by omega); have := hle (2 * 2 ^ w - 1); omega
  have hl0 : (g (lam - 1) + 1) / 2 ≤ 2 ^ w := by
    have e : lastBelow p (L + 2 * 2 ^ w) = lam - 1 := by omega
    rw [e] at hp0; simpa only [p, decide_eq_true_eq] using hp0
  have hb1 : 1 ≤ b := by omega
  have hK : 1 ≤ b ^ (w + 1 + N) := Nat.pow_pos (by omega)
  have h4 : 4 ≤ b ^ (2 * P) := by
    have e1 : 2 ^ 2 ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by decide) (by omega)
    have e2 : 2 ^ (2 * P) ≤ b ^ (2 * P) := Nat.pow_le_pow_left hb (2 * P)
    have e3 : (2 : Nat) ^ 2 = 4 := by decide
    omega
  generalize hB0 : bitLen (b ^ (w + 1 + N)) = B0
  generalize hB2 : bitLen (b ^ (w + 1 + N + 2 * P)) = B2
  have hgap : B0 + 2 ≤ B2 := by
    rw [← hB0, ← hB2]
    have := bitLen_four_mul hK
    have := bitLen_mono (by omega) (show 4 * b ^ (w + 1 + N) ≤ b ^ (w + 1 + N + 2 * P) by
      rw [Nat.pow_add b (w + 1 + N) (2 * P), Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ h4)
    omega
  have hB2le : B2 ≤ (w + 1 + N + 2 * P) * bitLen b + 1 := hB2 ▸ bitLen_pow_le hb1 _
  have hsmall : 3 * B2 + 4 ≤ 2 ^ w := by
    have h1 : (w + 1 + N + 2 * P) * bitLen b = w * bitLen b + (1 + N + 2 * P) * bitLen b := by
      rw [show w + 1 + N + 2 * P = w + (1 + N + 2 * P) by omega, Nat.add_mul]
    have h2 : 3 * bitLen b * w = 3 * (w * bitLen b) := by
      rw [Nat.mul_assoc, Nat.mul_comm (bitLen b) w]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E + B0 = lam - 1 := ⟨lam - 1 - B0, by omega⟩
  have hg0 : 2 ≤ g (lam - 1) := hL2 _ (by omega)
  have hg2 : 2 ^ w < (g (E + B2) + 1) / 2 := hlam _ (by omega)
  generalize htdef : (g (lam - 1) + 1) / 2 = t at hl0
  have ht : t < b ^ (w + 1) := by
    have : 2 ^ (w + 1) ≤ b ^ (w + 1) := Nat.pow_le_pow_left hb _
    rw [Nat.pow_succ] at this; omega
  have htE : t < 2 ^ E := by
    have : 2 ^ (w + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at this; omega
  have e2 := eastCurveAt_high hle htE (x := b ^ (w + 1 + N + 2 * P)) (Nat.pow_pos (by omega))
    (by rw [hB2]; omega) (by rw [hB2]; omega)
  have e0 := eastCurveAt_high hle htE (x := b ^ (w + 1 + N)) hK (by rw [hB0]; omega)
    (by rw [hB0, hE]; exact hg0)
  rw [hB2] at e2
  rw [hB0, hE] at e0
  have h := hpump (w + 1) t N 2 (2 ^ E) ht (Nat.le_refl _)
  rw [Nat.mul_comm (b ^ (w + 1 + N + 2 * P)), Nat.mul_comm (b ^ (w + 1 + N)), e2, e0,
    R_lt (j := g (E + B2)) (t := t) (by omega), ← htdef, R_half (by omega)] at h
  exact absurd h (by decide)

/-- **The eastern curve is automatic in no base.** -/
theorem not_isRadixAutomatic_eastCurve_base {b : Nat} (hb : 2 ≤ b) :
    ¬ IsRadixAutomatic b hb eastCurve :=
  not_isRadixAutomatic_eastCurveAt (g := id) hb (fun _ => Nat.le_refl _) (fun K => ⟨K, fun _ h => h⟩)

/-! ### Every scale, in the prize's model -/

section EveryScale

open Rule30Problem3 (Machine Computes Machine.init)
open Rule30CrossingSequences (crossingSeq geomSum IsDyadicFoolingSet fooling_set_crossing_lower_bound
  sum_crossings_le_steps sumNat NoDup)

/-- The inputs of the fooling family: `foolInput k = 2^(2k-1) + k`, of bit length `2k`. -/
def foolInput (k : Nat) : Nat := k + 2 ^ (2 * k - 1)

theorem lt_two_pow_self' {k : Nat} : k < 2 ^ k := Nat.lt_two_pow_self

theorem eastCurve_cross {k j : Nat} (hj : 2 ≤ j) (hk : k < 2 ^ (2 * j - 1)) :
    eastCurve (k + 2 ^ (2 * j - 1)) = R (2 * j) k := by
  rw [eastCurve_block (by omega) hk, show 2 * j - 1 + 1 = 2 * j by omega]

theorem eastCurve_foolInput {k : Nat} (hk : 2 ≤ k) : eastCurve (foolInput k) = true := by
  unfold foolInput
  rw [eastCurve_cross hk (Nat.lt_of_lt_of_le lt_two_pow_self' (Nat.pow_le_pow_right (by decide) (by omega)))]
  have := R_half (j := 2 * k) (by omega)
  rwa [show (2 * k + 1) / 2 = k by omega] at this

/-- The pairs `(k, 2^(2k-2-b))` for `k = m, …, m + i - 1`, cut at `b`. -/
def pairsAt (m b : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | i + 1 => (m + i, 2 ^ (2 * (m + i) - 2 - b)) :: pairsAt m b i

theorem mem_pairsAt {m b : Nat} : ∀ {i : Nat} {p : Nat × Nat}, p ∈ pairsAt m b i →
    ∃ j, j < i ∧ p = (m + j, 2 ^ (2 * (m + j) - 2 - b))
  | 0, p, h => by simp [pairsAt] at h
  | i + 1, p, h => by
    simp only [pairsAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_pairsAt h; exact ⟨j, by omega, rfl⟩

theorem noDup_pairsAt (m b : Nat) : ∀ i, NoDup (pairsAt m b i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by
      obtain ⟨j, hj, e⟩ := mem_pairsAt h
      have := congrArg Prod.fst e; simp at this; omega, noDup_pairsAt m b i⟩

theorem noDup_filter {α : Type} (q : α → Bool) : ∀ {l : List α}, NoDup l → NoDup (l.filter q)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.filter_cons]
    split
    · exact ⟨fun h => hx (List.mem_filter.1 h).1, noDup_filter q hxs⟩
    · exact noDup_filter q hxs

theorem pair_value {m b j : Nat} (hb : b + 2 ≤ 2 * (m + j)) :
    (m + j) + 2 ^ (b + 1) * 2 ^ (2 * (m + j) - 2 - b) = foolInput (m + j) := by
  unfold foolInput; rw [← Nat.pow_add]; congr 2; omega

theorem isFooling {m b : Nat} (hm : 2 ≤ m) (hlo : 2 * m ≤ 2 ^ (b + 1)) (hhi : b + 2 ≤ 2 * m) (q : (Nat × Nat) → Bool) :
    IsDyadicFoolingSet eastCurve b ((pairsAt m b m).filter q) := by
  refine ⟨noDup_filter q (noDup_pairsAt m b m), fun p hp => ?_, fun p1 p2 hp1 hp2 hne _ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_pairsAt (List.mem_filter.1 hp).1
    exact ⟨by omega, Nat.one_le_two_pow⟩
  · obtain ⟨j1, hj1, rfl⟩ := mem_pairsAt (List.mem_filter.1 hp1).1
    obtain ⟨j2, hj2, rfl⟩ := mem_pairsAt (List.mem_filter.1 hp2).1
    simp only
    rw [pair_value (by omega), pair_value (by omega), eastCurve_foolInput (by omega),
      eastCurve_foolInput (by omega)]
    have hne' : j1 ≠ j2 := fun h => hne (by rw [h])
    have e1 : m + j1 + 2 ^ (b + 1) * 2 ^ (2 * (m + j2) - 2 - b) = (m + j1) + 2 ^ (2 * (m + j2) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    have e2 : m + j2 + 2 ^ (b + 1) * 2 ^ (2 * (m + j1) - 2 - b) = (m + j2) + 2 ^ (2 * (m + j1) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    rw [e1, e2]
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · left
      rw [eastCurve_cross (by omega) (Nat.lt_of_lt_of_le (show m + j1 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide
    · right
      rw [eastCurve_cross (by omega) (Nat.lt_of_lt_of_le (show m + j2 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide

/-- Sums over `i < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + sumTo f n

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    have := sumTo_le n (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [sumTo]; omega

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; omega

theorem sumTo_const (c : Nat) : ∀ n, sumTo (fun _ => c) n = n * c
  | 0 => by simp [sumTo]
  | n + 1 => by simp only [sumTo]; rw [sumTo_const c n, Nat.succ_mul]; omega

theorem sumTo_swap (h : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sumTo (fun j => sumTo (fun i => h i j) m) n = sumTo (fun i => sumTo (fun j => h i j) n) m
  | 0 => by simp only [sumTo]; exact (sumTo_const 0 m).trans (Nat.mul_zero m) |>.symm
  | n + 1 => by
    simp only [sumTo]
    rw [sumTo_swap h m n, ← sumTo_add]

theorem exists_ge_of_sum {f : Nat → Nat} {n c : Nat} (h : n * c ≤ sumTo f n) (hn : 1 ≤ n) :
    ∃ i, i < n ∧ c ≤ f i := by
  refine Classical.byContradiction fun hno => ?_
  have hlt : ∀ i, i < n → f i + 1 ≤ c := fun i hi =>
    Nat.succ_le_of_lt (Nat.lt_of_not_le fun hc => hno ⟨i, hi, hc⟩)
  have := sumTo_le n (f := fun i => f i + 1) (g := fun _ => c) hlt
  rw [sumTo_add, sumTo_const, sumTo_const] at this
  omega

theorem sumNat_pairsAt {m b : Nat} (g : Nat × Nat → Nat) : ∀ i,
    sumNat ((pairsAt m b i).map g) = sumTo (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - b))) i
  | 0 => rfl
  | i + 1 => by simp only [pairsAt, List.map_cons, sumNat, sumTo]; rw [sumNat_pairsAt g i]

/-- Over a list, the entries above `L` contribute at least `L + 1` each. -/
theorem long_sum {α : Type} (g : α → Nat) (L : Nat) : ∀ l : List α,
    (L + 1) * (l.length - (l.filter fun p => decide (g p ≤ L)).length) ≤ sumNat (l.map g)
  | [] => by simp [sumNat]
  | x :: xs => by
    have ih := long_sum g L xs
    have hle := List.length_filter_le (fun p => decide (g p ≤ L)) xs
    simp only [List.filter_cons, List.map_cons, sumNat, List.length_cons]
    by_cases hx : g x ≤ L
    · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons]
      rw [show xs.length + 1 - ((xs.filter fun p => decide (g p ≤ L)).length + 1) =
        xs.length - (xs.filter fun p => decide (g p ≤ L)).length by omega]; omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      rw [show xs.length + 1 - (xs.filter fun p => decide (g p ≤ L)).length =
        (xs.length - (xs.filter fun p => decide (g p ≤ L)).length) + 1 by omega, Nat.mul_add,
        Nat.mul_one]; omega

theorem length_pairsAt (m b : Nat) : ∀ i, (pairsAt m b i).length = i
  | 0 => rfl
  | i + 1 => by simp [pairsAt, length_pairsAt m b i]

/-- The cuts `c₀, …, c₀ + i - 1`. -/
def cutsFrom (c0 : Nat) : Nat → List Int
  | 0 => []
  | i + 1 => ((c0 + i : Nat) : Int) :: cutsFrom c0 i

theorem mem_cutsFrom {c0 : Nat} : ∀ {i : Nat} {x : Int}, x ∈ cutsFrom c0 i → x < ((c0 + i : Nat) : Int)
  | 0, x, h => by simp [cutsFrom] at h
  | i + 1, x, h => by
    simp only [cutsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := mem_cutsFrom h; omega

theorem noDup_cutsFrom (c0 : Nat) : ∀ i, NoDup (cutsFrom c0 i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by have := mem_cutsFrom h; omega, noDup_cutsFrom c0 i⟩

theorem sumNat_cutsFrom (c0 : Nat) (g : Int → Nat) : ∀ i,
    sumNat ((cutsFrom c0 i).map g) = sumTo (fun i' => g ((c0 + i' : Nat) : Int)) i
  | 0 => rfl
  | i + 1 => by simp only [cutsFrom, List.map_cons, sumNat, sumTo]; rw [sumNat_cutsFrom c0 g i]

theorem two_mul_le_two_pow : ∀ m, 1 ≤ m → 2 * m ≤ 2 ^ m
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | m + 2, _ => by have := two_mul_le_two_pow (m + 1) (by omega); rw [Nat.pow_succ]; omega

/-- **Every scale.** Every one-tape machine of the prize's model computing `eastCurve` takes at
least `(L + 1)(m - 2 geomSum (q + 1) L)` steps on one of the `m` inputs `2^(2k-1) + k`,
`m ≤ k < 2m`, whose bit lengths lie in `[2m, 4m)`. With `m ≥ 4 geomSum (q+1) L` this is at least
`(L + 1) m / 2`: order `ℓ log ℓ` at every scale. -/
theorem eastCurve_every_scale {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (L : Nat)
    {m : Nat} (hm : 2 ≤ m) :
    ∃ k, m ≤ k ∧ k < 2 * m ∧ (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤ T (foolInput k) := by
  let cs : Nat → Nat → Nat := fun b n => (crossingSeq (b : Int) (T n) (M.init n)).length
  -- each cut `b = m - 1 + i` gives the bound on the sum over the family
  have percut : ∀ i, i < m →
      (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤ sumTo (fun j => cs (m - 1 + i) (foolInput (m + j))) m := by
    intro i hi
    have hlo : 2 * m ≤ 2 ^ (m - 1 + i + 1) :=
      Nat.le_trans (two_mul_le_two_pow m (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : m - 1 + i + 2 ≤ 2 * m := by omega
    let g : Nat × Nat → Nat := fun p =>
      (crossingSeq ((m - 1 + i : Nat) : Int) (T (p.1 + 2 ^ (m - 1 + i + 1) * p.2))
        (M.init (p.1 + 2 ^ (m - 1 + i + 1) * p.2))).length
    have hshort := fooling_set_crossing_lower_bound hc (m - 1 + i)
      ((pairsAt m (m - 1 + i) m).filter fun p => decide (g p ≤ L)) L
      (isFooling hm hlo hhi _) (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
    have hlong := long_sum g L (pairsAt m (m - 1 + i) m)
    rw [length_pairsAt, sumNat_pairsAt] at hlong
    have heq : sumTo (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - (m - 1 + i)))) m =
        sumTo (fun j => cs (m - 1 + i) (foolInput (m + j))) m := by
      congr 1; funext j
      show (crossingSeq _ (T _) (M.init _)).length = (crossingSeq _ (T _) (M.init _)).length
      rw [pair_value (by omega)]
    rw [heq] at hlong
    have : (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤
        (L + 1) * (m - ((pairsAt m (m - 1 + i) m).filter fun p => decide (g p ≤ L)).length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- each input: the crossings at the `m` cuts cost at most its time
  have perinput : ∀ j, sumTo (fun i => cs (m - 1 + i) (foolInput (m + j))) m ≤ T (foolInput (m + j)) := by
    intro j
    have := (sum_crossings_le_steps (cutsFrom (m - 1) m) (noDup_cutsFrom (m - 1) m)
      (T (foolInput (m + j))) (M.init (foolInput (m + j))))
    rw [sumNat_cutsFrom] at this
    exact Nat.le_trans this.1 this.2
  have total : m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L)) ≤ sumTo (fun j => T (foolInput (m + j))) m := by
    calc m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L))
        = sumTo (fun _ => (L + 1) * (m - 2 * geomSum (M.q + 1) L)) m := (sumTo_const _ m).symm
      _ ≤ sumTo (fun i => sumTo (fun j => cs (m - 1 + i) (foolInput (m + j))) m) m := sumTo_le m percut
      _ = sumTo (fun j => sumTo (fun i => cs (m - 1 + i) (foolInput (m + j))) m) m :=
          (sumTo_swap (fun i j => cs (m - 1 + i) (foolInput (m + j))) m m).symm
      _ ≤ sumTo (fun j => T (foolInput (m + j))) m := sumTo_le m (fun j _ => perinput j)
  obtain ⟨j, hj, hT⟩ := exists_ge_of_sum total (by omega)
  exact ⟨m + j, by omega, by omega, hT⟩

theorem bitLen_foolInput {k : Nat} (hk : 1 ≤ k) : bitLen (foolInput k) = 2 * k := by
  unfold foolInput
  rw [bitLen_add_two_pow (Nat.lt_of_lt_of_le lt_two_pow_self' (Nat.pow_le_pow_right (by decide) (by omega)))]
  omega

/-- In particular no machine computes `eastCurve` within `C · bitLen n + C` steps. -/
theorem eastCurve_not_linear {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (C : Nat) :
    ¬ ∀ n, T n ≤ C * bitLen n + C := by
  intro hT
  generalize hG : geomSum (M.q + 1) (8 * C + 8) = G
  obtain ⟨k, hk1, hk2, hk⟩ := eastCurve_every_scale hc (8 * C + 8) (m := 4 * G + C + 2) (by omega)
  rw [hG] at hk
  have hup := hT (foolInput k)
  rw [bitLen_foolInput (by omega)] at hup
  generalize hX : 4 * G + C + 2 - 2 * G = X at hk
  have q1 : C * (2 * k) ≤ C * (8 * X) := Nat.mul_le_mul_left _ (by omega)
  have q2 : C * (8 * X) = 8 * (C * X) := Nat.mul_left_comm C 8 X
  have q3 : (8 * C + 8 + 1) * X = 8 * (C * X) + 9 * X := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  omega

end EveryScale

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
