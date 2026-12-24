module
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30FirstLossBounds
public import Ruliology.CellularAutomata.Rule30FourFronts
public import Ruliology.CellularAutomata.Rule30FrontLaw
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30EtherThree
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30ReusableWire
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenCarpet
public import Ruliology.CellularAutomata.Rule30DrivenLogWindow

/-!
# Logarithmic black-run margins and coupled periodic window deficits from the western clock

Rows are read east from their moving leftmost black cell. Combining `Rule30RootedWhiteReturns.first_clock_loss`,
backward alternating-row erosion, and `Rule30EdgeLocation.locate` upgrades the `O(log log a)` black-run
bound of `Rule30WhiteSpacing.black_run_loglog_spaced` to an explicit `O(log a)` margin across every
left-bounded configuration (`every_column_black`, `seed_black_log`), and carries the settled western
clock eastward into periodic ethers and driven masked periodic windows (`tile_stop`,
`coupled_enters_0011_log`, `centre_0011_coupled_log`, `skeleton_0011_coupled_log`,
`constant_gate_011_log`, `outside_001_log`, `leftmost_masked_margin_log_fourteen`,
`free_masked_margin_log_fourteen`). Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BlackClockReach
set_option autoImplicit false

section
open Rule30CenterRuns Rule30Jen
open Rule30AgedLeftDiagonals Rule30EdgeLocation

variable {b : Nat → Nat → Bool}

def Pair (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  PeriodFrom (b (k - 1)) T p ∧ PeriodFrom (b k) T p

def Prefix (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  ∀ i, i ≤ k → PeriodFrom (b i) T p

/-- Each black witness after the budget date carries the `p`-clock one wheel east. -/
private theorem cross (law : Recurrence b) {k T p U : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (n : Nat) (old : T + n * p ≤ U)
    (hits : ∀ i, k ≤ i → i < k + n → ∃ t, U ≤ t ∧ b i t = true) :
    Pair b (k + n) U p := by
  suffices h : Pair b (k + n) (T + n * p) p from
    ⟨period_mono h.1 old, period_mono h.2 old⟩
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.succ_mul] at old ⊢
    obtain ⟨l, r⟩ := ih (by omega) (fun i hi hj => hits i hi (by omega))
    obtain ⟨t, ht, black⟩ := hits (k + n) (by omega) (by omega)
    have h := law.2.2 (k + n - 1)
    rw [show k + n - 1 + 1 = k + n by omega, show k + n - 1 + 2 = k + n.succ by omega] at h
    refine ⟨?_, ?_⟩
    · rw [show k + n.succ - 1 = k + n by omega]
      exact period_mono r (by omega)
    · rw [← Nat.add_assoc T]
      exact reset_first_period h l r hp (by omega) black

private def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T + t)

private theorem edgeAt (law : Recurrence b) (root : b 0 0 = true) (t : Nat) : b 0 t = true := by
  induction t with
  | zero => exact root
  | succ t ih => exact (law.1 t).trans ih

private theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using edgeAt law root T, fun i hi => by simp [view, hi]⟩

private theorem view_law (law : Recurrence b) (T : Nat) : Law (view b T) := by
  intro t i
  unfold view
  by_cases neg : i < 0
  · simp [neg, show i - 1 < 0 by omega, show i - 2 < 0 by omega, rule]
  rw [← Nat.add_assoc]
  by_cases zero : i = 0
  · subst i
    simp [law.1, rule]
  by_cases one : i = 1
  · subst i
    simp [law.2.1, rule]
  have eq := law.2.2 (i - 2).toNat (T + t)
  rw [show (i - 2).toNat + 2 = i.toNat by omega, show (i - 2).toNat + 1 = (i - 1).toNat by omega] at eq
  simp only [neg, show ¬i - 1 < 0 by omega, show ¬i - 2 < 0 by omega, ite_false]
  exact eq

private theorem atFrame {k T p : Nat} (pair : Pair b k T p) (hk : 1 ≤ k) :
    Cycles (view b T) k p := by
  intro t
  have h := pair.1 (T + t) (by omega)
  have g := pair.2 (T + t) (by omega)
  unfold view
  rw [← Nat.add_assoc, ← show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega]
  simp only [show ¬(k : Int) < 0 by omega, show ¬(((k - 1 : Nat) : Int) < 0) by omega,
    ite_false, Int.toNat_natCast]
  exact ⟨g, h⟩

/-- A row tile of spatial period `q ≥ 1` cannot persist across two overlapping `2p`-words once
recurring black cells on every intermediate wheel carry the `p`-clock to both endpoints. -/
theorem tile_stop (law : Recurrence b) (root : b 0 0 = true) {k T p q a : Nat}
    (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (start : Pair b k T p) (old : T + (2 * p + q - 1) * p ≤ a)
    (hits : ∀ i, k ≤ i → i < k + 2 * p + q - 1 → ∃ t, a ≤ t ∧ b i t = true)
    (tile : ∀ i, k ≤ i → i + q ≤ k + 2 * p + q - 1 → b i a = b (i + q) a) : False := by
  have get (n : Nat) (fit : n ≤ 2 * p + q - 1) : Cycles (view b a) (k + n : Nat) p :=
    atFrame (cross law hk hp start n
      (by have := Nat.mul_le_mul_right p fit; omega)
      (fun i l r => hits i l (by omega))) (by omega)
  have edge : Edge (view b a) := view_edge law root a
  have eq := locate (view_law law a) (view_law law a) edge edge
    (by omega) hp (get (2 * p + q - 1) (by omega)) (get (2 * p - 1) (by omega))
  have words : SameWord (view b a) (view b a)
      (k + (2 * p + q - 1) : Nat) (k + (2 * p - 1) : Nat) (2 * p) := by
    intro i hi
    let j := k + (2 * p - 1) - i
    have e := tile j (by dsimp [j]; omega) (by dsimp [j]; omega)
    unfold view
    rw [Nat.add_zero,
        show ((k + (2 * p + q - 1) : Nat) : Int) - i = ((j + q : Nat) : Int) by dsimp [j]; omega,
        show ((k + (2 * p - 1) : Nat) : Int) - i = (j : Int) by dsimp [j]; omega]
    simp only [show ¬(j : Int) < 0 by omega, show ¬(((j + q : Nat) : Int) < 0) by omega,
      ite_false, Int.toNat_natCast]
    exact e.symm
  have same := eq words
  omega
end

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30LeftReset
open Rule30RecurrentStrip Rule30RelaxedWindows Rule30RootedWhiteReturns

private theorem liftClock {f : Nat → Bool} {T n m : Nat} (h : PeriodFrom f T (2 ^ n))
    (le : n ≤ m) : PeriodFrom f T (2 ^ m) := by
  intro t ht
  have c := period_mul h (2 ^ (m - n)) t ht
  rwa [← Nat.pow_add, show m - n + n = m by omega] at c

private theorem pullClock {f : Nat → Bool} {p q T : Nat} (hq : 0 < q)
    (base : PeriodFrom f 0 q) (late : PeriodFrom f T p) : PeriodFrom f 0 p := by
  intro t _
  have h := Nat.le_mul_of_pos_right T hq
  rw [← period_mul base T (t + p) (by omega), show t + p + T * q = t + T * q + p by omega,
      late _ (by omega), period_mul base _ _ (by omega)]

private theorem recurrent {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    ∃ d, Recurrence d ∧ d 0 0 = true ∧ PrefixClocks d ∧
      ∀ i, PeriodFrom (d i) 0 (2 ^ i) ∧ ∀ t, 2 ^ i ≤ t → d i t = b i t := by
  let d := fun i t => b i (t + 2 ^ i)
  have shifted (i t m : Nat) (fit : i ≤ m) : d i t = b i (t + 2 ^ m) := by
    have pos := Nat.two_pow_pos i
    have c := liftClock (uniform_period law i) fit (t + 2 ^ i) (by omega)
    have h := uniform_period law i (t + 2 ^ m)
      (by have := Nat.pow_le_pow_right (by decide : 0 < 2) fit; omega)
    rw [show t + 2 ^ m + 2 ^ i = t + 2 ^ i + 2 ^ m by omega, c] at h
    exact h
  have cycle (i : Nat) : PeriodFrom (d i) 0 (2 ^ i) :=
    fun t _ => uniform_period law i (t + 2 ^ i) (by have := Nat.two_pow_pos i; omega)
  refine ⟨d, ⟨?_, ?_, ?_⟩, ?_, ?_,
    fun i => ⟨cycle i, fun t ht => uniform_period law i t (by omega)⟩⟩
  · intro t
    simp only [d, law.1]
  · intro t
    rw [shifted 1 _ 1 (by omega), shifted 0 _ 1 (by omega), shifted 1 t 1 (by omega),
      show t + 1 + 2 ^ 1 = t + 2 ^ 1 + 1 by omega, law.2.1]
  · intro i t
    rw [shifted (i + 2) (t + 1) (i + 2) (by omega), shifted i t (i + 2) (by omega),
        shifted (i + 1) t (i + 2) (by omega), shifted (i + 2) t (i + 2) (by omega),
        show t + 1 + 2 ^ (i + 2) = t + 2 ^ (i + 2) + 1 by omega, law.2.2]
  · exact (law.1 0).trans root
  · exact fun m => ⟨2 ^ m, Nat.two_pow_pos _, fun i hi => liftClock (cycle i) hi⟩

/-- A nonwhite driver resets within `p`. A white driver doubles and pulls back from any eventual `p`-clock. -/
private theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (later : ∃ s, PeriodFrom (b (k + 1)) s p) : Prefix b (k + 1) (T + p) p := by
  intro i hi
  by_cases small : i ≤ k
  · exact period_mono (start i small) (by omega)
  rw [show i = k + 1 by omega]
  have h := law.2.2 (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
  by_cases black : ∃ t, T ≤ t ∧ b k t = true
  · obtain ⟨t, ht, bt⟩ := black
    exact reset_first_period h (start _ (by omega)) (start _ (by omega)) hp ht bt
  · obtain ⟨s, late⟩ := later
    have white (t : Nat) (ht : T ≤ t) : b k t = false := by
      cases c : b k t
      · rfl
      · exact False.elim (black ⟨t, ht, c⟩)
    have dbl : PeriodFrom (b (k + 1)) T (2 * p) :=
      Rule30LeftReset.white_double h (start _ (by omega)) white
    intro t ht
    have bound := Nat.le_mul_of_pos_right s (show 0 < 2 * p by omega)
    rw [← period_mul dbl s (t + p) (by omega), show t + p + s * (2 * p) = t + s * (2 * p) + p by omega,
        late _ (by omega), period_mul dbl _ _ (by omega)]

/-- Either the `p`-clock advances across `n` wheels in `n * p` ticks, or it hits a first clock loss
`w ∈ [k, k + n)` that settles to `false` by `T + (w - k) * p` while `w + 2` settles to `true` by
`T + (w - k + 4) * p`. No dyadic assumption on `p` is required. -/
theorem prefix_or_anchor {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p) (n : Nat) :
    Prefix b (k + n) (T + n * p) p ∨
    ∃ w, k ≤ w ∧ w < k + n ∧
      (∀ t, T + (w - k) * p ≤ t → b w t = false) ∧
      (∀ t, T + (w - k + 4) * p ≤ t → b (w + 2) t = true) := by
  obtain ⟨d, hd, h0, clocks, matchD⟩ := recurrent law root
  have each (i : Nat) : ∃ q, 0 < q ∧ PeriodFrom (d i) 0 q := by
    obtain ⟨q, hq, c⟩ := clocks i
    exact ⟨q, hq, c i (by omega)⟩
  have init (i : Nat) (hi : i ≤ k) : PeriodFrom (d i) 0 p := by
    have hpos := Nat.two_pow_pos i
    apply pullClock (T := T + 2 ^ i) hpos (matchD i).1
    intro t ht
    rw [(matchD i).2 _ (by omega), (matchD i).2 t (by omega), start i hi t (by omega)]
  have carry (m : Nat) (hper : ∀ i, i ≤ k + m → PeriodFrom (d i) 0 p) :
      Prefix b (k + m) (T + m * p) p := by
    have ev (i : Nat) (hi : i ≤ k + m) : ∃ s, PeriodFrom (b i) s p := by
      have hpos := Nat.two_pow_pos i
      refine ⟨2 ^ i, fun t ht => ?_⟩
      rw [← (matchD i).2 _ (by omega), ← (matchD i).2 t ht, hper i hi t (by omega)]
    suffices h : ∀ r, r ≤ m → Prefix b (k + r) (T + r * p) p from h m (Nat.le_refl _)
    intro r
    induction r with
    | zero => intro _; simpa using start
    | succ r ih =>
      intro hr
      rw [Nat.succ_mul, ← Nat.add_assoc T]
      exact periodStep (k := k + r) law (by omega) hp (ih (by omega)) (ev _ (by omega))
  have settle {i U q : Nat} {c : Bool} (hq : 0 < q)
      (per : PeriodFrom (b i) U q) (dc : ∀ t, d i t = c) : ∀ t, U ≤ t → b i t = c := by
    intro t ht
    have le : 2 ^ i ≤ 2 ^ i * q := Nat.le_mul_of_pos_right _ hq
    rw [← period_mul per (2 ^ i) t ht, ← (matchD i).2 (t + 2 ^ i * q) (by omega), dc]
  obtain ⟨w, hw_lo, _, prior, white, anti⟩ := first_clock_loss hd h0 each hp hk init
  by_cases hfar : k + n ≤ w
  · exact Or.inl (carry n (fun i hi => prior i (by omega)))
  · have pw : Prefix b w (T + (w - k) * p) p := by
      have h := carry (w - k) (fun i hi => prior i (by omega))
      rwa [show k + (w - k) = w by omega] at h
    have hw_false : ∀ t, T + (w - k) * p ≤ t → b w t = false :=
      settle hp (pw w (Nat.le_refl _)) white
    have pw2 : Prefix b w (T + (w - k) * p) (2 * p) := by
      intro i hi t ht
      rw [show t + 2 * p = (t + p) + p by omega, pw i hi (t + p) (by omega), pw i hi t ht]
    have ev1 : ∃ s, PeriodFrom (b (w + 1)) s (2 * p) := by
      refine ⟨2 ^ (w + 1), fun t ht => ?_⟩
      rw [← (matchD (w + 1)).2 _ (by omega), ← (matchD (w + 1)).2 t ht,
          show t + 2 * p = (t + p) + p by omega, anti (t + p), anti t, Bool.not_not]
    have blackTick : ∃ t0, d (w + 1) t0 = true := by
      cases h : d (w + 1) 0 with
      | true => exact ⟨0, h⟩
      | false => exact ⟨0 + p, by rw [anti 0, h]; rfl⟩
    obtain ⟨t0, ht0⟩ := blackTick
    have latch : ∀ r, d (w + 2) (t0 + 1 + r) = true := by
      intro r
      induction r with
      | zero => simp [hd.2.2, white, ht0]
      | succ r ih =>
        rw [show t0 + 1 + (r + 1) = (t0 + 1 + r) + 1 by omega, hd.2.2, white, ih]
        simp
    obtain ⟨q2, hq2, hper2⟩ := each (w + 2)
    have d2_true : ∀ u, d (w + 2) u = true := by
      intro u
      have le : t0 + 1 ≤ (t0 + 1) * q2 := Nat.le_mul_of_pos_right _ hq2
      have e := latch (u + (t0 + 1) * q2 - (t0 + 1))
      rwa [show t0 + 1 + (u + (t0 + 1) * q2 - (t0 + 1)) = u + (t0 + 1) * q2 by omega,
           period_mul hper2 _ u (Nat.zero_le _)] at e
    have ev2 : ∃ s, PeriodFrom (b (w + 2)) s (2 * p) := by
      refine ⟨2 ^ (w + 2), fun t ht => ?_⟩
      rw [← (matchD (w + 2)).2 _ (by omega), ← (matchD (w + 2)).2 t ht, d2_true, d2_true]
    have p1 := periodStep law (by omega : 1 ≤ w) (by omega : 0 < 2 * p) pw2 ev1
    have p2 := periodStep law (by omega : 1 ≤ w + 1) (by omega : 0 < 2 * p) p1 ev2
    have hw_true : ∀ t, T + (w - k + 4) * p ≤ t → b (w + 2) t = true := by
      have p2' : PeriodFrom (b (w + 2)) (T + (w - k + 4) * p) (2 * p) := by
        have h := p2 (w + 2) (Nat.le_refl _)
        rwa [show T + (w - k) * p + 2 * p + 2 * p = T + (w - k + 4) * p by
          rw [Nat.add_mul]; omega] at h
      exact settle (by omega : 0 < 2 * p) p2' d2_true
    exact Or.inr ⟨w, hw_lo, by omega, hw_false, hw_true⟩

/-- Gain `g` wheels if all first losses at exponent `e` have gap at least `g`. -/
private def Gap (e g : Nat) : Prop :=
  ∀ {d : Nat → Nat → Bool} {a b : Nat}, Recurrence d → PrefixClocks d →
    FirstLoss d a e → NextWhite d a b → a + g ≤ b

private theorem nextClock {d : Nat → Nat → Bool} {k e g : Nat}
    (law : Recurrence d) (root : d 0 0 = true) (clocks : PrefixClocks d)
    (hk : 1 ≤ k) (start : Clock d k (2 ^ e)) (gap : Gap e g) :
    Clock d (k + g) (2 ^ (e + 1)) := by
  have each (i : Nat) : ∃ p, 0 < p ∧ PeriodFrom (d i) 0 p := by
    obtain ⟨p, h, c⟩ := clocks i
    exact ⟨p, h, c i (by omega)⟩
  obtain ⟨a, _, _, prior, white, flip⟩ := first_clock_loss law root each (Nat.two_pow_pos e) hk start
  have loss : FirstLoss d a e := by
    refine ⟨prior, ?_, white, flip⟩
    obtain ⟨u, c, minimal⟩ := dyadic_prefix_clock law root each a
    have ue : e ≤ u := by
      apply Nat.le_of_not_gt
      intro less
      have h := law.2.2 (a - 1)
      rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at h
      have w : PeriodFrom (d (a + 1)) 0 (2 ^ (u + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Rule30LeftReset.white_double h (c (a - 1) (by omega)) (fun t _ => white t)
      have bad := liftClock w (show u + 1 ≤ e by omega) 0 (by omega)
      rw [flip] at bad
      cases x : d (a + 1) 0 <;> rw [x] at bad <;> contradiction
    exact fun q hq ok => Nat.le_trans (Nat.pow_le_pow_right (by decide) ue) (minimal q hq ok)
  obtain ⟨b, nxt⟩ := exists_next_white law root clocks a
  have fit := gap law clocks loss nxt
  have child : PeriodFrom (d (a + 1)) 0 (2 ^ (e + 1)) := by
    intro t _
    rw [Nat.pow_succ, show t + 2 ^ e * 2 = t + 2 ^ e + 2 ^ e by omega, flip, flip, Bool.not_not]
  intro i hi
  by_cases small : i ≤ a
  · exact liftClock (prior i small) (by omega)
  · exact Rule30DoublingLanes.period_between_whites law clocks loss.white child nxt i
      (by omega) (by omega)

private theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2 ^ e)) (gap : Gap e g) :
    Prefix b (k + g) (T + g * 2 ^ (e + 1)) (2 ^ (e + 1)) := by
  obtain ⟨d, hd, h0, clocks, matchD⟩ := recurrent law root
  have init : Clock d k (2 ^ e) := by
    intro i hi
    apply pullClock (T := T + 2 ^ i) (Nat.two_pow_pos i) (matchD i).1
    intro t ht
    have := Nat.two_pow_pos i
    have := Nat.two_pow_pos e
    rw [(matchD i).2 _ (by omega), (matchD i).2 t (by omega), start i hi t (by omega)]
  have c := nextClock hd h0 clocks hk init gap
  have final (i : Nat) (hi : i ≤ k + g) : ∃ s, PeriodFrom (b i) s (2 ^ (e + 1)) := by
    refine ⟨2 ^ i, fun t ht => ?_⟩
    have := Nat.two_pow_pos (e + 1)
    rw [← (matchD i).2 _ (by omega), ← (matchD i).2 t ht, c i hi t (by omega)]
  suffices h : ∀ n, n ≤ g → Prefix b (k + n) (T + n * 2 ^ (e + 1)) (2 ^ (e + 1)) from h g (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    simpa using (show Prefix b k T (2 ^ (e + 1)) from fun i hi => liftClock (start i hi) (by omega))
  | succ n ih =>
    intro hn
    rw [Nat.succ_mul, ← Nat.add_assoc T]
    exact periodStep (k := k + n) law (by omega) (Nat.two_pow_pos _) (ih (by omega)) (final _ (by omega))
end

section
/-! Gap certificates at widths 24 and 26 for `pairedGapExclude`, checked by the kernel with
shallow halving so in-process verification stays within a 4 MB thread stack. -/
open Rule30FirstLossBounds

private noncomputable def halvingPack (d : Nat) : (Nat → Bool) → Nat → Nat :=
  Nat.rec (motive := fun _ => (Nat → Bool) → Nat → Nat) bpack
    (fun _ ih f n => ih f (n / 2) ||| (ih (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))) d

private theorem halvingPack_eq (d : Nat) :
    ∀ (f : Nat → Bool) (n : Nat), halvingPack d f n = bpack f n := by
  induction d with
  | zero => intro f n; rfl
  | succ d ih =>
    intro f n
    change halvingPack d f (n / 2) ||| (halvingPack d (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))
      = bpack f n
    rw [ih, ih]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, testBit_bpack, Nat.testBit_shiftLeft, testBit_bpack, testBit_bpack]
    by_cases hj : j < n / 2
    · simp [hj, show j < n by omega, show ¬(n / 2 ≤ j) by omega]
    · have h1 : n / 2 ≤ j := by omega
      have h2 : n / 2 + (j - n / 2) = j := by omega
      by_cases hjn : j < n
      · have h3 : j - n / 2 < n - n / 2 := by omega
        simp [hj, h1, h2, h3, hjn]
      · have h3 : ¬(j - n / 2 < n - n / 2) := by omega
        simp [hj, h1, h2, h3, hjn]

private noncomputable def halvingPlanes (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := halvingPack 16 (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B) (fun _ st => stepPlanesNat nw B allB st) k

private theorem halvingPlanes_eq : @halvingPlanes = @runPlanesNat := by
  funext R k
  simp only [halvingPlanes, runPlanesNat, halvingPack_eq]

private noncomputable def shallowExclude (K r1 r2 p0 e0 : Nat) : Bool :=
  decide (3 ≤ K) && decide (K ≤ 26) && decide (e0 ≤ p0) &&
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (matPow2Nat m M p0) (matPow2Nat m M (p0 + 1)) &&
    natAll (p0 + 1) (fun e =>
      decide (e < e0) ||
        natAll m (fun i =>
          let idx := listGetD P2 i
          let swapped := (idx % s) * s + (idx / s)
          natAll m (fun j =>
            !(Nat.beq (listGetD P2 j) swapped) ||
              !((matPow2Nat m M e).testBit (i * m + j)))))

private theorem shallowExclude_eq : @shallowExclude = @pairedGapExclude := by
  funext K r1 r2 p0 e0
  unfold shallowExclude pairedGapExclude
  rw [halvingPlanes_eq]

private noncomputable def gapStages (K r1 r2 : Nat) : Bool :=
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (st % 3) (st % 3) && Nat.beq (live1 % 3) (live1 % 3) && Nat.beq s s &&
    Nat.beq (posMap % 3) (posMap % 3) && Nat.beq (live2 % 3) (live2 % 3) && Nat.beq m m &&
    Nat.beq (M % 3) (M % 3)

private theorem exclude_of_staged {K r1 r2 p0 e0 : Nat}
    (h : (gapStages K r1 r2 && shallowExclude K r1 r2 p0 e0) = true) :
    pairedGapExclude K r1 r2 p0 e0 = true := by
  rw [← shallowExclude_eq]
  exact (Bool.and_eq_true _ _ ▸ h).2

set_option maxRecDepth 250000
set_option maxHeartbeats 3200000
set_option Elab.async false

private theorem gap24 : pairedGapExclude 24 12 5 0 0 = true := exclude_of_staged (by decide +kernel)
private theorem gap26 : pairedGapExclude 26 10 2 2 0 = true := exclude_of_staged (by decide +kernel)

private theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 := by
  intro d a b law clocks loss next
  have h := firstLoss_gap_ge_23_of_two_le law clocks (by omega) loss next
  have h24 := pairedGapExclude_sound law clocks gap24 (Nat.zero_le _) loss next
  have h26 := pairedGapExclude_sound law clocks gap26 (Nat.zero_le _) loss next
  by_cases odd : (b - a) % 2 = 1
  · have := odd_gap_ge_two_mul_add_five law clocks loss next odd
    omega
  · omega
end

section
open Rule30Diagonals Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30FourFrontsBase Rule30FourFronts
open Rule30FourLeftSides Rule30Prize

def depth (n : Nat) : Nat := 87866 + 23 * n + 5 * (n - 8)
def onset (p : Nat) : Nat := 176679 + 56 * p

private theorem initialClock {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    Prefix b 87866 177575 16 := by
  obtain ⟨s, hs, h⟩ := forced_front_four_uniform law root
  have useStrip (v : Nat) (returns : Rule30UniversalLeftSide.rowAt 87867 v 16 = v)
      (eq : OnStrip b v s 177560 87866) : Prefix b 87866 177575 16 := by
    intro i hi t ht
    have u := eq i hi (t - s) (by omega)
    have w := eq i hi (t - s + 16) (by omega)
    rw [show t - s + 16 + s = t + 16 by omega, Sp_add_mul returns i (t - s) 1] at w
    rw [show t - s + s = t by omega] at u
    exact w.trans u.symm
  rcases h with h | h | h | h
  · exact useStrip _ A0_return h
  · exact useStrip _ A1_return h
  · exact useStrip _ B0_return h
  · exact useStrip _ B1_return h

private theorem boundary {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) (n : Nat) :
    Prefix b (depth n) (onset (2 ^ (4 + n))) (2 ^ (4 + n)) := by
  induction n with
  | zero => exact initialClock law root
  | succ n ih =>
    have bound : 1 ≤ depth n := by unfold depth; omega
    have step (g : Nat) (size : g ≤ 28) (de : depth (n + 1) = depth n + g)
        (h : Gap (4 + n) g) : Prefix b (depth (n + 1)) (onset (2 ^ (4 + (n + 1)))) (2 ^ (4 + (n + 1))) := by
      have z := advance law root bound ih h
      intro i hi
      rw [de] at hi
      apply period_mono (z i hi)
      have mul := Nat.mul_le_mul_right (2 ^ (4 + n + 1)) size
      unfold onset
      rw [show 4 + (n + 1) = 4 + n + 1 by omega, Nat.pow_succ]
      rw [Nat.pow_succ] at mul
      omega
    by_cases large : 8 ≤ n
    · exact step 28 (by omega) (by unfold depth; omega) (gap28 (by omega))
    · apply step 23 (by omega) (by unfold depth; omega)
      intro d a b' hd clocks loss next
      exact Rule30FirstLossBounds.firstLoss_gap_ge_23_of_two_le hd clocks (by omega) loss next
end

/-! ### Moving-edge backward alternating erosion and logarithmic black-run bounds -/

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30EdgeLocation
open Rule30Diagonals Rule30FiniteDiagonals Rule30Prize

private def altAt (p u t : Nat) : Bool := decide ((u + t) % 2 = p % 2)

private theorem altAt_self (m a r : Nat) : altAt (m + a) (m + r) (a + r) = true := by
  unfold altAt
  exact decide_eq_true (by omega)

private theorem altAt_two_u (p u t : Nat) : altAt p (u + 2) t = altAt p u t := by
  unfold altAt
  rw [show (u + 2 + t) % 2 = (u + t) % 2 by omega]

private theorem altAt_flip (p u1 t1 u2 t2 : Nat) (h : (u1 + t1) % 2 ≠ (u2 + t2) % 2) :
    altAt p u1 t1 = !altAt p u2 t2 := by
  unfold altAt
  by_cases h2 : (u2 + t2) % 2 = p % 2
  · rw [decide_eq_true h2, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h2, decide_eq_true (by omega)]; rfl

private theorem altAt_same (p u1 t1 u2 t2 : Nat) (h : (u1 + t1) % 2 = (u2 + t2) % 2) :
    altAt p u1 t1 = altAt p u2 t2 := by
  unfold altAt; rw [h]

private theorem black_row_at_a {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L : Nat} (hLm : L ≤ m + 1) (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    ∀ u, m + 1 - L ≤ u → u ≤ m → b u a = altAt (m + a) u a := by
  have tri : ∀ d, d < L → ∀ r, d + r < L →
      b (m + r - d) (a + r) = altAt (m + a) (m + r - d) (a + r) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd r hdr
      match d with
      | 0 =>
        simpa [altAt_self] using run r (by omega)
      | 1 =>
        have step := law.2.2 (m + r - 1) (a + r)
        rw [show m + r - 1 + 1 = m + r by omega,
            show m + r - 1 + 2 = m + (r + 1) by omega,
            show a + r + 1 = a + (r + 1) by omega,
            run r (by omega), run (r + 1) (by omega)] at step
        have hpar : altAt (m + a) (m + r - 1) (a + r) = false := by
          rw [altAt_flip (m + a) (m + r - 1) (a + r) (m + r) (a + r) (by omega), altAt_self]
          rfl
        rw [hpar]
        revert step
        cases b (m + r - 1) (a + r) <;> cases b (m + (r + 1)) (a + r) <;> decide
      | d' + 2 =>
        let j := m + r - (d' + 2)
        have step := law.2.2 j (a + r)
        have hj1 : j + 1 = m + r - (d' + 1) := by dsimp [j]; omega
        have hj2 : j + 2 = m + r - d' := by dsimp [j]; omega
        have hj2' : j + 2 = m + (r + 1) - (d' + 1) := by dsimp [j]; omega
        have v_out : b (j + 2) (a + r + 1) = altAt (m + a) (j + 2) (a + r + 1) := by
          rw [hj2', show a + r + 1 = a + (r + 1) by omega]
          exact ih (d' + 1) (by omega) (by omega) (r + 1) (by omega)
        have v1 : b (j + 1) (a + r) = altAt (m + a) (j + 1) (a + r) := by
          rw [hj1]; exact ih (d' + 1) (by omega) (by omega) r (by omega)
        have v2 : b (j + 2) (a + r) = altAt (m + a) (j + 2) (a + r) := by
          rw [hj2]; exact ih d' (by omega) (by omega) r (by omega)
        rw [v_out, v1, v2,
            altAt_flip (m + a) (j + 1) (a + r) j (a + r) (by omega),
            altAt_same (m + a) (j + 2) (a + r) j (a + r) (by omega),
            altAt_flip (m + a) (j + 2) (a + r + 1) j (a + r) (by omega)] at step
        revert step
        cases b j (a + r) <;> cases altAt (m + a) j (a + r) <;> decide
  intro u hlo hhi
  have h := tri (m - u) (by omega) 0 (by omega)
  rw [show m + 0 - (m - u) = u by omega] at h
  exact h

private theorem undo_rec {b : Nat → Nat → Bool} (law : Recurrence b) (j t : Nat) :
    b j t = xor (b (j + 2) (t + 1)) (b (j + 1) t || b (j + 2) t) := by
  rw [law.2.2 j t]
  cases b j t <;> cases b (j + 1) t <;> cases b (j + 2) t <;> rfl

private theorem erode_row {b : Nat → Nat → Bool} (law : Recurrence b) {p t A B : Nat}
    (hA : 2 ≤ A) (hAB : A + 3 ≤ B)
    (row : ∀ u, A ≤ u → u ≤ B → b u (t + 1) = altAt p u (t + 1)) :
    ∀ u, A - 2 ≤ u → u ≤ B - 5 → b u t = altAt p u t := by
  have e2 := undo_rec law (B - 2) t
  have e3 := undo_rec law (B - 3) t
  have e4 := undo_rec law (B - 4) t
  have e5 := undo_rec law (B - 5) t
  rw [show B - 2 + 1 = B - 1 by omega, show B - 2 + 2 = B by omega,
      row B (by omega) (by omega),
      altAt_same p B (t + 1) (B - 5) t (by omega)] at e2
  rw [show B - 3 + 1 = B - 2 by omega, show B - 3 + 2 = B - 1 by omega,
      row (B - 1) (by omega) (by omega),
      altAt_flip p (B - 1) (t + 1) (B - 5) t (by omega)] at e3
  rw [show B - 4 + 1 = B - 3 by omega, show B - 4 + 2 = B - 2 by omega,
      row (B - 2) (by omega) (by omega),
      altAt_same p (B - 2) (t + 1) (B - 5) t (by omega)] at e4
  rw [show B - 5 + 1 = B - 4 by omega, show B - 5 + 2 = B - 3 by omega,
      row (B - 3) (by omega) (by omega),
      altAt_flip p (B - 3) (t + 1) (B - 5) t (by omega)] at e5
  have b5 : b (B - 5) t = altAt p (B - 5) t := by
    rw [e5, e4, e3, e2]
    generalize altAt p (B - 5) t = zv
    generalize b (B - 1) t = u1
    generalize b B t = u0
    cases zv <;> cases u1 <;> cases u0 <;> rfl
  intro u hlo hhi
  by_cases heq5 : u = B - 5
  · subst u; exact b5
  have e6 := undo_rec law (B - 6) t
  rw [show B - 6 + 1 = B - 5 by omega, show B - 6 + 2 = B - 4 by omega,
      row (B - 4) (by omega) (by omega),
      altAt_same p (B - 4) (t + 1) (B - 5) t (by omega)] at e6
  have b6 : b (B - 6) t = altAt p (B - 6) t := by
    rw [altAt_flip p (B - 6) t (B - 5) t (by omega), e6, b5, e4, e3, e2]
    generalize altAt p (B - 5) t = zv
    generalize b (B - 1) t = u1
    generalize b B t = u0
    cases zv <;> cases u1 <;> cases u0 <;> rfl
  have walk : ∀ n, n + A ≤ B - 4 →
      b (B - 6 - n) t = altAt p (B - 6 - n) t ∧
      b (B - 5 - n) t = altAt p (B - 5 - n) t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using b6, by simpa using b5⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, by rwa [show B - 5 - (n + 1) = B - 6 - n by omega]⟩
      have step := undo_rec law (B - 6 - (n + 1)) t
      rw [show B - 6 - (n + 1) + 1 = B - 6 - n by omega,
          show B - 6 - (n + 1) + 2 = B - 5 - n by omega,
          row (B - 5 - n) (by omega) (by omega), h1, h2,
          altAt_same p (B - 6 - n) t (B - 5 - n) (t + 1) (by omega),
          altAt_flip p (B - 5 - n) t (B - 5 - n) (t + 1) (by omega)] at step
      rw [step, altAt_flip p (B - 6 - (n + 1)) t (B - 5 - n) (t + 1) (by omega)]
      cases altAt p (B - 5 - n) (t + 1) <;> decide
  have h := (walk (B - 6 - u) (by omega)).1
  rwa [show B - 6 - (B - 6 - u) = u by omega] at h

private theorem black_rewind {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L s : Nat} (hs : s ≤ a) (hL : 3 * s + 1 ≤ L) (hm : L + 2 * s ≤ m + 1)
    (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    ∀ u, m + 1 - L - 2 * s ≤ u → u ≤ m - 5 * s → b u (a - s) = altAt (m + a) u (a - s) := by
  induction s with
  | zero =>
    simpa using black_row_at_a law (by omega) run
  | succ s ih =>
    intro u hlo hhi
    have prev := ih (by omega) (by omega) (by omega)
    exact erode_row law (A := m + 1 - L - 2 * s) (B := m - 5 * s) (t := a - (s + 1))
      (by omega) (by omega)
      (fun j hj1 hj2 => by rw [show a - (s + 1) + 1 = a - s by omega]; exact prev j hj1 hj2)
      u (by omega) (by omega)

private theorem black_at_white_even {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L w U : Nat} (hwm : w ≤ m) (hage : 5 * U + (m - w) ≤ 5 * a)
    (heven : ((m - w) % 5) % 2 = 0)
    (white : ∀ t, U ≤ t → b w t = false)
    (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    L ≤ 3 * ((m - w) / 5) + (m - w) % 5 := by
  let s := (m - w) / 5
  let r := (m - w) % 5
  apply Nat.le_of_not_lt
  intro hlt
  let L0 := 3 * s + r + 1
  have hrew := black_rewind law (a := a) (m := m) (L := L0) (s := s)
    (by dsimp [s]; omega) (by dsimp [L0]; omega) (by dsimp [L0, s, r]; omega)
    (fun i hi => run i (by dsimp [L0] at hi; omega))
  have atW := hrew w (by dsimp [L0, s, r]; omega) (by dsimp [s, r]; omega)
  have htrue : altAt (m + a) w (a - s) = true := by
    unfold altAt
    exact decide_eq_true (by dsimp [s, r] at heven ⊢; omega)
  rw [white (a - s) (by dsimp [s]; omega), htrue] at atW
  exact Bool.false_ne_true atW

/-- A `p`-periodic prefix through wheel `k ≥ 1` limits any black run of length `L` starting at
moving-edge distance `m ≥ k + 4p` at age `a` to `5L + 3k ≤ 3m + 16`. No dyadic assumption on `p`
is needed. -/
theorem black_run_of_prefix {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 3 * k ≤ 3 * m + 16 := by
  let J := k + 4 * p
  rcases prefix_or_anchor law root hk hp start (4 * p) with prefJ | ⟨w, hw_lo, hw_hi, hw_false, _⟩
  · let s := (m - J) / 5
    let r := (m - J) % 5
    have htau : T + 4 * p * p ≤ a - s := by dsimp [s, J]; omega
    have hL : L ≤ 3 * s + r + 2 * p + 1 := by
      apply Nat.le_of_not_lt
      intro hlt
      let L0 := 3 * s + r + 2 * p + 2
      have hrew := black_rewind law (a := a) (m := m) (L := L0) (s := s)
        (by dsimp [s, J]; omega) (by dsimp [L0]; omega) (by dsimp [L0, s, r, J]; omega)
        (fun i hi => run i (by dsimp [L0] at hi; omega))
      let tau := a - s
      have cycJ : Cycles (view b tau) (J : Nat) p :=
        atFrame ⟨period_mono (prefJ (J - 1) (by dsimp [J]; omega)) htau,
                 period_mono (prefJ J (by dsimp [J]; omega)) htau⟩ (by dsimp [J]; omega)
      have cycJ2 : Cycles (view b tau) ((J - 2 : Nat) : Int) p :=
        atFrame ⟨period_mono (prefJ (J - 2 - 1) (by dsimp [J]; omega)) htau,
                 period_mono (prefJ (J - 2) (by dsimp [J]; omega)) htau⟩ (by dsimp [J]; omega)
      have words : SameWord (view b tau) (view b tau) (J : Nat) ((J - 2 : Nat) : Int) (2 * p) := by
        intro i hi
        let j := J - 2 - i
        have e1 := hrew j (by dsimp [j, L0, s, r, J]; omega) (by dsimp [j, s, r, J]; omega)
        have e2 := hrew (j + 2) (by dsimp [j, L0, s, r, J]; omega) (by dsimp [j, s, r, J]; omega)
        unfold view
        rw [Nat.add_zero,
            show ((J : Nat) : Int) - i = ((j + 2 : Nat) : Int) by dsimp [j, J]; omega,
            show ((J - 2 : Nat) : Int) - i = (j : Int) by dsimp [j, J]; omega]
        simp only [show ¬(j : Int) < 0 by omega, show ¬(((j + 2 : Nat) : Int) < 0) by omega,
          ite_false, Int.toNat_natCast]
        change b (j + 2) tau = b j tau
        rw [e1, e2, altAt_two_u]
      have edge := view_edge law root tau
      have eq := locate (view_law law tau) (view_law law tau) edge edge
        (by dsimp [J]; omega) hp cycJ cycJ2 words
      dsimp [J] at eq
      omega
    dsimp [s, r, J] at hL
    omega
  · let s := (m - w) / 5
    let r := (m - w) % 5
    have hmul : (w - k) * p ≤ 4 * p * p :=
      Nat.mul_le_mul_right p (show w - k ≤ 4 * p by omega)
    by_cases hev : r % 2 = 0
    · have hbound := black_at_white_even law (a := a) (m := m) (L := L) (w := w)
        (U := T + (w - k) * p) (by omega) (by omega) hev hw_false run
      dsimp [s, r] at hev hbound
      omega
    · by_cases hL0 : L = 0
      · subst L; omega
      · have hr_lt : r < 4 := by dsimp [r] at hev ⊢; omega
        have hev' : (((m + 1) - w) % 5) % 2 = 0 := by dsimp [r] at hr_lt hev; omega
        have hbound := black_at_white_even law (a := a + 1) (m := m + 1) (L := L - 1) (w := w)
          (U := T + (w - k) * p) (by omega) (by omega) hev' hw_false
          (fun i hi => by
            rw [show m + 1 + i = m + (i + 1) by omega, show a + 1 + i = a + (i + 1) by omega]
            exact run (i + 1) (by omega))
        dsimp [s, r] at hr_lt hbound
        omega

/-- Equal prefixes through wheel `k` at ticks `T` and `T + p` (`p ≥ 1`) suffice for the black-run
bound `5L + 3k ≤ 3m + 16`. -/
theorem black_run_of_return {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (ret : ∀ j, j ≤ k → b j (T + p) = b j T)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 3 * k ≤ 3 * m + 16 := by
  have step : ∀ n, ∀ j, j ≤ k → b j (T + n + p) = b j (T + n) := by
    intro n
    induction n with
    | zero => intro j hj; simpa using ret j hj
    | succ n ih =>
      intro j hj
      match j with
      | 0 => rw [edgeAt law root, edgeAt law root]
      | 1 =>
        rw [show T + (n + 1) + p = (T + n + p) + 1 by omega,
            show T + (n + 1) = (T + n) + 1 by omega,
            law.2.1, law.2.1, ih 0 (by omega), ih 1 (by omega)]
      | j' + 2 =>
        rw [show T + (n + 1) + p = (T + n + p) + 1 by omega,
            show T + (n + 1) = (T + n) + 1 by omega,
            law.2.2, law.2.2, ih j' (by omega), ih (j' + 1) (by omega), ih (j' + 2) (by omega)]
  have pref : Prefix b k T p := fun i hi t ht => by
    simpa [show T + (t - T) + p = t + p by omega, show T + (t - T) = t by omega] using
      step (t - T) i hi
  exact black_run_of_prefix law root hk hp pref age width run

/-- Reverse form: a black run exceeding `3m + 16 - 3k` forces a prefix mismatch between `T` and `T + p`. -/
theorem black_forced_disagreement {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true)
    (long : 3 * m + 16 < 5 * L + 3 * k) :
    ∃ j, j ≤ k ∧ b j (T + p) ≠ b j T := by
  apply Classical.byContradiction
  intro none
  have ret : ∀ j, j ≤ k → b j (T + p) = b j T := fun j hj =>
    Classical.byContradiction fun ne => none ⟨j, hj, ne⟩
  have h := black_run_of_return law root hk hp ret age width run
  omega

private theorem black_geometric {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {a m L : Nat} (hm_lo : a ≤ 2 * m)
    (hwin : (262144 ≤ a ∧ m ≤ a) ∨ (300000 ≤ a ∧ m ≤ 2 * a))
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * m := by
  have ha_pos : 262144 ≤ a := by rcases hwin with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hlog : 18 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha_pos
  by_cases h18 : a.log2 = 18
  · have ha_hi : a < 524288 := by
      apply Nat.lt_of_not_ge
      intro hge
      have : 19 ≤ a.log2 := (Nat.le_log2 (by omega)).2 hge
      omega
    have pref := boundary law root 2
    have h := black_run_of_prefix law root (k := depth 2) (T := onset 64) (p := 64)
      (by unfold depth; omega) (by decide) pref
      (by unfold depth onset; rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by unfold depth; omega) run
    unfold depth at h
    omega
  · have hlog19 : 19 ≤ a.log2 := by omega
    let n := (a.log2 - 12) / 2
    have hn3 : 3 ≤ n := by dsimp [n]; omega
    let p := 2 ^ (4 + n)
    have hp128 : 128 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n]; omega : 7 ≤ 4 + n)
    have fit : 12 + 2 * n ≤ a.log2 := by dsimp [n]; omega
    have hpow : 16 * (p * p) ≤ a := by
      have h1 : 2 ^ (12 + 2 * n) ≤ a := (Nat.le_log2 (by omega)).1 fit
      have h2 : 2 ^ (12 + 2 * n) = 16 * (p * p) := by
        dsimp [p]
        rw [show 12 + 2 * n = 4 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
      rwa [← h2]
    have sq : 128 * p ≤ p * p := Nat.mul_le_mul_right p hp128
    have pref : Prefix b (depth n) (onset p) p := boundary law root n
    have ns : n ≤ p := by
      have := Nat.lt_two_pow_self (n := 4 + n)
      dsimp [p]; omega
    have hage_p : 5 * (onset p + 4 * p * p) + m ≤ 5 * a + depth n := by
      by_cases hn3_eq : n = 3
      · have ha19 : 524288 ≤ a := by
          have := (Nat.le_log2 (by omega : a ≠ 0)).1 hlog19
          omega
        have hp_eq : p = 128 := by dsimp [p]; rw [hn3_eq]
        rw [hp_eq, hn3_eq]
        unfold depth onset
        rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have hp256 : 256 ≤ p :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n] at hn3_eq ⊢; omega : 8 ≤ 4 + n)
        have sq256 : 256 * p ≤ p * p := Nat.mul_le_mul_right p hp256
        unfold depth onset
        rw [Nat.mul_assoc 4 p p]
        rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h := black_run_of_prefix law root (k := depth n) (T := onset p) (p := p)
      (by unfold depth; omega) (Nat.two_pow_pos _) pref hage_p
      (by unfold depth; omega) run
    dsimp [depth, n] at h
    omega

/-- Uniform `O(log a)` black-run margin across every left-bounded configuration (`m ≤ a` from
`a ≥ 262,144`, and `m ≤ 2a` from `a ≥ 300,000`, whenever `a ≤ 2m`). -/
theorem every_column_black {x : Int → Bool} {lo i : Int} (left : ∀ j, j < lo → x j = false)
    (black : x lo = true) {a m L : Nat} (whereAt : (m : Int) = a + i - lo)
    (hm_lo : a ≤ 2 * m)
    (hwin : (262144 ≤ a ∧ m ≤ a) ∨ (300000 ≤ a ∧ m ≤ 2 * a))
    (run : ∀ t, t < L → Rule30Realization.evol x (a + t) i = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * m := by
  have root : Ld x lo 0 0 = true := by simpa [Ld, Rule30Realization.evol] using black
  apply black_geometric (Ld_recurrence left) root hm_lo hwin
  intro t ht
  unfold Ld
  rw [show lo - ↑(a + t : Nat) + ↑(m + t : Nat) = i by omega]
  exact run t ht

/-- Logarithmic black-run margin at the centre of the single seed (`a ≥ 262,144`), upgrading
`Rule30WhiteSpacing.black_run_loglog_spaced` from `O(log log a)` to `42⌊log₂ a⌋`. -/
theorem seed_black_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → center (a + i) = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * a := by
  have law : Recurrence D :=
    ⟨by intro t; rw [D_zero, D_zero], by intro t; rw [D_one, D_zero]; rfl, D_step⟩
  apply black_geometric law (D_zero 0) (by omega) (Or.inl ⟨ha, Nat.le_refl _⟩)
  intro i hi
  unfold D
  rw [Int.sub_self]
  exact run i hi
end

/-! ### Coupled nonconstant periodic centre windows via `tile_stop` -/

section
open Rule30Jen Rule30Realization Rule30Diagonals Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30Ether Rule30EtherThree Rule30PeriodFourSkeleton

private theorem evol_add_local (c : Int → Bool) (s : Nat) : ∀ (t : Nat) (p : Int),
    evol (evol c s) t p = evol c (s + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (evol c s) t (p - 1)) (evol (evol c s) t p) (evol (evol c s) t (p + 1)) =
      evol c (s + (t + 1)) p
    rw [evol_add_local c s t (p - 1), evol_add_local c s t p, evol_add_local c s t (p + 1),
        show s + (t + 1) = (s + t) + 1 by omega]
    rfl

private theorem evol_step_local (c : Int → Bool) (t : Nat) (p : Int) :
    evol c (t + 1) p = rule (evol c t (p - 1)) (evol c t p) (evol c t (p + 1)) := rfl

private theorem evol_left_local (c : Int → Bool) (t : Nat) (p : Int) :
    evol c t (p - 1) = xor (evol c (t + 1) p) (evol c t p || evol c t (p + 1)) := by
  rw [evol_step_local]
  cases evol c t (p - 1) <;> cases evol c t p <;> cases evol c t (p + 1) <;> rfl

private theorem west_agree {c1 c2 : Int → Bool} {H : Nat}
    (h0 : ∀ t, t ≤ H → evol c1 t 0 = evol c2 t 0)
    (h1 : ∀ t, t < H → evol c1 t (-1) = evol c2 t (-1)) :
    ∀ (d t : Nat), t + d ≤ H → evol c1 t (-(d : Int)) = evol c2 t (-(d : Int)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t htd
    match d with
    | 0 => simpa using h0 t (by omega)
    | 1 => simpa using h1 t (by omega)
    | m + 2 =>
      rw [show -((m + 2 : Nat) : Int) = -((m + 1 : Nat) : Int) - 1 by omega,
          evol_left_local, evol_left_local,
          show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega,
          ih (m + 1) (by omega) (t + 1) (by omega),
          ih (m + 1) (by omega) t (by omega),
          ih m (by omega) t (by omega)]

private theorem ether_clock_budget {T : Nat} (hT : 262144 ≤ T) :
    ∃ n : Nat,
      let B := 2 ^ (4 + n)
      onset B + (2 * B + 11) * B ≤ T ∧
      depth n + 2 * B + 11 ≤ T ∧
      14 * T.log2 + 87672 ≤ depth n := by
  have hlog : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 hT
  by_cases h18 : T.log2 = 18
  · refine ⟨3, by unfold onset; omega, by unfold depth; omega, by unfold depth; omega⟩
  · have hlog19 : 19 ≤ T.log2 := by omega
    let n := (T.log2 - 10) / 2
    refine ⟨n, ?_, ?_, ?_⟩
    · by_cases hn4 : n = 4
      · have h524 : 524288 ≤ T := by
          have := (Nat.le_log2 (by omega : T ≠ 0)).1 hlog19
          omega
        rw [hn4]; unfold onset; omega
      · have hn5 : 5 ≤ n := by dsimp [n] at hn4 ⊢; omega
        let B := 2 ^ (4 + n)
        have hB : 512 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ 4 + n)
        have fit : 10 + 2 * n ≤ T.log2 := by dsimp [n]; omega
        have hpow : 4 * (B * B) ≤ T := by
          have h1 : 2 ^ (10 + 2 * n) ≤ T := (Nat.le_log2 (by omega)).1 fit
          have h2 : 2 ^ (10 + 2 * n) = 4 * (B * B) := by
            dsimp [B]
            rw [show 10 + 2 * n = 2 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
          rwa [← h2]
        have sq : 512 * B ≤ B * B := Nat.mul_le_mul_right B hB
        change onset B + (2 * B + 11) * B ≤ T
        unfold onset
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
    · by_cases hn4 : n = 4
      · have h524 : 524288 ≤ T := by
          have := (Nat.le_log2 (by omega : T ≠ 0)).1 hlog19
          omega
        rw [hn4]; unfold depth; omega
      · have hn5 : 5 ≤ n := by dsimp [n] at hn4 ⊢; omega
        let B := 2 ^ (4 + n)
        have hB : 512 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ 4 + n)
        have fit : 10 + 2 * n ≤ T.log2 := by dsimp [n]; omega
        have hpow : 4 * (B * B) ≤ T := by
          have h1 : 2 ^ (10 + 2 * n) ≤ T := (Nat.le_log2 (by omega)).1 fit
          have h2 : 2 ^ (10 + 2 * n) = 4 * (B * B) := by
            dsimp [B]
            rw [show 10 + 2 * n = 2 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
          rwa [← h2]
        have sq : 512 * B ≤ B * B := Nat.mul_le_mul_right B hB
        have ns : n ≤ B := by
          have := Nat.lt_two_pow_self (n := 4 + n)
          dsimp [B]; omega
        change depth n + 2 * B + 11 ≤ T
        unfold depth; omega
    · dsimp [depth, n]; omega

private theorem ether_collision {c e : Int → Bool} {W T S H q wmax : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hTS : T ≤ S) (hq0 : 0 < q) (hq12 : q ≤ 12)
    (eper : ∀ p : Int, e (p + (q : Int)) = e p)
    (ehit : ∀ p : Int, ∃ r, r ≤ wmax ∧ evol e r (p - (r : Int)) = true)
    (agree : ∀ d r : Nat, r + d ≤ H → evol c (S + r) (-(d : Int)) = evol e r (-(d : Int)))
    (hbudget : W + S + 2 * wmax ≤ H + (14 * T.log2 + 87672)) : False := by
  obtain ⟨n, htime, hwidth, hk_lo⟩ := ether_clock_budget hT
  let B := 2 ^ (4 + n)
  let k := depth n
  change onset B + (2 * B + 11) * B ≤ T at htime
  change k + 2 * B + 11 ≤ T at hwidth
  change 14 * T.log2 + 87672 ≤ k at hk_lo
  have law : Recurrence (Ld c (-(W : Int))) := Ld_recurrence hleft
  have root : Ld c (-(W : Int)) 0 0 = true := by simpa [Ld, evol] using hblack
  have pref := boundary law root n
  have pair : Pair (Ld c (-(W : Int))) k (onset B) B := ⟨pref _ (by dsimp [k, depth]; omega), pref _ (Nat.le_refl _)⟩
  have hmul : (2 * B + q - 1) * B ≤ (2 * B + 11) * B := Nat.mul_le_mul_right B (by omega)
  apply tile_stop law root (k := k) (T := onset B) (p := B) (q := q) (a := S)
    (by dsimp [k, depth]; omega) (Nat.two_pow_pos _) hq0 pair (by omega)
  · intro i hi1 hi2
    obtain ⟨r, hr_le, hr_hit⟩ := ehit ((i : Int) - (W : Int) - (S : Int))
    refine ⟨S + r, by omega, ?_⟩
    let d := W + S + r - i
    have hd_eq : -(W : Int) - ↑(S + r : Nat) + (i : Int) = -(d : Int) := by dsimp [d]; omega
    have hp_eq : (i : Int) - (W : Int) - (S : Int) - (r : Int) = -(d : Int) := by dsimp [d]; omega
    unfold Ld
    rw [hd_eq, agree d r (by dsimp [d]; omega), ← hp_eq]
    exact hr_hit
  · intro i hi1 hi2
    let d1 := W + S - i
    let d2 := W + S - (i + q)
    have hd1 : -(W : Int) - (S : Int) + (i : Int) = -(d1 : Int) := by dsimp [d1]; omega
    have hd2 : -(W : Int) - (S : Int) + ↑(i + q : Nat) = -(d2 : Int) := by dsimp [d2]; omega
    unfold Ld
    rw [hd1, hd2, show S = S + 0 by omega,
        agree d1 0 (by dsimp [d1]; omega), agree d2 0 (by dsimp [d2]; omega)]
    show e (-(d1 : Int)) = e (-(d2 : Int))
    rw [show -(d2 : Int) = -(d1 : Int) + (q : Int) by dsimp [d1, d2]; omega, eper]

/-! #### Period-4 `0011` coupled OR-gate entry and `skeleton_0011` -/

private def ref4 (p : Int) : Bool := ether ((p + 4) % 7).toNat 0

private theorem evol_ref4 : ∀ (t : Nat) (p : Int),
    evol ref4 t p = ether ((p + 4) % 7).toNat t
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol ref4 t (p - 1)) (evol ref4 t p) (evol ref4 t (p + 1)) =
      ether ((p + 4) % 7).toNat (t + 1)
    rw [evol_ref4 t (p - 1), evol_ref4 t p, evol_ref4 t (p + 1), ether_rule]
    congr 1
    · exact ether_congr (by omega) rfl
    · exact ether_congr (by omega) rfl

private theorem ref4_per (p : Int) : ref4 (p + 7) = ref4 p := by
  unfold ref4
  exact ether_congr (by omega) rfl

private theorem ether4_diag_small : ∀ (j : Fin 7) (φ : Fin 4),
    ∃ r : Fin 6, ether ((j.val + 7 - r.val) % 7) (φ.val + r.val) = true := by
  decide

private theorem ref4_hit (p : Int) : ∃ r, r ≤ 5 ∧ evol ref4 r (p - (r : Int)) = true := by
  let j0 := ((p + 4) % 7).toNat
  obtain ⟨r, hr⟩ := ether4_diag_small ⟨j0, by dsimp [j0]; omega⟩ ⟨0, by decide⟩
  refine ⟨r.val, by omega, ?_⟩
  rw [evol_ref4, ← hr]
  have hmod : ((p - (r.val : Int) + 4) % 7).toNat % 7 = ((j0 + 7 - r.val) % 7) % 7 := by
    have hr6 : r.val < 6 := r.isLt
    dsimp [j0]; omega
  exact ether_congr hmod (show r.val % 4 = (0 + r.val) % 4 by omega)

private theorem ref4_center (t : Nat) : evol ref4 t 0 = decide (2 ≤ t % 4) := by
  rw [evol_ref4]
  change ether 4 t = _
  exact (aligned_spec aligned_0011_4 t).trans (wordAt_0011 t)

private theorem ref4_left (t : Nat) :
    evol ref4 t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  rw [evol_ref4]
  change ether 3 t = _
  unfold ether
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with p | p | p | p <;>
    rw [p] <;> decide

private theorem white_step_0011 {c : Int → Bool} {t : Nat} (h : evol c t 0 = false) :
    evol c (t + 1) 1 = (evol c t 1 || evol c t 2) := by
  rw [evol_step_local c t 1, show (1 : Int) - 1 = 0 by decide,
      show (1 : Int) + 1 = 2 by decide, h]
  unfold rule
  cases evol c t 1 <;> cases evol c t 2 <;> rfl

private theorem response_0011_local {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t + 1) 0 = false) (h2 : evol c (t + 2) 0 = true)
    (hit : (evol c t 1 || evol c t 2) = true) :
    evol c (t + 1) 1 = true ∧ evol c (t + 2) 1 = true ∧ evol c (t + 3) 1 = false := by
  have one := (white_step_0011 h0).trans hit
  have two : evol c (t + 2) 1 = true := by
    show evol c (t + 1 + 1) 1 = true
    rw [white_step_0011 h1, one]; rfl
  refine ⟨one, two, ?_⟩
  show evol c (t + 2 + 1) 1 = false
  rw [evol_step_local c (t + 2) 1, show (1 : Int) - 1 = 0 by decide,
      show (1 : Int) + 1 = 2 by decide, h2, two]
  unfold rule
  cases evol c (t + 2) 2 <;> rfl

private theorem persists_0011_local {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t + 1) 0 = false)
    (h2 : evol c (t + 2) 0 = true) (h3 : evol c (t + 3) 0 = true)
    (hit : (evol c t 1 || evol c t 2) = true) :
    (evol c (t + 4) 1 || evol c (t + 4) 2) = true := by
  have off := (response_0011_local h0 h1 h2 hit).2.2
  show (evol c (t + 3 + 1) 1 || evol c (t + 3 + 1) 2) = true
  rw [evol_step_local c (t + 3) 1, evol_step_local c (t + 3) 2,
      show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide,
      show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide, h3, off]
  unfold rule
  cases evol c (t + 3) 2 <;> cases evol c (t + 3) 3 <;> rfl

private theorem earlier_miss_local {c : Int → Bool} {N : Nat}
    (clk : ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4))
    (phase : N % 4 = 0) (miss : (evol c N 1 || evol c N 2) = false) :
    ∀ t, t ≤ N → t % 4 = 0 → (evol c t 1 || evol c t 2) = false := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro t ht ht0
    by_cases eq : t = N
    · subst t; exact miss
    have prev : (N - 4) % 4 = 0 := by omega
    have h0 : evol c (N - 4) 0 = false := by rw [clk (N - 4) (by omega), prev]; decide
    have h1 : evol c (N - 4 + 1) 0 = false := by
      rw [clk (N - 4 + 1) (by omega), show (N - 4 + 1) % 4 = 1 by omega]; decide
    have h2 : evol c (N - 4 + 2) 0 = true := by
      rw [clk (N - 4 + 2) (by omega), show (N - 4 + 2) % 4 = 2 by omega]; decide
    have h3 : evol c (N - 4 + 3) 0 = true := by
      rw [clk (N - 4 + 3) (by omega), show (N - 4 + 3) % 4 = 3 by omega]; decide
    have old : (evol c (N - 4) 1 || evol c (N - 4) 2) = false := by
      cases h : evol c (N - 4) 1 || evol c (N - 4) 2 with
      | false => rfl
      | true =>
        have a := persists_0011_local h0 h1 h2 h3 h
        rw [show N - 4 + 4 = N by omega, miss] at a
        exact Bool.noConfusion a
    exact ih (N - 4) (by omega) (fun j hj => clk j (by omega)) prev old t (by omega) ht0

private theorem backward_0011_local {c : Int → Bool} {N : Nat}
    (clk : ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4))
    (phase : N % 4 = 0) (miss : (evol c N 1 || evol c N 2) = false) :
    ∀ t, t < N → evol c t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  intro t ht
  have left := evol_left_local c t 0
  rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide,
      clk t (by omega), clk (t + 1) (by omega)] at left
  rw [left]
  have prior := earlier_miss_local clk phase miss
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with p | p | p | p
  · have a := prior t (by omega) p
    have off : evol c t 1 = false := by cases h : evol c t 1 <;> simp [h] at a ⊢
    rw [p, show (t + 1) % 4 = 1 by omega, off]; decide
  · have a := prior (t - 1) (by omega) (by omega)
    have z : evol c (t - 1) 0 = false := by
      rw [clk (t - 1) (by omega), show (t - 1) % 4 = 0 by omega]; rfl
    have off := (white_step_0011 z).trans a
    rw [show t - 1 + 1 = t by omega] at off
    rw [p, show (t + 1) % 4 = 2 by omega, off]; decide
  · rw [p, show (t + 1) % 4 = 3 by omega]; cases evol c t 1 <;> rfl
  · rw [p, show (t + 1) % 4 = 0 by omega]; cases evol c t 1 <;> rfl

/-- Logarithmic coupled `0011` OR-gate entry across every left-bounded initial configuration `c`
with leftmost black cell at `-W` observed from age `T ≥ 262,144`. -/
theorem coupled_enters_0011_log {c : Int → Bool} {W T N : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (phase : N % 4 = 0)
    (late : W + T ≤ N + 14 * T.log2 + 87662)
    (clk : ∀ j, j ≤ N → evol c (T + j) 0 = decide (2 ≤ j % 4)) :
    (evol c (T + N) 1 || evol c (T + N) 2) = true := by
  cases h : evol c (T + N) 1 || evol c (T + N) 2 with
  | true => rfl
  | false =>
    let cT := evol c T
    have clkT : ∀ j, j ≤ N → evol cT j 0 = decide (2 ≤ j % 4) := by
      intro j hj; rw [evol_add_local]; exact clk j hj
    have missT : (evol cT N 1 || evol cT N 2) = false := by
      rw [evol_add_local, evol_add_local]; exact h
    have h0 : ∀ t, t ≤ N → evol cT t 0 = evol ref4 t 0 :=
      fun t ht => (clkT t ht).trans (ref4_center t).symm
    have h1 : ∀ t, t < N → evol cT t (-1) = evol ref4 t (-1) :=
      fun t ht => (backward_0011_local clkT phase missT t ht).trans (ref4_left t).symm
    exact False.elim (ether_collision hleft hblack hT (Nat.le_refl T)
      (q := 7) (wmax := 5) (by decide) (by decide) ref4_per ref4_hit
      (fun d r hrd => by rw [← evol_add_local]; exact west_agree h0 h1 d r hrd) (by omega))

/-- Single-seed coupled `0011` OR-gate entry with `-14⌊log₂ T⌋ - 87,662` settled-edge deficit,
sharpening `Rule30PeriodFourCoupled0011.coupled_enters_0011` (`N ≥ depth0011 T ≥ T + 1`). -/
theorem centre_0011_coupled_log {T N : Nat} (hT : 262144 ≤ T) (phase : N % 4 = 0)
    (late : T ≤ N + 14 * T.log2 + 87662)
    (clk : ∀ j, j ≤ N → cell (T + j) 0 = decide (2 ≤ j % 4)) :
    (cell (T + N) 1 || cell (T + N) 2) = true := by
  have h := coupled_enters_0011_log (c := seed) (W := 0) (T := T) (N := N)
    (fun p hp => by simp [seed, show p ≠ 0 by omega]) (by simp [seed]) hT phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj)
  rwa [evol_seed, evol_seed] at h

/-- Single-seed `Rule30PeriodFourSkeleton.skeleton_0011` starting at age
`2T - 14⌊log₂ T⌋ - 87,659`, sharpening `Rule30PeriodFourCoupled0011.skeleton_0011_coupled`
(`T + firstBlock T ≥ 2T + 1`). -/
theorem skeleton_0011_coupled_log {T : Nat} (hT : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0 = K0011.wAt ((t - T) % 4)) :
    ∀ t, 2 * T ≤ t + 14 * T.log2 + 87659 →
      ((t - T) % 4 = 1 → cell t 1 = true) ∧
      ((t - T) % 4 = 2 → cell t 1 = true) ∧
      ((t - T) % 4 = 3 → cell t 1 = false) := by
  intro t ht
  by_cases hle : T ≤ t
  · let n := t - T - (t - T) % 4
    have pn : n % 4 = 0 := by dsimp [n]; omega
    have late : T ≤ n + 14 * T.log2 + 87662 := by dsimp [n]; omega
    have clk : ∀ j, j ≤ n + 3 → cell (T + j) 0 = decide (2 ≤ j % 4) := by
      intro j _
      rw [h (T + j) (by omega), show T + j - T = j by omega,
          wAt_0011 _ (Nat.mod_lt _ (by decide))]
    have hit := centre_0011_coupled_log hT pn late (fun j hj => clk j (by omega))
    rw [← evol_seed, ← evol_seed] at hit
    have c0 : evol seed (T + n) 0 = false := by
      rw [evol_seed, clk n (by omega), pn]; decide
    have c1 : evol seed (T + n + 1) 0 = false := by
      rw [evol_seed, show T + n + 1 = T + (n + 1) by omega, clk (n + 1) (by omega),
          show (n + 1) % 4 = 1 by omega]; decide
    have c2 : evol seed (T + n + 2) 0 = true := by
      rw [evol_seed, show T + n + 2 = T + (n + 2) by omega, clk (n + 2) (by omega),
          show (n + 2) % 4 = 2 by omega]; decide
    obtain ⟨one, two, off⟩ := response_0011_local c0 c1 c2 hit
    rw [evol_seed] at one two off
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rwa [show t = T + n + 1 by dsimp [n]; omega]
    · rwa [show t = T + n + 2 by dsimp [n]; omega]
    · rwa [show t = T + n + 3 by dsimp [n]; omega]
  · omega

/-! #### Period-3 `ether3` (`12 × 3`) universal 4-tick diagonal hits, `011`, and `001` -/

private def eth3Conf (j0 φ0 : Nat) (p : Int) : Bool :=
  ether3 (((p + (j0 : Int)) % 12).toNat) φ0

private theorem evol_eth3Conf (j0 φ0 : Nat) : ∀ (t : Nat) (p : Int),
    evol (eth3Conf j0 φ0) t p = ether3 (((p + (j0 : Int)) % 12).toNat) (φ0 + t)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (eth3Conf j0 φ0) t (p - 1)) (evol (eth3Conf j0 φ0) t p)
      (evol (eth3Conf j0 φ0) t (p + 1)) = ether3 (((p + (j0 : Int)) % 12).toNat) (φ0 + (t + 1))
    rw [evol_eth3Conf j0 φ0 t (p - 1), evol_eth3Conf j0 φ0 t p, evol_eth3Conf j0 φ0 t (p + 1),
        show φ0 + (t + 1) = (φ0 + t) + 1 by omega, ether3_rule]
    congr 1
    · exact ether3_congr (by omega) rfl
    · exact ether3_congr (by omega) rfl

private theorem eth3Conf_per (j0 φ0 : Nat) (p : Int) :
    eth3Conf j0 φ0 (p + 12) = eth3Conf j0 φ0 p := by
  unfold eth3Conf
  exact ether3_congr (by omega) rfl

private theorem ether3_diag_small : ∀ (j : Fin 12) (φ : Fin 3),
    ∃ r : Fin 4, ether3 ((j.val + 12 - r.val) % 12) (φ.val + r.val) = true := by
  decide

private theorem eth3Conf_hit (j0 φ0 : Nat) (p : Int) :
    ∃ r, r ≤ 3 ∧ evol (eth3Conf j0 φ0) r (p - (r : Int)) = true := by
  let j := ((p + (j0 : Int)) % 12).toNat
  obtain ⟨r, hr⟩ := ether3_diag_small ⟨j, by dsimp [j]; omega⟩ ⟨φ0 % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨r.val, by omega, ?_⟩
  rw [evol_eth3Conf, ← hr]
  have hmod : ((p - (r.val : Int) + (j0 : Int)) % 12).toNat % 12 = ((j + 12 - r.val) % 12) % 12 := by
    have hr4 : r.val < 4 := r.isLt
    dsimp [j]; omega
  exact ether3_congr hmod (show (φ0 + r.val) % 3 = (φ0 % 3 + r.val) % 3 by omega)

/-- Logarithmic coupled constant-gate bound under a `011` centre on `[T, T + 3r]` (`T ≥ 262,144`),
sharpening `Rule30PeriodThreeCoupledEntry.finite_west_constant_gate_bound` (`3r ≤ W + T + 4`) by
`14⌊log₂ T⌋ + 87,671`. -/
theorem constant_gate_011_log {c : Int → Bool} {W T r : Nat} {g : Bool}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T)
    (h0 : ∀ j, j ≤ 3 * r → evol c (T + j) 0 = wordAt3 w011 j)
    (hg : ∀ k, k < r → evol c (T + 3 * k) 1 = g) :
    3 * r + 14 * T.log2 + 87667 ≤ W + T := by
  apply Nat.le_of_not_lt
  intro hlt
  let j0 := if g then 2 else 11
  let e := eth3Conf j0 0
  let cT := evol c T
  have he0 (t : Nat) : evol e t 0 = wordAt3 w011 t := by
    rw [evol_eth3Conf]
    cases g
    · have h := aligned3_spec aligned3_011_11 t
      simpa [j0, show ((0 : Int) + 11) % 12 = 11 by decide] using h
    · have h := aligned3_spec aligned3_011_2 t
      simpa [j0, show ((0 : Int) + 2) % 12 = 2 by decide] using h
  have heg (k : Nat) : evol e (3 * k) 1 = g := by
    dsimp [e]
    rw [evol_eth3Conf]
    dsimp [j0]
    cases g
    · exact (ether3_congr (j' := 0) (φ' := 0) (by decide) (by omega)).trans (by decide)
    · exact (ether3_congr (j' := 3) (φ' := 0) (by decide) (by omega)).trans (by decide)
  have eq0 : ∀ t, t ≤ 3 * r → evol cT t 0 = evol e t 0 := by
    intro t ht; rw [evol_add_local, h0 t ht, he0]
  have eq1 : ∀ t, t < 3 * r → evol cT t (-1) = evol e t (-1) := by
    intro t ht
    have lc := evol_left_local cT t 0
    have le := evol_left_local e t 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at lc le
    rw [lc, le, eq0 (t + 1) (by omega), eq0 t (by omega)]
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with hm | hm | hm
    · have ht3 : t = 3 * (t / 3) := by omega
      rw [ht3, evol_add_local, hg (t / 3) (by omega), heg (t / 3)]
    · have hc : evol e t 0 = true := by
        rw [he0]; unfold wordAt3 w011; rw [hm]; rfl
      rw [hc]; cases evol cT t 1 <;> cases evol e t 1 <;> rfl
    · have hc : evol e t 0 = true := by
        rw [he0]; unfold wordAt3 w011; rw [hm]; rfl
      rw [hc]; cases evol cT t 1 <;> cases evol e t 1 <;> rfl
  exact ether_collision hleft hblack hT (Nat.le_refl T)
    (q := 12) (wmax := 3) (by decide) (by decide) (eth3Conf_per j0 0) (eth3Conf_hit j0 0)
    (fun d u hud => by rw [← evol_add_local]; exact west_agree eq0 eq1 d u hud) (by omega)

private theorem slide_ether3 {c : Int → Bool} {j0 t : Nat}
    (center : ∀ u, u < 14 → evol c (t + u) 0 = ether3 j0 (t + u))
    (start : ∀ p : Nat, 1 ≤ p → p ≤ 14 → evol c t (p : Int) = ether3 (j0 + p) t) :
    ∀ u, u < 14 → evol c (t + u) 1 = ether3 (j0 + 1) (t + u) := by
  have step_band : ∀ v, v < 14 → ∀ p : Nat, 1 ≤ p → p ≤ 14 - v →
      evol c (t + v) (p : Int) = ether3 (j0 + p) (t + v) := by
    intro v
    induction v with
    | zero => intro _ p hp1 hp2; simpa using start p hp1 hp2
    | succ v ih =>
      intro hv p hp1 hp2
      rw [show t + (v + 1) = (t + v) + 1 by omega, evol_step_local, ether3_rule]
      have hl : evol c (t + v) ((p : Int) - 1) = ether3 (j0 + p + 11) (t + v) := by
        by_cases hp0 : p = 1
        · subst p
          rw [show ((1 : Nat) : Int) - 1 = 0 by decide, center v (by omega)]
          exact ether3_congr (by omega) rfl
        · have e := ih (by omega) (p - 1) (by omega) (by omega)
          rw [show ((p - 1 : Nat) : Int) = (p : Int) - 1 by omega] at e
          exact e.trans (ether3_congr (by omega) rfl)
      have hc := ih (by omega) p hp1 (by omega)
      have hr := ih (by omega) (p + 1) (by omega) (by omega)
      rw [show ((p + 1 : Nat) : Int) = (p : Int) + 1 by omega] at hr
      rw [hl, hc, hr, show j0 + (p + 1) = j0 + p + 1 by omega]
  intro u hu
  exact step_band u hu 1 (by decide) (by omega)

/-- Logarithmic barrier against the 14-cell outside ether match under a `001` centre on
`[T, T + N)` (`T ≥ 262,144`, `N = 49 + 3q`), providing the west-clock collision step for
`trap001` entry once `W + T ≤ N + 14⌊log₂ T⌋ + 87,606`. -/
theorem outside_001_log {c : Int → Bool} {W T N q : Nat} {g : Bool}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hn : N = 49 + 3 * q)
    (late : W + T ≤ N + 14 * T.log2 + 87606)
    (clock : ∀ j, j < N → evol c (T + j) 0 = wordAt3 w001 j) :
    ¬ ∀ i, i ≤ q → ∀ p : Nat, 1 ≤ p → p ≤ 14 →
        evol c (T + 25 + 3 * i) (p : Int) = ether3 ((if g then 1 else 0) + p) 1 := by
  intro outside
  let j0 := if g then 1 else 0
  have hal : aligned3 w001 j0 0 = true := by dsimp [j0]; cases g <;> decide
  let cT := evol c T
  have mid (t : Nat) (ht : t < N) : evol cT t 0 = ether3 j0 t := by
    rw [evol_add_local, clock t ht]
    simpa using (aligned3_spec hal t).symm
  have east (u : Nat) (hu : u < N - 35) : evol cT (25 + u) 1 = ether3 (j0 + 1) (25 + u) := by
    let i := min (u / 3) q
    have hi_le : i ≤ q := Nat.min_le_right _ _
    have hi_bd : 3 * i ≤ u ∧ u < 3 * i + 14 := by dsimp [i]; omega
    have start : ∀ p : Nat, 1 ≤ p → p ≤ 14 →
        evol cT (25 + 3 * i) (p : Int) = ether3 (j0 + p) (25 + 3 * i) := by
      intro p hp1 hp2
      rw [evol_add_local, show T + (25 + 3 * i) = T + 25 + 3 * i by omega,
          outside i hi_le p hp1 hp2]
      exact ether3_congr rfl (by omega)
    have h := slide_ether3 (c := cT) (j0 := j0) (t := 25 + 3 * i)
      (fun v hv => mid (25 + 3 * i + v) (by omega)) start (u - 3 * i) (by omega)
    simpa [show 25 + 3 * i + (u - 3 * i) = 25 + u by omega] using h
  let a := evol c (T + 25)
  let e := eth3Conf j0 1
  have eq0 : ∀ t, t ≤ N - 35 → evol a t 0 = evol e t 0 := by
    intro t ht
    rw [evol_add_local, show T + 25 + t = T + (25 + t) by omega, ← evol_add_local,
        mid (25 + t) (by omega), evol_eth3Conf]
    exact ether3_congr (by dsimp [j0]; cases g <;> decide) (by omega)
  have eqe : ∀ t, t < N - 35 → evol a t 1 = evol e t 1 := by
    intro t ht
    rw [evol_add_local, show T + 25 + t = T + (25 + t) by omega, ← evol_add_local,
        east t ht, evol_eth3Conf]
    exact ether3_congr (by dsimp [j0]; cases g <;> decide) (by omega)
  have eq1 : ∀ t, t < N - 35 → evol a t (-1) = evol e t (-1) := by
    intro t ht
    have la := evol_left_local a t 0
    have le := evol_left_local e t 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at la le
    rw [la, le, eq0 (t + 1) (by omega), eq0 t (by omega), eqe t ht]
  exact ether_collision hleft hblack hT (by omega : T ≤ T + 25)
    (q := 12) (wmax := 3) (by decide) (by decide) (eth3Conf_per j0 1) (eth3Conf_hit j0 1)
    (fun d r hrd => by
      rw [show T + 25 + r = (T + 25) + r by omega, ← evol_add_local]
      exact west_agree eq0 eq1 d r hrd) (by omega)
end

/-! ### General driven masked periodic windows at slope `14⌊log₂ a⌋` -/

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30LeftReset
open Rule30DrivenWindow.Carpet (History West Window periodic_carpet)
open Rule30DrivenLogWindow (LeftmostAt)

private theorem recover_west_local {h : History} (west : West h)
    (t : Nat) (i : Int) (hi : i ≤ 0) :
    h t (i - 1) = xor (h (t + 1) i) (h t i || h t (i + 1)) := by
  rw [west t i hi]
  cases h t (i - 1) <;> cases h t i <;> cases h t (i + 1) <;> rfl

private theorem shift_pair_local {h : History} (west : West h) {a b p : Nat}
    (centre : Window h 0 a b p) (east : Window h 1 a b p) (d : Nat) :
    Window h (-(d : Int)) a (b - d) p ∧ Window h (1 - (d : Int)) a (b - d) p := by
  induction d with
  | zero => simpa using And.intro centre east
  | succ d ih =>
    let i : Int := -(d : Int)
    have right : i + 1 = 1 - (d : Int) := by dsimp [i]; omega
    have here : i ≤ 0 := by dsimp [i]; omega
    constructor
    · intro t ht ht'
      rw [show (-((d + 1 : Nat) : Int)) = i - 1 by dsimp [i]; omega,
          recover_west_local west (t + p) i here, recover_west_local west t i here,
          show t + p + 1 = (t + 1) + p by omega, ih.1 (t + 1) (by omega) (by omega),
          ih.1 t ht (by omega), right, ih.2 t ht (by omega)]
    · intro t ht ht'
      rw [show 1 - ((d + 1 : Nat) : Int) = -(d : Int) by omega]
      exact ih.1 t ht (by omega)

private theorem shift_to_edge_local {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d : Int))) {p a b : Nat} (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1)) :
    ∃ f : History, West f ∧ (∀ i ≤ (0 : Int), f 0 i = decide (i = 0)) ∧
      Window f 1 a (b - d) p ∧ Window f 0 a (b - d) p := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i; simp [g, west t 0 (by decide), rule]
    · have hr : i + 1 ≤ 0 := by omega
      have hl : i - 1 ≤ 0 := by omega
      simpa [g, hi, hl, hr] using west t i hi
  obtain ⟨c, e⟩ := shift_pair_local gw (by simpa [g, Window] using centre)
    (by simpa [g, Window] using mask) d
  let f : History := fun t i => g t (i - d)
  have fw : West f := by
    intro t i hi
    simpa only [f, show i - 1 - d = i - d - 1 by omega, show i + 1 - d = i - d + 1 by omega] using
      gw t (i - d) (by omega)
  have fs (i : Int) (hi : i ≤ 0) : f 0 i = decide (i = 0) := by
    dsimp [f, g]
    simp only [ite_eq_left (show i - d ≤ 0 by omega)]
    by_cases eq : i = 0
    · simpa [eq] using edge.1
    · simpa [eq] using edge.2 (i - d) (by omega)
  exact ⟨f, fw, fs, by simpa only [f, Window] using e, by simpa [f, Window] using c⟩

private def mov (f : History) (t : Nat) (i : Int) : Bool := f t (i - t)

private theorem mov_step {f : History} (fw : West f) (t : Nat) (i : Int) (hi : i ≤ (t : Int) + 1) :
    mov f (t + 1) i = rule (mov f t (i - 2)) (mov f t (i - 1)) (mov f t i) := by
  unfold mov
  rw [fw t (i - (t + 1 : Nat)) (by omega)]
  congr 1 <;> congr 1 <;> omega

private theorem mov_dark {f : History} (fw : West f) (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (t : Nat) : ∀ i : Int, i < 0 → mov f t i = false := by
  induction t with
  | zero => intro i hi; simpa [mov, show i ≠ 0 by omega] using fs i (by omega)
  | succ t ih =>
    intro i hi
    rw [mov_step fw t i (by omega), ih _ (by omega), ih _ (by omega), ih i hi]
    rfl

private theorem mov_edge {f : History} (fw : West f) (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (t : Nat) : mov f t 0 = true := by
  induction t with
  | zero => simpa [mov] using fs 0 (by omega)
  | succ t ih =>
    rw [mov_step fw t 0 (by omega), show (0 : Int) - 2 = -2 by decide,
        show (0 : Int) - 1 = -1 by decide, mov_dark fw fs t (-2) (by decide),
        mov_dark fw fs t (-1) (by decide), ih]
    rfl

/-- Time-shifted extension of a driven west `f` to an unrestricted `Recurrence` agreeing with
`mov f (S + t)` on all wheels `u ≤ S + 1`. -/
private def extDiag (f : History) (S : Nat) : Nat → Nat → Bool
  | 0, t => mov f (S + t) 0
  | 1, t => mov f (S + t) 1
  | u + 2, 0 => if u + 2 ≤ S + 1 then mov f S ((u + 2 : Nat) : Int) else false
  | u + 2, t + 1 =>
    if u + 2 ≤ S + 1 then mov f (S + (t + 1)) ((u + 2 : Nat) : Int)
    else rule (extDiag f S u t) (extDiag f S (u + 1) t) (extDiag f S (u + 2) t)

private theorem extDiag_eq (f : History) (S u t : Nat) (hu : u ≤ S + 1) :
    extDiag f S u t = mov f (S + t) (u : Int) := by
  match u, t with
  | 0, _ => simp [extDiag]
  | 1, _ => simp [extDiag]
  | _ + 2, 0 => simp [extDiag, hu]
  | _ + 2, _ + 1 => simp [extDiag, hu]

private theorem extDiag_recurrence {f : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0)) (S : Nat) :
    Recurrence (extDiag f S) ∧ extDiag f S 0 0 = true := by
  refine ⟨⟨?_, ?_, ?_⟩, by simpa [extDiag] using mov_edge fw fs S⟩
  · intro t
    simp only [extDiag, mov_edge fw fs]
  · intro t
    simp only [extDiag]
    rw [show S + (t + 1) = (S + t) + 1 by omega, mov_step fw (S + t) 1 (by omega),
        show (1 : Int) - 2 = -1 by decide, show (1 : Int) - 1 = 0 by decide,
        mov_dark fw fs (S + t) (-1) (by decide)]
    unfold rule
    cases mov f (S + t) 0 <;> cases mov f (S + t) 1 <;> rfl
  · intro u t
    by_cases hle : u + 2 ≤ S + 1
    · rw [extDiag_eq f S (u + 2) (t + 1) hle, extDiag_eq f S u t (by omega),
          extDiag_eq f S (u + 1) t (by omega), extDiag_eq f S (u + 2) t hle,
          show S + (t + 1) = (S + t) + 1 by omega,
          mov_step fw (S + t) ((u + 2 : Nat) : Int) (by omega),
          show ((u + 2 : Nat) : Int) - 2 = (u : Int) by omega,
          show ((u + 2 : Nat) : Int) - 1 = ((u + 1 : Nat) : Int) by omega]
      rfl
    · simp [extDiag, hle]
      rfl

private theorem copy_forward_mov {f y : History} (fw : West f)
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    (A k : Nat) (l r : Int) (hr : r ≤ (A : Int) + 1)
    (obs : ∀ i, l ≤ i → i ≤ r → mov f A i = y A i) :
    ∀ i, l + 2 * (k : Int) ≤ i → i ≤ r → mov f (A + k) i = y (A + k) i := by
  induction k with
  | zero => simpa using obs
  | succ k ih =>
    intro i lo hi
    rw [show A + (k + 1) = (A + k) + 1 by omega, mov_step fw (A + k) i (by omega), hy (A + k) i,
        ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega), ih i (by omega) hi]

private theorem tail_from_period_local {g1 g2 : Nat → Bool} {A L : Nat} (hL : 0 < L)
    (p1 : ∀ t, A ≤ t → g1 (t + L) = g1 t) (p2 : ∀ t, A ≤ t → g2 (t + L) = g2 t)
    (first : ∀ k, k < L → g1 (A + k) = g2 (A + k)) : ∀ t, A ≤ t → g1 t = g2 t := by
  suffices h : ∀ k, g1 (A + k) = g2 (A + k) from fun t ht => by
    simpa [Nat.add_sub_cancel' ht] using h (t - A)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k < L
    · exact first k small
    · have e := ih (k - L) (by omega)
      have e1 := p1 (A + (k - L)) (by omega)
      have e2 := p2 (A + (k - L)) (by omega)
      rw [show A + (k - L) + L = A + k by omega] at e1 e2
      exact e1.trans (e.trans e2.symm)

private theorem no_adjacent_mov {f y : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    {q A j : Nat} (hq : 0 < q) (sp : ∀ t i, y t (i + q) = y t i) (room : j ≤ A)
    (m0 : ∀ t, A ≤ t → mov f t (j : Int) = y t (j : Int))
    (m1 : ∀ t, A ≤ t → mov f t ((j : Int) + 1) = y t ((j : Int) + 1)) : False := by
  have west (s t : Nat) (ht : A ≤ t) :
      mov f t ((j : Int) - s) = y t ((j : Int) - s) ∧
      mov f t ((j : Int) - s + 1) = y t ((j : Int) - s + 1) := by
    induction s generalizing t with
    | zero => simpa using And.intro (m0 t ht) (m1 t ht)
    | succ s ih =>
      have later := (ih (t + 1) (by omega)).2
      rw [mov_step fw t ((j : Int) - s + 1) (by omega), hy t ((j : Int) - s + 1)] at later
      have old := ih t ht
      rw [show (j : Int) - s + 1 - 1 = (j : Int) - s by omega, old.1, old.2] at later
      have bit := Bool.xor_left_inj.mp later
      simpa only [show (j : Int) - (s + 1 : Nat) = (j : Int) - s + 1 - 2 by omega,
        show (j : Int) - s + 1 - 2 + 1 = (j : Int) - s by omega] using And.intro bit old.1
  have edge := (west j A (Nat.le_refl _)).1
  have dark := (west (j + q) A (Nat.le_refl _)).1
  rw [show (j : Int) - j = 0 by omega, mov_edge fw fs A] at edge
  rw [show (j : Int) - (j + q : Nat) = -(q : Int) by omega, mov_dark fw fs A _ (by omega)] at dark
  have e := sp A (-(q : Int))
  rw [show -(q : Int) + q = 0 by omega, ← edge, ← dark] at e
  exact Bool.noConfusion e

private def evolveRow (u : Int → Bool) : History
  | 0 => u
  | n + 1 => fun i => rule (evolveRow u n (i - 2)) (evolveRow u n (i - 1)) (evolveRow u n i)

private theorem continuation_mov {f : History} (fw : West f) (t m : Nat) (i : Int)
    (hi : i ≤ (t : Int) + 1) : evolveRow (mov f t) m i = mov f (t + m) i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    change rule _ _ _ = mov f (t + m + 1) i
    rw [mov_step fw (t + m) i (by omega), ih _ (by omega), ih _ (by omega), ih i hi]

private theorem driven_wire_mov {f y : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    {q P : Nat} (hq : 0 < q) (hP : 0 < P)
    (sp : ∀ t i, y t (i + q) = y t i) (tm : ∀ t i, y (t + P) i = y t i)
    (t n w : Nat) {K H : Int}
    (black : ∀ u, t ≤ u → mov f u ((w : Int) + 2) = true)
    (near : K + 2 * (P : Int) ≤ w) (far : (w : Int) + 3 + 4 * (q : Int) * (n : Int) ≤ H)
    (clip : H ≤ (t : Int))
    (out : ∀ i, K ≤ i → i ≤ H → mov f (t + n) i = y (t + n) i) :
    2 * (n : Int) - (q : Int) < K := by
  let X := evolveRow (mov f t)
  let Z := fun (m : Nat) => y (t + m)
  have sx (m : Nat) : Rule30ReusableWire.Step (X m) (X (m + 1)) := by
    intro i
    simp only [X, evolveRow, show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
  have sy (m : Nat) : Rule30ReusableWire.Step (Z m) (Z (m + 1)) := by
    intro i
    simp only [Z, Nat.add_succ, hy (t + m) (i + 2),
      show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
  have nonneg := Int.mul_nonneg (show 0 ≤ 4 * (q : Int) by omega) (show 0 ≤ (n : Int) by omega)
  have out' : Rule30ReusableWire.Agree (X n) (Z n) K H :=
    fun i lo hi => (continuation_mov fw t n i (by omega)).trans (out i lo hi)
  have cone (k : Nat) := copy_forward_mov fw hy (t + n) k K H (by omega) out
  have common (m : Nat) (hm : m < n) : X m ((w : Int) + 2) = true ∧ Z m ((w : Int) + 2) = true := by
    refine ⟨(continuation_mov fw t m _ (by omega)).trans (black _ (by omega)), ?_⟩
    let k := (m + P - n % P) % P
    have hk : k < P := Nat.mod_lt _ hP
    have modEq : (n + k) % P = m % P := by
      dsimp [k]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod,
          show n % P + (m + P - n % P) = m + P by have := Nat.mod_lt n hP; omega]
      simp
    have phase (v : Nat) : Z v ((w : Int) + 2) = Z (v % P) ((w : Int) + 2) := by
      have h := periodic_iter (f := fun a => Z a ((w : Int) + 2)) (s := 0) (L := P)
        (fun a _ => by simpa [Z, Nat.add_assoc] using tm (t + a) ((w : Int) + 2))
        (v / P) (v % P) (by omega)
      rwa [Nat.mul_comm (v / P) P, Nat.mod_add_div] at h
    have e := cone k ((w : Int) + 2) (by omega) (by omega)
    rw [phase m, ← modEq, ← phase (n + k)]
    simpa [Z, Nat.add_assoc] using e.symm.trans (black (t + n + k) (by omega))
  have backwards := Rule30ReusableWire.iterate_one_anchor sx sy hq (fun m => sp (t + m))
    (A := K - 2 * (n : Int)) (B := H - 4 * (q : Int) * (n : Int)) (j := (w : Int)) n
    (by omega) (by omega) common (by simpa using out')
  apply Classical.byContradiction
  intro bad
  have ha := backwards (-(q : Int)) (by omega) (by omega)
  have hb := backwards 0 (by omega) (by omega)
  change mov f t (-(q : Int)) = y (t + 0) (-(q : Int)) at ha
  change mov f t 0 = y (t + 0) 0 at hb
  rw [mov_dark fw fs t _ (by omega)] at ha
  rw [mov_edge fw fs t] at hb
  have e := sp (t + 0) (-(q : Int))
  rw [show -(q : Int) + q = 0 by omega, ← ha, ← hb] at e
  exact Bool.noConfusion e

private def wireCap (p a : Nat) : Nat :=
  let C := 2 * p + p.log2 + 18
  let k := depth ((a.log2 - C) / 2)
  let Q := 2 ^ (2 * p)
  if 2 * (p * Q) ≤ k + Q then (k + Q) / 2 else 0

private def wireRight (p a : Nat) : Nat :=
  let C := 2 * p + p.log2 + 18
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  let J := k + 2 * U * B + 2
  if 2 * U ≤ k + Q then J + 3 + 4 * Q * ((k + Q) / 2) else J + 1

private theorem wire_budget {p a : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) :
    let C := 2 * p + p.log2 + 18
    let n := (a.log2 - C) / 2
    let B := 2 ^ (4 + n)
    let k := depth n
    let Q := 2 ^ (2 * p)
    let U := p * Q
    let J := k + 2 * U * B + 2
    (J + 2) + onset B + (2 * U * B + 6) * B + wireCap p a ≤ a ∧
    wireRight p a + wireCap p a + Q ≤ a ∧
    14 * a.log2 + 87812 ≤ k + 14 * C := by
  let C := 2 * p + p.log2 + 18
  have ha0 : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have hC : C ≤ a.log2 := (Nat.le_log2 ha0).2 large
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  have fit : C + 2 * n ≤ a.log2 := by dsimp [n]; omega
  have hpow : 2 ^ (C + 2 * n) ≤ a := (Nat.le_log2 ha0).1 fit
  have hp_lt : p < 2 * 2 ^ p.log2 := by
    have := Nat.lt_log2_self (n := p)
    rw [Nat.pow_succ, Nat.mul_comm] at this
    exact this
  have hB16 : 16 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 4 + n)
  have hQ4 : 4 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * p)
  have ns : n ≤ B := by
    have := Nat.lt_two_pow_self (n := 4 + n)
    dsimp [B]; omega
  have hdecomp : 2 ^ (C + 2 * n) = 1024 * 2 ^ p.log2 * Q * (B * B) := by
    dsimp [C, Q, B]
    rw [show 2 * p + p.log2 + 18 + 2 * n = (10 + p.log2 + 2 * p) + ((4 + n) + (4 + n)) by omega,
        Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add,
        show (2 : Nat) ^ 10 = 1024 by rfl]
  have hUBB : 512 * (U * (B * B)) ≤ a := by
    have h1 : 512 * p ≤ 1024 * 2 ^ p.log2 := by omega
    have h2 : (512 * p) * Q * (B * B) ≤ (1024 * 2 ^ p.log2) * Q * (B * B) :=
      Nat.mul_le_mul_right (B * B) (Nat.mul_le_mul_right Q h1)
    have h3 : 512 * (U * (B * B)) = (512 * p) * Q * (B * B) := by dsimp [U]; ac_rfl
    rw [h3]
    exact Nat.le_trans h2 (hdecomp ▸ hpow)
  have hU4 : 4 ≤ U := by
    have := Nat.mul_le_mul hp hQ4
    dsimp [U]; omega
  have hBB_ge : 256 ≤ B * B := Nat.mul_le_mul hB16 hB16
  have hBB_16B : 16 * B ≤ B * B := Nat.mul_le_mul_right B hB16
  have hUB_16 : 16 * (U * B) ≤ U * (B * B) := by
    calc 16 * (U * B) = U * (16 * B) := by ac_rfl
      _ ≤ U * (B * B) := Nat.mul_le_mul_left U hBB_16B
  have hUB_4B : 4 * (B * B) ≤ U * (B * B) := Nat.mul_le_mul_right (B * B) hU4
  have hUB_Q : Q * (B * B) ≤ U * (B * B) := by
    have : Q ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_left Q hp
    exact Nat.mul_le_mul_right (B * B) this
  have hQBB_256 : 256 * Q ≤ Q * (B * B) := by
    calc 256 * Q = Q * 256 := Nat.mul_comm _ _
      _ ≤ Q * (B * B) := Nat.mul_le_mul_left Q hBB_ge
  have hk_bound : k ≤ 87866 + 28 * B := by dsimp [k, depth]; omega
  have hcap_le : wireCap p a ≤ k + Q := by
    unfold wireCap
    change (if 2 * U ≤ k + Q then (k + Q) / 2 else 0) ≤ k + Q
    split <;> omega
  have hmul_expand : (2 * U * B + 6) * B = 2 * (U * (B * B)) + 6 * B := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have hUB_assoc : 2 * U * B = 2 * (U * B) := by ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · show (k + 2 * U * B + 2 + 2) + (176679 + 56 * B) + (2 * U * B + 6) * B + wireCap p a ≤ a
    rw [hmul_expand, hUB_assoc]
    omega
  · unfold wireRight wireCap
    dsimp only
    change (if 2 * U ≤ k + Q then (k + 2 * U * B + 2) + 3 + 4 * Q * ((k + Q) / 2) else (k + 2 * U * B + 2) + 1) +
      (if 2 * U ≤ k + Q then (k + Q) / 2 else 0) + Q ≤ a
    by_cases hsmall : 2 * U ≤ k + Q
    · rw [ite_eq_left hsmall, ite_eq_left hsmall, hUB_assoc]
      have htight : 4 * Q * ((k + Q) / 2) ≤ 2 * (Q * k) + 2 * (Q * Q) := by
        have hdiv : 2 * ((k + Q) / 2) ≤ k + Q := Nat.mul_div_le (k + Q) 2
        have hm := Nat.mul_le_mul_left (2 * Q) hdiv
        calc 4 * Q * ((k + Q) / 2) = 2 * 2 * Q * ((k + Q) / 2) := by rfl
          _ = (2 * Q) * (2 * ((k + Q) / 2)) := by ac_rfl
          _ ≤ (2 * Q) * (k + Q) := hm
          _ = 2 * (Q * k) + 2 * (Q * Q) := by rw [Nat.mul_add]; ac_rfl
      have hQk_exp : Q * k ≤ 87866 * Q + 28 * (Q * B) := by
        have hm := Nat.mul_le_mul_left Q hk_bound
        calc Q * k ≤ Q * (87866 + 28 * B) := hm
          _ = 87866 * Q + 28 * (Q * B) := by rw [Nat.mul_add]; ac_rfl
      have hQB_16 : 16 * (Q * B) ≤ Q * (B * B) := by
        calc 16 * (Q * B) = Q * (16 * B) := by ac_rfl
          _ ≤ Q * (B * B) := Nat.mul_le_mul_left Q hBB_16B
      by_cases hp1 : p = 1
      · have hQ_val : Q = 4 := by dsimp [Q]; rw [hp1]
        have hU_val : U = 4 := by dsimp [U]; rw [hp1, hQ_val]
        have hlog1 : p.log2 = 0 := by rw [hp1]; decide
        have h4096 : 4096 * (B * B) ≤ a := by
          have hd := hdecomp
          rw [hlog1, hQ_val] at hd
          have : 1024 * 2 ^ 0 * 4 * (B * B) = 4096 * (B * B) := by
            show 4096 * (B * B) = 4096 * (B * B); rfl
          rw [hd, this] at hpow
          exact hpow
        have hQk_val : Q * k = 4 * k := by rw [hQ_val]
        have hQQ_val : Q * Q = 16 := by rw [hQ_val]
        have hUB_val : U * B = 4 * B := by rw [hU_val]
        omega
      · have hplog : 1 ≤ p.log2 := (Nat.le_log2 (by omega)).2 (by omega : 2 ^ 1 ≤ p)
        have hpow_log : 2 ≤ 2 ^ p.log2 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hplog
          simpa using this
        have hQBB_big : 2048 * (Q * (B * B)) ≤ a := by
          have h1 : 2048 ≤ 1024 * 2 ^ p.log2 := by omega
          have h2 : 2048 * Q * (B * B) ≤ (1024 * 2 ^ p.log2) * Q * (B * B) :=
            Nat.mul_le_mul_right (B * B) (Nat.mul_le_mul_right Q h1)
          have h3 : 2048 * (Q * (B * B)) = 2048 * Q * (B * B) := by ac_rfl
          rw [h3]
          exact Nat.le_trans h2 (hdecomp ▸ hpow)
        have hQk_le : Q ≤ k := by
          have : 4 * Q ≤ 2 * U := by
            dsimp [U]
            have := Nat.mul_le_mul_right Q (show 4 ≤ 2 * p by omega)
            calc 4 * Q = (4) * Q := rfl
              _ ≤ (2 * p) * Q := this
              _ = 2 * (p * Q) := by ac_rfl
          omega
        have hQQ_le : Q * Q ≤ Q * k := Nat.mul_le_mul_left Q hQk_le
        omega
    · rw [ite_eq_right hsmall, ite_eq_right hsmall, hUB_assoc]
      omega
  · show 14 * a.log2 + 87812 ≤ depth n + 14 * C
    dsimp [depth, n]
    omega

/-- Logarithmic deficit at slope `14⌊log₂ a⌋` for an arbitrary black left edge in a Rule 30 west
and arbitrary dynamics east of the interface, upgrading
`Rule30DrivenLogWindow.leftmost_masked_margin_log_three` from `3⌊log₂ a⌋` (and onset `2^(O(p 4^p))`)
to `14⌊log₂ a⌋` from `a ≥ 2^(2p + ⌊log₂ p⌋ + 18)`. -/
theorem leftmost_masked_margin_log_fourteen {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d : Int))) {p a b : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1)) :
    b + 14 * a.log2 + 87810 ≤ 2 * a + 14 * (2 * p + p.log2 + 18) + 2 * p * 4 ^ p + d := by
  obtain ⟨f, fw, fs, fe, fc⟩ := shift_to_edge_local west edge centre mask
  let C := 2 * p + p.log2 + 18
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  have hQeq : 4 ^ p = Q := by
    dsimp [Q]
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  rw [hQeq, Nat.mul_assoc 2 p Q]
  obtain ⟨htime, hspace, hk_log⟩ := wire_budget hp large
  let J := k + 2 * U * B + 2
  let S := J + 2
  let m_max := wireCap p a
  let H := wireRight p a
  change S + onset B + (2 * U * B + 6) * B + m_max ≤ a at htime
  change H + m_max + Q ≤ a at hspace
  change 14 * a.log2 + 87812 ≤ k + 14 * C at hk_log
  have hSJ : S = k + 2 * U * B + 4 ∧ J = k + 2 * U * B + 2 := ⟨rfl, rfl⟩
  have hH_ge : J + 1 ≤ H := by
    dsimp [H]; unfold wireRight; dsimp only
    change J + 1 ≤ if 2 * U ≤ k + Q then J + 3 + 4 * Q * ((k + Q) / 2) else J + 1
    split <;> omega
  suffices hmain : b - d + k ≤ 2 * a + 2 * U + 2 by omega
  apply Nat.le_of_not_lt
  intro hnear
  obtain ⟨q, hq, qsize, y, hy, sp, tm, agree⟩ := periodic_carpet fw hp fe fc
  change q ≤ Q at qsize
  have leU : p * q ≤ U := Nat.mul_le_mul_left p qsize
  obtain ⟨extLaw, extRoot⟩ := extDiag_recurrence fw fs S
  have basePref : Prefix (extDiag f S) k (onset B) B := boundary extLaw extRoot n
  rcases prefix_or_anchor extLaw extRoot (by dsimp [k, depth]; omega) (Nat.two_pow_pos _)
      basePref (2 * U * B + 3) with prefJ | ⟨w, hw_lo, hw_hi, _, hw_black⟩
  · -- Sparse branch: wheels `J` and `J + 1` both cycle with period `B` by age `a`.
    let L := (p * q) * B
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hp hq) (Nat.two_pow_pos _)
    have hstep_le : (2 * U * B + 3) * B ≤ (2 * U * B + 6) * B :=
      Nat.mul_le_mul_right B (by omega)
    have same (j : Nat) (hj1 : J ≤ j) (hj2 : j ≤ J + 1) :
        ∀ t, a ≤ t → mov f t (j : Int) = y t (j : Int) := by
      have fper : ∀ t, a ≤ t → mov f (t + L) (j : Int) = mov f t (j : Int) := by
        intro t ht
        have perB : PeriodFrom (extDiag f S j) (onset B + (2 * U * B + 3) * B) B :=
          prefJ j (by omega)
        have hmul := period_mul perB (p * q) (t - S) (by omega)
        rw [extDiag_eq f S j _ (by omega),
            extDiag_eq f S j (t - S) (by omega),
            show S + (t - S + (p * q) * B) = t + L by dsimp [L]; omega,
            show S + (t - S) = t by omega] at hmul
        exact hmul
      have yper : ∀ t, a ≤ t → y (t + L) (j : Int) = y t (j : Int) := by
        intro t _
        have hmul := periodic_iter (f := fun u => y u (j : Int)) (s := 0) (L := p * q)
          (fun u _ => tm u (j : Int)) B t (Nat.zero_le _)
        rwa [show B * (p * q) = L by dsimp [L]; rw [Nat.mul_comm]] at hmul
      apply tail_from_period_local hL fper yper
      intro r hr
      have hLB : L ≤ U * B := Nat.mul_le_mul_right B leU
      have hr_ub : r < U * B := Nat.lt_of_lt_of_le hr hLB
      have h2ub : 2 * U * B = 2 * (U * B) := by ac_rfl
      have obs : ∀ i : Int, (k : Int) ≤ i → i ≤ ((J + 1 : Nat) : Int) → mov f a i = y a i := by
        intro i lo hi
        exact agree i (by omega) (by omega)
      exact copy_forward_mov fw hy a r (k : Int) ((J + 1 : Nat) : Int)
        (by omega) obs (j : Int)
        (by omega) (by omega)
    exact no_adjacent_mov fw fs hy hq sp (by omega)
      (same J (Nat.le_refl _) (by omega))
      (by simpa using same (J + 1) (by omega) (Nat.le_refl _))
  · -- Dense / anchor branch: wheel `w ∈ [k, J]` gives a permanently black wire at `w + 2`.
    by_cases hbigk : 2 * U ≤ k + Q
    · have hcap_eq : m_max = (k + Q) / 2 := by
        dsimp [m_max]; unfold wireCap; dsimp only
        exact ite_eq_left hbigk
      have hH_eq : H = J + 3 + 4 * Q * m_max := by
        dsimp [H]; unfold wireRight; dsimp only
        rw [hcap_eq]
        exact ite_eq_left hbigk
      have hsmall_case : 2 * U ≤ k + q ∨ k + q < 2 * U := by omega
      rcases hsmall_case with hkq | hkq_lt
      · let m_steps := (k + q - 2 * U) / 2
        have hm_le : m_steps ≤ m_max := by rw [hcap_eq]; dsimp [m_steps]; omega
        let K : Int := 2 * (m_steps : Int) - (q : Int)
        have hblack_mov : ∀ u, a - m_steps ≤ u → mov f u ((w : Int) + 2) = true := by
          intro u hu
          have hmul : (w - k + 4) * B ≤ (2 * U * B + 6) * B :=
            Nat.mul_le_mul_right B (by omega)
          have hwait : onset B + (w - k + 4) * B ≤ u - S := by omega
          have hb_ext := hw_black (u - S) (by dsimp [B] at hwait; exact hwait)
          rw [extDiag_eq f S (w + 2) (u - S) (by omega),
              show S + (u - S) = u by omega] at hb_ext
          exact hb_ext
        have hmul_far : 4 * q * m_steps ≤ 4 * Q * m_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 qsize) hm_le
        have hwire := driven_wire_mov fw fs hy hq (Nat.mul_pos hp hq) sp tm
          (a - m_steps) m_steps w (K := K) (H := (H : Int)) hblack_mov
          (by dsimp [K, m_steps]; omega)
          (by rw [← show ((4 * q * m_steps : Nat) : Int) = 4 * (q : Int) * (m_steps : Int) by simp, hH_eq]; omega)
          (by omega)
          (fun i lo hi => by
            rw [Nat.sub_add_cancel (by omega : m_steps ≤ a)]
            exact agree i (by dsimp [K, m_steps] at lo; omega) (by omega))
        dsimp [K] at hwire
        omega
      · have at_neg := agree (-(q : Int)) (by omega) (by omega)
        have at_zero := agree 0 (by omega) (by omega)
        change mov f a (-(q : Int)) = y a (-(q : Int)) at at_neg
        change mov f a 0 = y a 0 at at_zero
        rw [mov_dark fw fs a _ (by omega)] at at_neg
        rw [mov_edge fw fs a] at at_zero
        have e := sp a (-(q : Int))
        rw [show -(q : Int) + q = 0 by omega, ← at_neg, ← at_zero] at e
        exact Bool.noConfusion e
    · have at_neg := agree (-(q : Int)) (by omega) (by omega)
      have at_zero := agree 0 (by omega) (by omega)
      change mov f a (-(q : Int)) = y a (-(q : Int)) at at_neg
      change mov f a 0 = y a 0 at at_zero
      rw [mov_dark fw fs a _ (by omega)] at at_neg
      rw [mov_edge fw fs a] at at_zero
      have e := sp a (-(q : Int))
      rw [show -(q : Int) + q = 0 by omega, ← at_neg, ← at_zero] at e
      exact Bool.noConfusion e

/-- Single-seed specialization of `leftmost_masked_margin_log_fourteen`: any shared `p`-periodic
window of the centre and its OR-mask starting at `a ≥ 2^(2p + ⌊log₂ p⌋ + 18)` loses at least
`14⌊log₂ a⌋ + 87,810 - 14(2p + ⌊log₂ p⌋ + 18) - 2p·4^p` ticks from doubling. -/
theorem free_masked_margin_log_fourteen {p a b : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) (centre : Window cell 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (cell (t + p) 0 || cell (t + p) 1) = (cell t 0 || cell t 1)) :
    b + 14 * a.log2 + 87810 ≤ 2 * a + 14 * (2 * p + p.log2 + 18) + 2 * p * 4 ^ p := by
  have h := leftmost_masked_margin_log_fourteen (h := cell) (d := 0)
    (fun _ _ _ => rfl)
    ⟨by rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩
    hp large centre mask
  omega
end

end Ruliology.CellularAutomata.Rule30BlackClockReach
