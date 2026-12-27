module

public import Ruliology.CellularAutomata.Rule30Quiet
public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30DrivenClockWindow
public import Ruliology.CellularAutomata.Rule30GateTrapBranching

/-!
# Sharp calendar breaks, overlap-spectrum jumps, and logarithmic deadlines in Rule 30

This module builds on `Rule30Quiet` (`Templates`, `front`) and extends calendar-break
detection in four directions:

1. Arbitrary alphabets `α` and arbitrary window widths `w ≥ p ≥ d`: lag-`p` detection
   (`detect`), complete internal slip-mask characterization of shortest switches
   (`Switch`, `alternative`), arbitrary-age converse and optimality (`realize`, `sharp`),
   and seam-preserving width transport (`trim`, `longer`).
2. Overlap-spectrum jump theorem (`CanonicalSwitch`, `canonical_of_overlap`,
   `jump_of_excluded_seams`): if every distinct calendar pair agreeing on `d₂` samples
   lies in a maximal agreement seam `[m, m + M)` whose canonical `(bL, bR)` switch is
   excluded on `x`, then a lag-`p` slip forces `w - d₂` consecutive failed starts at
   every width `w ≥ max p (max bL bR)`.
3. Upgraded Rule 30 deadlines: constant `-87,834` saving on the single seed via
   `Rule30Quiet.front` (`observed_run_front`), and explicit logarithmic `-14 ⌊log₂ a⌋`
   savings for every driven left-bounded west (`leftmost_detect_log`, `leftmost_run_log`,
   `seed_run_log`, `eastern_run_log`) via `Rule30DrivenClockWindow`.
4. Condrey's 29-calendar `0111` family: kernel-checked overlap-spectrum classification
   (`family_overlap_ten_classification`, showing zero new overlaps of lengths `12, 11, 10`
   so `d₂ = 10`), upgrading the width-32 (unrestricted) and width-30 (component `A`)
   jump from `w - 13` to `w - 10` (`family_jump_to_ten`), together with kernel-checked
   `driven31` (`w - 14` at `w = 31`), a 27-state 13-bit universal `0^∞` wall trap
   (`trap13_all_zero`), and `condrey12002928_sharp_all_w` proving `w - 10` is sharp across
   every width `28 ≤ w ≤ 149` (and stays all-zero forever from sample `155`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CalendarBreaks

set_option autoImplicit false

/-! ## Section 1: Arbitrary-width calendar breaks and overlap-spectrum jumps -/

section General

variable {α : Type} {D : (Nat → α) → Prop} {x f g : Nat → α} {p d w k u v : Nat}

/-- Every member of `D` has period `p`. -/
def Cyclic (D : (Nat → α) → Prop) (p : Nat) : Prop :=
  ∀ f, D f → ∀ i, f (i + p) = f i

/-- Stream `x` agrees with `f` on `[a, a + n)`. -/
def Reads (x f : Nat → α) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a + n → x i = f i

/-- Any `d` consecutive readings identify a member of `D`. -/
def Identifies (D : (Nat → α) → Prop) (d : Nat) : Prop :=
  ∀ f g, D f → D g → ∀ a, Reads f g a d → f = g

/-- Window `[a, a + w)` of `x` matches some member of `D`. -/
def Hit (D : (Nat → α) → Prop) (x : Nat → α) (w a : Nat) : Prop :=
  ∃ f, D f ∧ Reads x f a w

/-- `n` consecutive window starts from `a` all fail `D` at width `w`. -/
def Misses (D : (Nat → α) → Prop) (x : Nat → α) (w a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a + n → ¬ Hit D x w i

/-- Bridge from `Rule30Quiet.Templates` (kit S54) into the general framework. -/
theorem of_templates {F : (Nat → Bool) → Prop} (R : Rule30Quiet.Templates F p d) :
    Cyclic F p ∧ Identifies F d :=
  ⟨R.periodic, fun f g hf hg a h =>
    R.determined f g hf hg a (fun i hi => h (a + i) (by omega) (by omega))⟩

/-- Neighbouring successes agree on their whole reference if the overlap suffices. -/
theorem join (key : Identifies D d) (df : D f) (dg : D g)
    (left : Reads x f u w) (right : Reads x g v w)
    (ord : u ≤ v) (room : v + d ≤ u + w) : f = g :=
  key f g df dg v fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))

/-- A change between two references excludes every intervening start
which overlaps both given windows by at least `d` letters. -/
theorem between (key : Identifies D d) (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g v w)
    (short : v + d ≤ u + w + 1) : ∀ i, u < i → i < v → ¬ Hit D x w i := by
  rintro i lo hi ⟨h, dh, hit⟩
  exact diff ((join key df dh left hit (by omega) (by omega)).trans
    (join key dh dg hit right (by omega) (by omega)))

private theorem lastHit (D : (Nat → α) → Prop) (x : Nat → α) (w k : Nat)
    (some : ∃ j, j ≤ k ∧ Hit D x w j) :
    ∃ j, j ≤ k ∧ Hit D x w j ∧ ∀ t, j < t → t ≤ k → ¬ Hit D x w t := by
  induction k with
  | zero =>
    obtain ⟨j, l, h⟩ := some
    exact ⟨j, l, h, by intros; omega⟩
  | succ k ih =>
    by_cases e : Hit D x w (k + 1)
    · exact ⟨k + 1, by omega, e, by intros; omega⟩
    obtain ⟨i, h, g⟩ := some
    have ne : i ≠ k + 1 := fun eq => e (eq ▸ g)
    obtain ⟨j, l, a, b⟩ := ih ⟨i, by omega, g⟩
    exact ⟨j, by omega, a, fun t lo hi ok =>
      b t lo (by have : t ≠ k + 1 := fun eq => e (eq ▸ ok); omega) ok⟩

/-- A lag-`p` slip forces `w - d` consecutive failed starts near `k`. -/
theorem detect (cyc : Cyclic D p) (key : Identifies D d) (dp : d ≤ p)
    (pw : p ≤ w) (early : w - d ≤ k + 1) (slip : x k ≠ x (k + p)) :
    ∃ s, k + 1 ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d) := by
  by_cases h : ∃ i, k + 1 ≤ i + (w - d) ∧ i ≤ k ∧ Hit D x w i
  · obtain ⟨i, lo, hi, ok⟩ := h
    obtain ⟨j, lj, ⟨f, df, F⟩, last⟩ := lastHit D x w k ⟨i, hi, ok⟩
    have ij : i ≤ j := Nat.le_of_not_gt fun lt => last i lt hi ok
    have gap : j + w ≤ k + p := by
      apply Nat.le_of_not_gt
      intro ne
      apply slip
      rw [F k lj (by omega), F (k + p) (by omega) (by omega), cyc f df]
    refine ⟨j + 1, by omega, by omega, ?_⟩
    intro t l r good
    by_cases htk : t ≤ k
    · exact last t (by omega) htk good
    obtain ⟨g, dg, G⟩ := good
    have eq := join key df dg F G (by omega) (by omega)
    apply slip
    rw [F k lj (by omega), G (k + p) (by omega) (by omega), ← eq, cyc f df]
  · exact ⟨k + 1 - (w - d), by omega, by omega, fun i l r ok => h ⟨i, by omega, by omega, ok⟩⟩

/-- A shortest switch starts at `u`, with the next hit at `u + w - d + 1`.
The mask specifies all internal comparisons, including both ends. -/
structure Switch (D : (Nat → α) → Prop) (x : Nat → α) (p d w u : Nat) : Prop where
  rejected : Misses D x w (u + 1) (w - d)
  records : ∃ f g, D f ∧ D g ∧ f ≠ g ∧ Reads x f u w ∧ Reads x g (u + w - d + 1) w ∧
    Reads f g (u + w - d + 1) (d - 1) ∧
    x (u + w - p) ≠ x (u + w) ∧ x (u + w - d) ≠ x (u + w - d + p) ∧
    ∀ t, u ≤ t → t + p < u + w - d + 1 + w →
      (x t ≠ x (t + p) ↔ u + w - p ≤ t ∧ t ≤ u + w - d ∧ f t ≠ g t)

/-- Construct a shortest switch from two distinct hits sharing `d - 1` readings. -/
theorem switch_of_hits (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pw : p ≤ w)
    (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g (u + w - d + 1) w) :
    Switch D x p d w u := by
  have overlap : Reads f g (u + w - d + 1) (d - 1) := fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))
  have a : f (u + w) ≠ g (u + w) := by
    intro e
    apply diff
    apply key f g df dg (u + w - d + 1)
    intro i lo hi
    by_cases l : i = u + w
    · exact l.symm ▸ e
    · exact overlap i lo (by omega)
  have b : f (u + w - d) ≠ g (u + w - d) := by
    intro e
    apply diff
    apply key f g df dg (u + w - d)
    intro i lo hi
    by_cases l : i = u + w - d
    · exact l.symm ▸ e
    · exact overlap i (by omega) (by omega)
  refine ⟨fun t lo hi => between key df dg diff left right (by omega) t (by omega) (by omega),
    f, g, df, dg, diff, left, right, overlap, ?_, ?_, ?_⟩
  · rw [left _ (by omega) (by omega), right _ (by omega) (by omega)]
    have eq := cyc f df (u + w - p)
    rw [Nat.sub_add_cancel (by omega : p ≤ u + w)] at eq
    rwa [← eq]
  · rw [left _ (by omega) (by omega), right _ (by omega) (by omega), cyc g dg]
    exact b
  · intro i lo hi
    by_cases l : i + p < u + w
    · rw [left i lo (by omega), left _ (by omega) l, cyc f df]
      simp [show ¬ u + w - p ≤ i by omega]
    by_cases r : u + w - d + 1 ≤ i
    · rw [right i r (by omega), right _ (by omega) hi, cyc g dg]
      simp [show ¬ i ≤ u + w - d by omega]
    rw [left i lo (by omega), right _ (by omega) hi, cyc g dg]
    simp [show u + w - p ≤ i by omega, show i ≤ u + w - d by omega]

/-- Either `w - d + 1` consecutive starts fail or a shortest switch occurs across `k`. -/
theorem alternative (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (early : w - d ≤ k) (slip : x k ≠ x (k + p)) :
    (∃ s, k ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d + 1)) ∨
    ∃ u, u + w - p ≤ k ∧ k ≤ u + w - d ∧ Switch D x p d w u := by
  obtain ⟨s, l, r, bad⟩ := detect cyc key dp pw (by omega) slip
  by_cases left : Hit D x w (s - 1)
  · by_cases right : Hit D x w (s + (w - d))
    · obtain ⟨f, df, F⟩ := left
      obtain ⟨g, dg, G⟩ := right
      rw [show s + (w - d) = s - 1 + w - d + 1 by omega] at G
      refine Or.inr ⟨s - 1, by omega, by omega,
        switch_of_hits cyc key pos dp pw df dg ?_ F G⟩
      intro e
      apply slip
      rw [F _ (by omega) (by omega), G (k + p) (by omega) (by omega), ← e, cyc f df]
    · exact Or.inl ⟨s, by omega, r, fun i a b h => by
        by_cases eq : i = s + (w - d)
        · exact right (eq ▸ h)
        · exact bad i a (by omega) h⟩
  · exact Or.inl ⟨s - 1, by omega, by omega, fun i a b h => by
      by_cases eq : i = s - 1
      · exact left (eq ▸ h)
      · exact bad i (by omega) (by omega) h⟩

/-- Shortest switches survive shrinking both windows toward the common seam. -/
theorem trim {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (sw : Switch D x p d w u) : Switch D x p d b (u + w - b) := by
  obtain ⟨f, g, df, dg, ne, F, G, _⟩ := sw.records
  apply switch_of_hits cyc key pos dp pb df dg ne
  · exact fun i lo hi => F i (by omega) (by omega)
  · exact fun i lo hi => G i (by omega) (by omega)

/-- Excluding shortest switches at width `b` forces `w - d + 1` failures at all `w ≥ b`. -/
theorem longer {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (early : w - d ≤ k) (slip : x k ≠ x (k + p))
    (no : ∀ v, v + b - p ≤ k → k ≤ v + b - d → ¬ Switch D x p d b v) :
    ∃ s, k ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d + 1) := by
  rcases alternative cyc key pos dp (by omega : p ≤ w) early slip with h | ⟨u, l, r, sw⟩
  · exact h
  · exact (no (u + w - b) (by omega) (by omega) (trim cyc key pos dp pb bw sw)).elim

private theorem shift (cyc : Cyclic D p) (df : D f) (i n : Nat) :
    f (i + n * p) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, cyc f df, ih]

/-- Any unequal pair agreeing on `d - 1` samples gives a stream with exactly `w - d`
total failed starts, placed arbitrarily late. -/
theorem realize (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (df : D f) (dg : D g) (diff : f ≠ g)
    {b : Nat} (agree : Reads f g b (d - 1)) (age : Nat) :
    ∃ (y : Nat → α) (j : Nat), age ≤ j ∧ Switch D y p d w j ∧
      (∀ t, y t = if t < j + w then f t else g t) ∧
      (∀ t, ¬ Hit D y w t ↔ j < t ∧ t ≤ j + w - d) ∧
      ∀ t, y t ≠ y (t + p) ↔ j + w - p ≤ t ∧ t ≤ j + w - d ∧ f t ≠ g t := by
  let n := age + w + 1
  have big : age + w + 1 ≤ n * p := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ p by omega)
    rw [Nat.mul_one] at h
    exact h
  let j := b + n * p - (w - d + 1)
  have lj : age ≤ j := by unfold j; omega
  have start : j + w - d + 1 = b + n * p := by unfold j; omega
  let y := fun t => if t < j + w then f t else g t
  have left : ∀ i, i < j + w → y i = f i := fun i h => ite_eq_left h
  have right (i : Nat) (hi : j + w - d + 1 ≤ i) : y i = g i := by
    by_cases lt : i < j + w
    · rw [left _ lt]
      have a := agree (i - n * p) (by omega) (by omega)
      have s := shift cyc df (i - n * p) n
      have t := shift cyc dg (i - n * p) n
      rw [Nat.sub_add_cancel (by omega : n * p ≤ i)] at s t
      exact s.trans (a.trans t.symm)
    · exact ite_eq_right lt
  have sw := switch_of_hits (x := y) (u := j) cyc key pos dp pw df dg diff
    (fun i _ hi => left i hi) (fun i lo _ => right i lo)
  refine ⟨y, j, lj, sw, fun _ => rfl, ?_, ?_⟩
  · intro t
    constructor
    · intro bad
      by_cases l : t ≤ j
      · exact (bad ⟨f, df, fun i _ hi => left i (by omega)⟩).elim
      by_cases r : t ≤ j + w - d
      · exact ⟨by omega, r⟩
      · exact (bad ⟨g, dg, fun i lo _ => right i (by omega)⟩).elim
    · rintro ⟨l, r⟩
      exact sw.rejected t (by omega) (by omega)
  · intro t
    by_cases l : t + p < j + w
    · rw [left t (by omega), left _ l, cyc f df]
      simp [show ¬ j + w - p ≤ t by omega]
    by_cases r : j + w - d + 1 ≤ t
    · rw [right t r, right _ (by omega), cyc g dg]
      simp [show ¬ t ≤ j + w - d by omega]
    rw [left _ (by omega), right _ (by omega), cyc g dg]
    simp [show j + w - p ≤ t by omega, show t ≤ j + w - d by omega]

/-- If `d` is minimal, no positive improvement of `w - d` is possible on free streams. -/
theorem sharp (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (prev : ¬ Identifies D (d - 1)) (age : Nat) :
    ∃ (y : Nat → α) (k : Nat), age ≤ k ∧ y k ≠ y (k + p) ∧
      (∃ s, Misses D y w s (w - d)) ∧ ∀ s, ¬ Misses D y w s (w - d + 1) := by
  apply Classical.byContradiction
  intro no
  apply prev
  intro f g df dg b agree
  apply Classical.byContradiction
  intro diff
  obtain ⟨y, j, l, sw, _, bad, _⟩ := realize cyc key pos dp pw df dg diff agree age
  obtain ⟨_, _, _, _, _, _, _, _, first, _⟩ := sw.records
  refine no ⟨y, j + w - p, by omega, by rwa [Nat.sub_add_cancel (by omega : p ≤ j + w)],
    ⟨j + 1, sw.rejected⟩, ?_⟩
  intro s h
  have a := (bad s).mp (h s (by omega) (by omega))
  have z := (bad (s + (w - d))).mp (h _ (by omega) (by omega))
  omega

/-- A canonical switch across an agreement seam `[m, m + M)` of distinct calendars `f, g`,
reading `f` on `[m + M - bL, m + M)` and `g` on `[m, m + bR)`. -/
def CanonicalSwitch (D : (Nat → α) → Prop) (x f g : Nat → α)
    (bL bR m M : Nat) : Prop :=
  D f ∧ D g ∧ f ≠ g ∧ M ≤ bL ∧ M ≤ bR ∧ bL ≤ m + M ∧
  Reads x f (m + M - bL) bL ∧ Reads x g m bR ∧ Reads f g m M

/-- Any two overlapping `w`-window hits on distinct calendars whose overlap lies inside
an agreement seam `[m, m + M)` (`M ≤ w`) automatically produce the trimmed canonical
switch at every `(bL, bR)` with `M ≤ bL, bR ≤ w`. -/
theorem canonical_of_overlap {m M bL bR : Nat}
    (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g v w)
    (ov : v < u + w) (inL : m ≤ v) (inR : u + w ≤ m + M)
    (seam : Reads f g m M) (hbL1 : M ≤ bL) (hbL2 : bL ≤ w)
    (hbR1 : M ≤ bR) (hbR2 : bR ≤ w) :
    CanonicalSwitch D x f g bL bR m M := by
  have hu : u ≤ m + M - w := by omega
  have hmb : w ≤ m + M := by omega
  have hum : u ≤ m := by omega
  refine ⟨df, dg, diff, hbL1, hbR1, by omega, ?_, ?_, seam⟩
  · intro i lo hi
    by_cases hiu : i < u + w
    · exact left i (by omega) hiu
    · have h1 := right i (by omega) (by omega)
      have h2 := seam i (by omega) (by omega)
      exact h1.trans h2.symm
  · intro i lo hi
    by_cases hiv : v ≤ i
    · exact right i hiv (by omega)
    · have h1 := left i (by omega) (by omega)
      have h2 := seam i lo (by omega)
      exact h1.trans h2

/-- Overlap-spectrum jump theorem: if every distinct pair `(f, g)` agreeing on `d₂`
consecutive samples `[a, a + d₂)` sits inside a right-maximal seam `[m, m + M)` whose
canonical `(bL, bR)` switch is excluded on `x`, then a lag-`p` slip forces `w - d₂`
consecutive failed starts at every width `w ≥ max p (max bL bR)`. -/
theorem jump_of_excluded_seams {d₂ bL bR : Nat}
    (cyc : Cyclic D p) (pos : 0 < d₂) (dp : d₂ ≤ p) (pw : p ≤ w)
    (hbLw : bL ≤ w) (hbRw : bR ≤ w)
    (early : w - d₂ ≤ k + 1) (slip : x k ≠ x (k + p))
    (no_seam : ∀ f g, D f → D g → f ≠ g → ∀ a, Reads f g a d₂ →
      ∃ m M, M ≤ bL ∧ M ≤ bR ∧ m ≤ a ∧ a + d₂ ≤ m + M ∧
        Reads f g m M ∧ f (m + M) ≠ g (m + M) ∧
        ¬ CanonicalSwitch D x f g bL bR m M) :
    ∃ s, k + 1 ≤ s + (w - d₂) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d₂) := by
  by_cases h : ∃ i, k + 1 ≤ i + (w - d₂) ∧ i ≤ k ∧ Hit D x w i
  · obtain ⟨i, lo, hi, ok⟩ := h
    obtain ⟨j, lj, ⟨f, df, F⟩, last⟩ := lastHit D x w k ⟨i, hi, ok⟩
    have ij : i ≤ j := Nat.le_of_not_gt fun lt => last i lt hi ok
    have gap : j + w ≤ k + p := by
      apply Nat.le_of_not_gt
      intro ne
      apply slip
      rw [F k lj (by omega), F (k + p) (by omega) (by omega), cyc f df]
    refine ⟨j + 1, by omega, by omega, ?_⟩
    intro t l r good
    by_cases htk : t ≤ k
    · exact last t (by omega) htk good
    obtain ⟨g, dg, G⟩ := good
    have diff : f ≠ g := by
      intro eq
      apply slip
      rw [F k lj (by omega), G (k + p) (by omega) (by omega), ← eq, cyc f df]
    have agree : Reads f g t d₂ := fun q q1 q2 =>
      (F q (by omega) (by omega)).symm.trans (G q q1 (by omega))
    obtain ⟨m, M, hML, hMR, hmt, htm, seam, hmax, hexcl⟩ := no_seam f g df dg diff t agree
    have hov : j + w ≤ m + M := by
      apply Nat.le_of_not_gt
      intro hgt
      exact hmax ((F (m + M) (by omega) (by omega)).symm.trans (G (m + M) (by omega) (by omega)))
    exact hexcl (canonical_of_overlap df dg diff F G (by omega) hmt hov seam hML hbLw hMR hbRw)
  · exact ⟨k + 1 - (w - d₂), by omega, by omega, fun i l r ok => h ⟨i, by omega, by omega, ok⟩⟩

end General

/-! ## Section 2: Single-seed and left-bounded Rule 30 deadlines -/

section Deadlines

open Rule30EdgeLocation Rule30DrivenWindow.Carpet Rule30DrivenLogWindow Rule30DrivenClockWindow

/-- The masked three-symbol observation `(h t 0, h t 0 || h t 1)` of any history `h`. -/
def obsH (h : History) (t : Nat) : Bool × Bool :=
  (h t 0, h t 0 || h t 1)

/-- One discrepancy from any settling certificate works simultaneously for every
eligible calendar family and window width. -/
theorem observed_detect {a p K P S : Nat} (cert : Settled K P S)
    (hp : 0 < P) (lag : 0 < p) (width : K ≤ a + p) (age : S ≤ a + p) :
    ∃ k, a ≤ k ∧ k + K + 1 ≤ 2 * a + p + 2 * P ∧ observed k ≠ observed (k + p) ∧
      ∀ (C : (Nat → Bool × Bool) → Prop) (r n : Nat),
        Cyclic C p → Identifies C r → r ≤ p → p ≤ n → n - r ≤ a + 1 →
        ∃ s, k + 1 ≤ s + (n - r) ∧ s + n ≤ k + p + 1 ∧ Misses C observed n s (n - r) := by
  have ex : ∃ i, i < a + p + 2 * P - K ∧ observed (a + i) ≠ observed (a + i + p) := by
    apply Classical.byContradiction
    intro no
    have rep : ∀ i < a + p + 2 * P - K, observed (a + p + i) = observed (a + i) := by
      intro i hi
      rw [show a + p + i = a + i + p by omega]
      exact Eq.symm (Classical.byContradiction fun e => no ⟨i, hi, e⟩)
    have lim := repeat_bound hp width cert age (by omega : a < a + p) rep
    omega
  obtain ⟨i, l, ne⟩ := ex
  exact ⟨a + i, by omega, by omega, ne, fun _ _ _ c h r w m => detect c h r w (by omega) ne⟩

/-- Unconditional single-seed break run from any date `a`, including genesis. -/
theorem observed_run {C : (Nat → Bool × Bool) → Prop} {p d w : Nat}
    (cyc : Cyclic C p) (key : Identifies C d) (lag : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) (a : Nat) :
    ∃ s, a ≤ s ∧ s + d ≤ 2 * a + (w - d) + 2 * p ∧ Misses C observed w s (w - d) := by
  obtain ⟨k, lo, hi, _, all⟩ := observed_detect (a := a + (w - d) - 1)
    (of_return (K := 0) (P := 1) (T := 0) (by decide)) (by decide) lag (by omega) (by omega)
  obtain ⟨s, l, r, bad⟩ := all C d w cyc key dp pw (by omega)
  exact ⟨s, by omega, by omega, bad⟩

/-- Single-seed break run saving `87,834` ticks from `Rule30Quiet.front`. -/
theorem observed_run_front {C : (Nat → Bool × Bool) → Prop} {p d w : Nat}
    (cyc : Cyclic C p) (key : Identifies C d) (lag : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) {a : Nat} (old : 176969 ≤ a + (w - d) + p) :
    ∃ s, a ≤ s ∧ s + d + 87834 ≤ 2 * a + (w - d) + 2 * p ∧ Misses C observed w s (w - d) := by
  obtain ⟨k, lo, hi, _, all⟩ := observed_detect (a := a + (w - d) - 1)
    Rule30Quiet.front (by decide) lag (by omega) (by omega)
  obtain ⟨s, l, r, bad⟩ := all C d w cyc key dp pw (by omega)
  exact ⟨s, by omega, by omega, bad⟩

/-- Explicit logarithmic lag-`p` discrepancy for every driven left-bounded west,
simultaneously serving every eligible calendar family and width. -/
theorem leftmost_detect_log {h : History} (west : West h)
    {d₀ : Nat} (edge : LeftmostAt h 0 (-(d₀ : Int))) {p a : Nat}
    (hp : 0 < p) (large : 2 ^ (2 * p + 18) ≤ a) :
    ∃ k, a ≤ k ∧ k + 14 * a.log2 + 87558 ≤ 2 * a + 27 * p + 2 * (p * 4 ^ p) + d₀ ∧
      obsH h k ≠ obsH h (k + p) ∧
      ∀ (C : (Nat → Bool × Bool) → Prop) (r n : Nat),
        Cyclic C p → Identifies C r → r ≤ p → p ≤ n → n - r ≤ a + 1 →
        ∃ s, k + 1 ≤ s + (n - r) ∧ s + n ≤ k + p + 1 ∧ Misses C (obsH h) n s (n - r) := by
  let b := 2 * a + 28 * p + 2 * (p * 4 ^ p) + d₀ + 1 - (14 * a.log2 + 87558)
  have hlog : 2 * p + 18 ≤ a.log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large))).2 large
  have hpow : 1 ≤ 4 ^ p := Nat.one_le_pow p 4 (by decide)
  have hlt : 14 * a.log2 + 87558 ≤ a + 28 * p + 2 * (p * 4 ^ p) + d₀ := by
    have h18 : 2 ^ 18 ≤ a := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
    have hlog_le : 14 * a.log2 + 87558 ≤ a := by
      have hl : a.log2 < 2 ^ (a.log2 - 14) * 16384 := by
        have hlt2 := Nat.lt_two_pow_self (n := a.log2)
        have h1 : 2 ^ a.log2 = 2 ^ (a.log2 - 14) * 2 ^ 14 := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      have ha1 : 2 ^ a.log2 ≤ a :=
        Nat.log2_self_le (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 18) h18))
      have h14 : 14 * a.log2 ≤ 2 ^ (a.log2 - 1) := by
        have h20 : 20 ≤ a.log2 := by omega
        have hpow_lin : ∀ m : Nat, 20 ≤ m → 14 * m ≤ 2 ^ (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases h20' : m = 19
            · subst h20'; decide
            · have hm20 : 20 ≤ m := by omega
              have hprev := ih hm20
              rcases m with _ | m
              · omega
              · simp only [Nat.add_sub_cancel, Nat.pow_succ] at hprev ⊢
                omega
        exact hpow_lin a.log2 h20
      have hhalf : 2 * 2 ^ (a.log2 - 1) = 2 ^ a.log2 := by
        have hpos : 1 ≤ a.log2 := by omega
        rcases h : a.log2 with _ | k
        · omega
        · simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega
      have h20 : 2 ^ 20 ≤ a :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 20 ≤ 2 * p + 18)) large
      omega
    omega
  have ex : ∃ k, a ≤ k ∧ k + p < b ∧ obsH h k ≠ obsH h (k + p) := by
    apply Classical.byContradiction
    intro no
    have centre : Window h 0 a b p := fun t ht1 ht2 => by
      have eq := Classical.byContradiction fun ne =>
        no ⟨t, ht1, ht2, fun hEq => ne (congrArg Prod.fst hEq)⟩
      exact eq.symm
    have mask : ∀ t, a ≤ t → t + p < b → (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1) :=
      fun t ht1 ht2 => by
        have eq := Classical.byContradiction fun ne =>
          no ⟨t, ht1, ht2, fun hEq => ne (congrArg Prod.snd hEq)⟩
        exact eq.symm
    have bound := leftmost_masked_margin_log_fourteen west edge hp large centre mask
    dsimp [b] at bound
    omega
  obtain ⟨k, hk1, hk2, hne⟩ := ex
  refine ⟨k, hk1, ?_, hne, fun _ _ _ c r hr hw hm => detect c r hr hw (by omega) hne⟩
  dsimp [b] at hk2
  omega

/-- Logarithmic `-14 ⌊log₂ a⌋` break deadline for every driven left-bounded west. -/
theorem leftmost_run_log {h : History} (west : West h)
    {d₀ : Nat} (edge : LeftmostAt h 0 (-(d₀ : Int)))
    {C : (Nat → Bool × Bool) → Prop} {p d w a : Nat}
    (cyc : Cyclic C p) (key : Identifies C d) (hp : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) (large : 2 ^ (2 * p + 18) ≤ a + (w - d) - 1) :
    ∃ s, a ≤ s ∧
      s + d + 14 * (a + (w - d) - 1).log2 + 87558 ≤
        2 * a + (w - d) + 28 * p + 2 * (p * 4 ^ p) + d₀ ∧
      Misses C (obsH h) w s (w - d) := by
  obtain ⟨k, lo, hi, _, all⟩ := leftmost_detect_log west edge hp large
  obtain ⟨s, l, r, bad⟩ := all C d w cyc key dp pw (by omega)
  exact ⟨s, by omega, by omega, bad⟩

/-- Single-seed logarithmic `-14 ⌊log₂ a⌋` break deadline (zero west offset). -/
theorem seed_run_log {C : (Nat → Bool × Bool) → Prop} {p d w a : Nat}
    (cyc : Cyclic C p) (key : Identifies C d) (hp : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) (large : 2 ^ (2 * p + 18) ≤ a + (w - d) - 1) :
    ∃ s, a ≤ s ∧
      s + d + 14 * (a + (w - d) - 1).log2 + 87558 ≤
        2 * a + (w - d) + 28 * p + 2 * (p * 4 ^ p) ∧
      Misses C observed w s (w - d) := by
  have west : West Rule30Jen.cell := fun _ _ _ => rfl
  have edge : LeftmostAt Rule30Jen.cell 0 (-((0 : Nat) : Int)) :=
    ⟨rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩
  obtain ⟨s, h1, h2, h3⟩ := leftmost_run_log west edge cyc key hp dp pw room large
  exact ⟨s, h1, by omega, h3⟩

/-- Logarithmic `-14 ⌊log₂ u⌋` sampled eastern break deadline on any finite periodic
centre stretch of arbitrary stride `q ≥ 1` (`cell t 0 = false ↔ ∃ k, t = T + q * k`),
upgrading `Rule30Quiet.finite_off` from fixed `-87,835` and `q = 4` to logarithmic
margin, arbitrary stride `q`, and arbitrary window width `w ≥ p`. -/
theorem eastern_run_log {F : (Nat → Bool) → Prop} {q T p d w a : Nat}
    (cyc : Cyclic F p) (key : Identifies F d) (hq : 0 < q) (hp : 0 < p)
    (dp : d ≤ p) (pw : p ≤ w) (room : d < w) (ha : T ≤ a)
    (large : 2 ^ (2 * (q * p) + 18) ≤ a + q * (w - d - 1))
    (run : ∀ t, a + q * (w - d - 1) ≤ t →
      t + 14 * (a + q * (w - d - 1)).log2 + 87558 ≤
        2 * (a + q * (w - d - 1)) + 28 * (q * p) + 2 * (q * p * 4 ^ (q * p)) →
      (Rule30Jen.cell t 0 = false ↔ ∃ k : Nat, t = T + q * k)) :
    ∃ s, a ≤ T + q * s ∧
      T + q * (s + (w - d - 1)) + 14 * (a + q * (w - d - 1)).log2 + 87558 ≤
        2 * (a + q * (w - d - 1)) + 28 * (q * p) + 2 * (q * p * 4 ^ (q * p)) ∧
      Misses F (Rule30Quiet.samples q T) w s (w - d) := by
  let u := a + q * (w - d - 1)
  have west : West Rule30Jen.cell := fun _ _ _ => rfl
  have edge : LeftmostAt Rule30Jen.cell 0 (-((0 : Nat) : Int)) :=
    ⟨rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩
  obtain ⟨t, ht1, ht2, hne, _⟩ :=
    leftmost_detect_log west edge (p := q * p) (a := u) (Nat.mul_pos hq hp) large
  have hsame : Rule30Jen.cell t 0 = Rule30Jen.cell (t + q * p) 0 := by
    have hiff : Rule30Jen.cell t 0 = false ↔ Rule30Jen.cell (t + q * p) 0 = false := by
      rw [run t ht1 (by dsimp [u] at ht2 ⊢; omega),
          run (t + q * p) (by omega) (by dsimp [u] at ht2 ⊢; omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + p, by rw [Nat.mul_add]; omega⟩
      · rintro ⟨k, hk⟩
        have hqp : q * p ≤ q * k := by omega
        have hpk : p ≤ k := Nat.le_of_mul_le_mul_left hqp hq
        exact ⟨k - p, by rw [Nat.mul_sub]; omega⟩
    cases c1 : Rule30Jen.cell t 0 <;> cases c2 : Rule30Jen.cell (t + q * p) 0 <;>
      simp [c1, c2] at hiff ⊢
  have hwhite : Rule30Jen.cell t 0 = false := by
    cases c1 : Rule30Jen.cell t 0 with
    | false => rfl
    | true =>
      exfalso; apply hne
      unfold obsH
      rw [← hsame, c1]; rfl
  have heast : Rule30Jen.cell t 1 ≠ Rule30Jen.cell (t + q * p) 1 := by
    intro eq
    apply hne
    unfold obsH
    rw [← hsame, hwhite, eq]
  obtain ⟨k, hk⟩ := (run t ht1 (by dsimp [u] at ht2 ⊢; omega)).mp hwhite
  have hk_ge : w - d ≤ k + 1 := by
    have hmul : q * (w - d - 1) ≤ q * k := by dsimp [u] at ht1; omega
    have hle := Nat.le_of_mul_le_mul_left hmul hq
    omega
  have hslip : Rule30Quiet.samples q T k ≠ Rule30Quiet.samples q T (k + p) := by
    unfold Rule30Quiet.samples
    rw [Nat.mul_add, ← Nat.add_assoc, ← hk]
    exact heast
  obtain ⟨s, hs1, hs2, hmiss⟩ := detect cyc key dp pw hk_ge hslip
  have ha_le : a ≤ T + q * s := by
    have hmul : q * (k + 1) ≤ q * (s + (w - d)) := Nat.mul_le_mul_left q hs1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
    have h1 : q * (w - d) = q * (w - d - 1) + q := by
      rw [← Nat.mul_succ]; congr 1; omega
    dsimp [u] at ht1; omega
  have hhi : T + q * (s + (w - d - 1)) ≤ t + q * p := by
    have h1 : s + (w - d - 1) ≤ k + p := by omega
    have hmul := Nat.mul_le_mul_left q h1
    rw [Nat.mul_add q k p] at hmul
    omega
  exact ⟨s, ha_le, by dsimp [u] at ht2 ⊢; omega, hmiss⟩

end Deadlines

/-! ## Section 3: Condrey's 29-calendar `0111` family, `w - 10` jump, and `12002928` sharpness -/

section CondreyFamily

open Rule30GateTrapBranching (rightStep rightStep_bit)

/-- Condrey's 28-sample five-hit motif (`1001001000000000101000000000`). -/
def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

/-- The 29 calendars: 28 rotations of `motif` (`p < 28`) and the all-white calendar (`p = 28`). -/
def phase (p i : Nat) : Bool := if p = 28 then false else motif (p + i)

/-- The 29-calendar family `Family`. -/
def Family (f : Nat → Bool) : Prop := ∃ p, p ≤ 28 ∧ f = phase p

private theorem period (p t : Nat) : phase p (t + 28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

private theorem white (t : Nat) : phase 28 t = false := by simp [phase]

private theorem phase_shift (p a i : Nat) :
    phase p (a + i) = phase (if p = 28 then 28 else (p + a) % 28) i := by
  by_cases e : p = 28
  · simp [e, phase]
  · have hne : (p + a) % 28 ≠ 28 := by omega
    simp only [phase, e, hne, ite_false, motif, Nat.mod_add_mod, Nat.add_assoc]

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- The 29 calendars form `Rule30Quiet.Templates Family 28 14`. -/
theorem family_templates : Rule30Quiet.Templates Family 28 14 := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩ t; exact period p t
  · rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ a eq
    let sp := if p = 28 then 28 else (p + a) % 28
    let sq := if q = 28 then 28 else (q + a) % 28
    have hsp : sp ≤ 28 := by dsimp [sp]; split <;> omega
    have hsq : sq ≤ 28 := by dsimp [sq]; split <;> omega
    have hfin : (⟨sp, by omega⟩ : Fin 29) = ⟨sq, by omega⟩ :=
      phase14 ⟨sp, by omega⟩ ⟨sq, by omega⟩ (fun i => by
        change phase sp i.val = phase sq i.val
        rw [← phase_shift p a i.val, ← phase_shift q a i.val]
        exact eq i.val i.isLt)
    have hval : sp = sq := congrArg Fin.val hfin
    have hpq : p = q := by
      dsimp [sp, sq] at hval
      split at hval <;> split at hval <;> omega
    rw [hpq]

/-- Auxiliary kernel check: every pair of distinct calendars agreeing on `10` samples
starting at `0` sits inside a unique maximal length-13 overlap starting at offset
`-r` (`0 ≤ r ≤ 3`) with local phases `(5, 17)` or `(17, 5)`. -/
private theorem overlap10_fin : ∀ p q : Fin 29, p ≠ q →
    (∀ i : Fin 10, phase p.val i.val = phase q.val i.val) →
    ∃ r : Fin 4,
      let fp := if p.val = 28 then 28 else (p.val + 28 - r.val) % 28
      let gq := if q.val = 28 then 28 else (q.val + 28 - r.val) % 28
      ((fp = 5 ∧ gq = 17) ∨ (fp = 17 ∧ gq = 5)) ∧
      (∀ j : Fin 13, phase fp j.val = phase gq j.val) ∧
      phase fp 13 ≠ phase gq 13 := by
  decide +kernel

/-- Exhaustive overlap-spectrum classification of `Family`: zero new overlaps occur at
lengths `12, 11, 10`. Every distinct pair agreeing on `10` consecutive samples `[a, a + 10)`
lies inside a unique maximal length-13 seam `[m, m + 13)` with local phases `(5, 17)` or
`(17, 5)` (equivalently S54/S55's joins `(18, 17)` and `(2, 5)`). -/
theorem family_overlap_ten_classification {p q a : Nat} (hp : p ≤ 28) (hq : q ≤ 28)
    (hne : p ≠ q) (h10 : Reads (phase p) (phase q) a 10) (ha : 3 ≤ a) :
    ∃ m, m ≤ a ∧ a + 10 ≤ m + 13 ∧
      ((phase p m = phase 5 0 ∧ (∀ i, phase p (m + i) = phase 5 i) ∧
        (∀ i, phase q (m + i) = phase 17 i)) ∨
       (phase p m = phase 17 0 ∧ (∀ i, phase p (m + i) = phase 17 i) ∧
        (∀ i, phase q (m + i) = phase 5 i))) ∧
      Reads (phase p) (phase q) m 13 ∧ phase p (m + 13) ≠ phase q (m + 13) := by
  let sp := if p = 28 then 28 else (p + a) % 28
  let sq := if q = 28 then 28 else (q + a) % 28
  have hsp : sp < 29 := by dsimp [sp]; split <;> omega
  have hsq : sq < 29 := by dsimp [sq]; split <;> omega
  have hspq : (⟨sp, hsp⟩ : Fin 29) ≠ ⟨sq, hsq⟩ := by
    intro eq
    have hv : sp = sq := congrArg Fin.val eq
    dsimp [sp, sq] at hv
    split at hv <;> split at hv <;> omega
  have hagree : ∀ i : Fin 10, phase sp i.val = phase sq i.val := fun i => by
    rw [← phase_shift p a i.val, ← phase_shift q a i.val]
    exact h10 (a + i.val) (by omega) (by omega)
  obtain ⟨r, hpair, h13, hne13⟩ := overlap10_fin ⟨sp, hsp⟩ ⟨sq, hsq⟩ hspq hagree
  dsimp only at hpair h13 hne13
  let fp := if sp = 28 then 28 else (sp + 28 - r.val) % 28
  let gq := if sq = 28 then 28 else (sq + 28 - r.val) % 28
  let m := a - r.val
  have hfp_eq : ∀ i, phase p (m + i) = phase fp i := fun i => by
    rw [phase_shift p m i]
    congr 1
    by_cases ep : p = 28
    · simp [fp, sp, ep]
    · have hne28 : (p + a) % 28 ≠ 28 := by omega
      dsimp [fp, sp, m]
      simp only [ep, hne28, ite_false]
      have : (p + a) % 28 + 28 - r.val = (p + a) % 28 + (28 - r.val) := by omega
      rw [this, Nat.mod_add_mod]
      have h1 : p + a + (28 - r.val) = p + (a - r.val) + 28 := by omega
      rw [h1, Nat.add_mod_right]
  have hgq_eq : ∀ i, phase q (m + i) = phase gq i := fun i => by
    rw [phase_shift q m i]
    congr 1
    by_cases eq' : q = 28
    · simp [gq, sq, eq']
    · have hne28 : (q + a) % 28 ≠ 28 := by omega
      dsimp [gq, sq, m]
      simp only [eq', hne28, ite_false]
      have : (q + a) % 28 + 28 - r.val = (q + a) % 28 + (28 - r.val) := by omega
      rw [this, Nat.mod_add_mod]
      have h1 : q + a + (28 - r.val) = q + (a - r.val) + 28 := by omega
      rw [h1, Nat.add_mod_right]
  refine ⟨m, by dsimp [m]; omega, by dsimp [m]; omega, ?_, ?_, ?_⟩
  · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change fp = 5 at h1; change gq = 17 at h2
      left
      refine ⟨by simpa [h1] using hfp_eq 0, fun i => by rw [hfp_eq, h1], fun i => by rw [hgq_eq, h2]⟩
    · change fp = 17 at h1; change gq = 5 at h2
      right
      refine ⟨by simpa [h1] using hfp_eq 0, fun i => by rw [hfp_eq, h1], fun i => by rw [hgq_eq, h2]⟩
  · intro i lo hi
    have hmi : i = m + (i - m) := by omega
    rw [hmi, hfp_eq, hgq_eq]
    exact h13 ⟨i - m, by omega⟩
  · rw [hfp_eq 13, hgq_eq 13]; exact hne13

/-- Excluding the two canonical `(5 → 17)` and `(17 → 5)` left-only seam words at
widths `(bL, bR)` jumps the guaranteed failure run on `Family` from `w - 14` all the way
to `w - 10` at every width `w ≥ max 28 (max bL bR)`. For `0111`-driven eastern rows,
the unrestricted width-32 (`bL = 32, bR = 28`) and component-`A` width-30 (`bL = 30, bR = 28`)
exclusions therefore force `w - 10` consecutive failed starts (`22` at `w = 32`, `20` at
`w = 30` in `A`). -/
theorem family_jump_to_ten {x : Nat → Bool} {bL bR w k : Nat}
    (hbL : 16 ≤ bL) (hbR : 13 ≤ bR) (pw : 28 ≤ w) (hbLw : bL ≤ w) (hbRw : bR ≤ w)
    (early : w - 10 ≤ k + 1) (slip : x k ≠ x (k + 28))
    (no517 : ∀ m, bL ≤ m + 13 →
      ¬ ((∀ i, i < bL → x (m + 13 - bL + i) = phase 5 ((28 - (bL - 13) % 28 + i) % 28)) ∧
         (∀ i, i < bR → x (m + i) = phase 17 i)))
    (no175 : ∀ m, bL ≤ m + 13 →
      ¬ ((∀ i, i < bL → x (m + 13 - bL + i) = phase 17 ((28 - (bL - 13) % 28 + i) % 28)) ∧
         (∀ i, i < bR → x (m + i) = phase 5 i))) :
    ∃ s, k + 1 ≤ s + (w - 10) ∧ s + w ≤ k + 29 ∧ Misses Family x w s (w - 10) := by
  have hcyc : Cyclic Family 28 := (of_templates family_templates).1
  apply jump_of_excluded_seams hcyc (by decide : 0 < 10) (by decide : 10 ≤ 28) pw hbLw hbRw early slip
  rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ diff a h10
  have hpq : p ≠ q := fun eq => diff (eq ▸ rfl)
  by_cases ha3 : 3 ≤ a
  · obtain ⟨m, hm1, hm2, hph, h13, hne13⟩ :=
      family_overlap_ten_classification hp hq hpq h10 ha3
    refine ⟨m, 13, by omega, hbR, hm1, hm2, h13, hne13, ?_⟩
    rintro ⟨_, _, _, _, _, hbm, hL, hR, _⟩
    have shift_back (c : Nat) (hc : c < 28) (hEq : ∀ i, phase p (m + i) = phase c i)
        (i : Nat) (hi : i < bL) :
        phase p (m + 13 - bL + i) = phase c ((28 - (bL - 13) % 28 + i) % 28) := by
      let off := bL - 13
      have hper : ∀ n j, phase p (j + 28 * n) = phase p j := by
        intro n; induction n with
        | zero => intro j; simp
        | succ n ih =>
          intro j; rw [Nat.mul_succ, ← Nat.add_assoc, period, ih]
      have hshift : m + 13 - bL + i + 28 * (off / 28 + 1) =
          m + (28 - off % 28 + i) := by
        have hdiv : off = 28 * (off / 28) + off % 28 := (Nat.div_add_mod off 28).symm
        have hmod : off % 28 < 28 := Nat.mod_lt off (by decide)
        dsimp [off] at hdiv hmod ⊢
        omega
      rw [← hper (off / 28 + 1) (m + 13 - bL + i), hshift, hEq]
      dsimp [off]
      simp only [phase, show c ≠ 28 by omega, ite_false, motif, Nat.add_mod_mod]
    rcases hph with ⟨_, hp5, hq17⟩ | ⟨_, hp17, hq5⟩
    · apply no517 m hbm
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hL (m + 13 - bL + i) (by omega) (by omega)]
        exact shift_back 5 (by decide) hp5 i hi
      · rw [hR (m + i) (by omega) (by omega)]; exact hq17 i
    · apply no175 m hbm
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hL (m + 13 - bL + i) (by omega) (by omega)]
        exact shift_back 17 (by decide) hp17 i hi
      · rw [hR (m + i) (by omega) (by omega)]; exact hq5 i
  · have h10' : Reads (phase p) (phase q) (a + 28) 10 := fun i hi1 hi2 => by
      have hi : i = (i - 28) + 28 := by omega
      rw [hi, period, period]
      exact h10 (i - 28) (by omega) (by omega)
    obtain ⟨m', hm1', hm2', _, h13', hne13'⟩ :=
      family_overlap_ten_classification hp hq hpq h10' (by omega)
    by_cases hm28 : 28 ≤ m'
    · refine ⟨m' - 28, 13, by omega, hbR, by omega, by omega, ?_, ?_, ?_⟩
      · intro i hi1 hi2
        rw [← period p i, ← period q i]
        exact h13' (i + 28) (by omega) (by omega)
      · rw [← period p (m' - 28 + 13), ← period q (m' - 28 + 13)]
        have hadd : m' - 28 + 13 + 28 = m' + 13 := by omega
        rwa [hadd]
      · rintro ⟨_, _, _, _, _, hbm, _, _, _⟩
        omega
    · refine ⟨0, m' + 13 - 28, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro i hi1 hi2
        rw [← period p i, ← period q i]
        exact h13' (i + 28) (by omega) (by omega)
      · rw [← period p (0 + (m' + 13 - 28)), ← period q (0 + (m' + 13 - 28))]
        have hadd : 0 + (m' + 13 - 28) + 28 = m' + 13 := by omega
        rwa [hadd]
      · rintro ⟨_, _, _, _, _, hbm, _, _, _⟩
        omega

/-- Four ticks of `0111` driving on an eastern half-row (using `Rule30GateTrapBranching.rightStep`). -/
def blocks (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => rightStep true (rightStep true (rightStep true (rightStep false (blocks x k))))

/-- The `w = 31` driven east witness attaining `17 = 31 - 14` failed starts. -/
def east31 (t : Nat) : Bool :=
  (blocks 3831238852164722145895867567868019119164153429088206808 t).testBit 0

set_option maxHeartbeats 2000000 in
private theorem read31 : (∀ i : Fin 31, east31 i = phase 27 i) ∧
    (∀ i : Fin 31, east31 (18 + i.val) = phase 15 (18 + i.val)) := by
  decide +kernel

/-- Width-31 shortest switch on an actual `0111`-driven eastern half-row (`17 = 31 - 14` failures). -/
theorem driven31 : Switch Family east31 28 14 31 0 := by
  have ⟨hcyc, hkey⟩ := of_templates family_templates
  apply switch_of_hits hcyc hkey (by decide) (by decide) (by decide)
    (f := phase 27) (g := phase 15) ⟨27, by decide, rfl⟩ ⟨15, by decide, rfl⟩
  · intro eq
    have h3 := congrFun eq 3
    simp [phase, motif] at h3
  · exact fun i _ hi => read31.1 ⟨i, hi⟩
  · intro i lo hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 18 ≤ i by omega)
    exact read31.2 ⟨j, by omega⟩

/-! ### Universal 27-state 13-bit `0^∞` wall trap and `12002928` sharpness (`28 ≤ w ≤ 149`) -/

/-- Membership in the 27-state 13-bit universal `0^∞` wall trap under `0111` driving. -/
def trap13 (u : Nat) : Bool :=
  ([106, 164, 618, 676, 1188, 1642, 1700, 2212, 2666, 2724, 3690, 3748,
    4138, 4202, 4260, 4714, 4772, 5284, 5738, 5796, 6052, 6308, 6762,
    6820, 7786, 7844, 8100] : List Nat).contains u

private def trap13List : List Nat :=
  [106, 164, 618, 676, 1188, 1642, 1700, 2212, 2666, 2724, 3690, 3748,
   4138, 4202, 4260, 4714, 4772, 5284, 5738, 5796, 6052, 6308, 6762,
   6820, 7786, 7844, 8100]

private theorem mod_two_pow_eq_of_testBit (x y k : Nat)
    (h : ∀ i < k, x.testBit i = y.testBit i) : x % 2 ^ k = y % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, h i hi]
  · simp [hi]

private theorem rightStep_mod (c : Bool) (x y k : Nat)
    (h : x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) :
    rightStep c x % 2 ^ k = rightStep c y % 2 ^ k := by
  apply mod_two_pow_eq_of_testBit
  intro i hi
  rw [rightStep_bit, rightStep_bit]
  have bit_eq : ∀ j < k + 1, x.testBit j = y.testBit j := fun j hj => by
    have e := congrArg (fun z => z.testBit j) h
    simpa [Nat.testBit_mod_two_pow, hj] using e
  by_cases hz : i = 0
  · subst hz; simp [bit_eq 0 (by omega), bit_eq 1 (by omega)]
  · simp [hz, bit_eq (i - 1) (by omega), bit_eq i (by omega), bit_eq (i + 1) (by omega)]

private theorem blocks1_mod (x : Nat) :
    blocks x 1 % 8192 = blocks (x % 131072) 1 % 8192 := by
  have h1 : rightStep false x % 2 ^ 16 = rightStep false (x % 2 ^ 17) % 2 ^ 16 :=
    rightStep_mod false x (x % 2 ^ 17) 16 (by rw [Nat.mod_mod])
  have h2 := rightStep_mod true _ _ 15 h1
  have h3 := rightStep_mod true _ _ 14 h2
  have h4 := rightStep_mod true _ _ 13 h3
  exact h4

private theorem trap13_zero_chk : trap13List.all (fun u => u % 2 == 0) = true := by
  decide +kernel

private theorem trap13_step_chk :
    trap13List.all (fun u =>
      (List.range 16).all (fun h => trap13 (blocks (u + 8192 * h) 1 % 8192))) = true := by
  decide +kernel

private theorem trap13_eq (u : Nat) : trap13 u = trap13List.contains u := rfl

/-- The 27-state 13-bit trap is closed under `blocks _ 1` for every eastern tail `x`. -/
theorem trap13_step (x : Nat) (hx : trap13 (x % 8192) = true) :
    trap13 (blocks x 1 % 8192) = true := by
  rw [blocks1_mod]
  have hmem : x % 8192 ∈ trap13List := by
    rw [trap13_eq] at hx
    exact List.mem_of_elem_eq_true hx
  have hsplit : x % 131072 = x % 8192 + 8192 * ((x % 131072) / 8192) := by omega
  have hlt : (x % 131072) / 8192 < 16 := by omega
  rw [hsplit]
  have h1 := List.all_eq_true.mp trap13_step_chk (x % 8192) hmem
  exact List.all_eq_true.mp h1 ((x % 131072) / 8192) (List.mem_range.mpr hlt)

private theorem blocks_add (x a b : Nat) : blocks (blocks x a) b = blocks x (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [blocks, ih]; rfl

/-- Any eastern row whose 13-site prefix lies in `trap13` emits `false` at site `+1`
at every future `0111` block forever, regardless of all sites past `+13`. -/
theorem trap13_all_zero (x : Nat) (hx : trap13 (x % 8192) = true) (k : Nat) :
    (blocks x k).testBit 0 = false := by
  have hstay : ∀ n, trap13 (blocks x n % 8192) = true := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih =>
      have := trap13_step (blocks x n) ih
      rwa [blocks_add] at this
  have hmem : blocks x k % 8192 ∈ trap13List := by
    have h := hstay k
    rw [trap13_eq] at h
    exact List.mem_of_elem_eq_true h
  have heven := List.all_eq_true.mp trap13_zero_chk (blocks x k % 8192) hmem
  have hmod2 : blocks x k % 2 = 0 := by
    have h0 : blocks x k % 8192 % 2 = 0 := of_decide_eq_true (by simpa using heven)
    omega
  rw [Nat.testBit_zero]; simp [hmod2]

/-- The `0111`-driven eastern sample stream of Condrey's 24-bit integer `12002928`. -/
def east12002928 (t : Nat) : Bool := (blocks 12002928 t).testBit 0

set_option maxHeartbeats 4000000 in
private theorem condrey12002928_check :
    (∀ i : Fin 149, east12002928 (15 + i.val) = phase 20 (15 + i.val)) ∧
    trap13 (blocks 12002928 155 % 8192) = true := by
  decide +kernel

/-- Condrey's integer `12002928` enters `trap13` at sample `155` and therefore emits
`false` at every sample `t ≥ 155` forever. -/
theorem condrey12002928_all_zero_from_155 (t : Nat) (ht : 155 ≤ t) :
    east12002928 t = false := by
  have ht' : t = 155 + (t - 155) := by omega
  rw [ht', east12002928, ← blocks_add]
  exact trap13_all_zero (blocks 12002928 155) condrey12002928_check.2 (t - 155)

private theorem phase20_vs_28_ov9 :
    (∀ i : Fin 9, phase 20 (155 + i.val) = false) ∧ phase 20 154 = true ∧ phase 20 164 = true := by
  decide +kernel

/-- Sharpness of `w - 10` across every width `28 ≤ w ≤ 149` on an explicit `0111`-driven
eastern half-row (`12002928`):
- `[164 - w, 164)` matches `phase 20`,
- every start `t ≥ 155` matches the all-white calendar `phase 28`,
- the exact canonical `(7 → 28)` seam `[155, 164)` has length `9`, and
- the `w - 10` starts strictly between `164 - w` and `155` all fail `Family` at width `w`. -/
theorem condrey12002928_sharp_all_w {w : Nat} (hw1 : 28 ≤ w) (hw2 : w ≤ 149) :
    CanonicalSwitch Family east12002928 (phase 20) (phase 28) w w 155 9 ∧
    (∀ t, 155 ≤ t → Hit Family east12002928 w t) ∧
    Misses Family east12002928 w (165 - w) (w - 10) := by
  have hreadsL : Reads east12002928 (phase 20) (164 - w) w := fun i hi1 hi2 => by
    have hidx : i - 15 < 149 := by omega
    have heq := condrey12002928_check.1 ⟨i - 15, hidx⟩
    simpa [show 15 + (i - 15) = i by omega] using heq
  have hreadsR : ∀ t, 155 ≤ t → Reads east12002928 (phase 28) t w := fun t ht i hi1 _ => by
    rw [condrey12002928_all_zero_from_155 i (by omega), white]
  have hseam : Reads (phase 20) (phase 28) 155 9 := fun i hi1 hi2 => by
    have heq := phase20_vs_28_ov9.1 ⟨i - 155, by omega⟩
    rw [show i = 155 + (i - 155) by omega, heq, white]
  have hdiff : phase 20 ≠ phase 28 := fun eq => by
    have h0 := congrFun eq 154
    rw [phase20_vs_28_ov9.2.1, white] at h0
    contradiction
  refine ⟨⟨⟨20, by decide, rfl⟩, ⟨28, by decide, rfl⟩, hdiff, by omega, by omega, by omega,
    hreadsL, hreadsR 155 (Nat.le_refl 155), hseam⟩,
    fun t ht => ⟨phase 28, ⟨28, by decide, rfl⟩, hreadsR t ht⟩, ?_⟩
  intro s hs1 hs2 ⟨f, ⟨p, hp, hfp⟩, hhit⟩
  subst hfp
  -- Any start `s ∈ [165 - w, 155)` has `154 ∈ [s, s + w)` (black) and `[155, 165) ⊆ [s, s + w)`
  -- (ten consecutive zeros); no rotation of `motif` has ten zeros and `phase 28` is white at `154`.
  have h154 : phase p 154 = true := by
    rw [← hhit 154 (by omega) (by omega), hreadsL 154 (by omega) (by omega)]
    exact phase20_vs_28_ov9.2.1
  have hp28 : p ≠ 28 := fun eq => by rw [eq, white] at h154; contradiction
  have h10z : ∀ j : Fin 10, phase p (155 + j.val) = false := fun j => by
    rw [← hhit (155 + j.val) (by omega) (by omega)]
    exact condrey12002928_all_zero_from_155 (155 + j.val) (by omega)
  have hno10z : ∀ r : Fin 28, ∃ j : Fin 10, motif (r.val + j.val) = true := by decide +kernel
  obtain ⟨j, hj⟩ := hno10z ⟨(p + 155) % 28, Nat.mod_lt _ (by decide)⟩
  have h1 := h10z j
  simp only [phase, hp28, ite_false, motif] at h1
  rw [show p + (155 + j.val) = p + 155 + j.val by omega,
      show (p + 155 + j.val) % 28 = ((p + 155) % 28 + j.val) % 28 by omega] at h1
  simp only [motif] at hj
  rw [hj] at h1
  contradiction

end CondreyFamily

end Ruliology.CellularAutomata.Rule30CalendarBreaks
