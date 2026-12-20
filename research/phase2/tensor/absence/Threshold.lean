module
public import EastFree

/-!
# Which window lengths at site 1 can be proved empty

Two complete copies of `marker` at site 1 start at least 10 ticks apart (`apart`), because
the word overlaps itself only at shift 10. Hence, in every configuration, arbitrarily late
24-tick windows contain no complete copy (`empty24`).

For 25 ticks this is no longer automatic: arbitrarily late empty 25-tick windows exist
exactly when column 1 does not eventually repeat `train = 1001101000` (`empty25_iff`), and
longer windows only strengthen the requirement (`shorter`). A repeating `train` places a copy
every 10 ticks (`train_starts`), so it also defeats any lower frequency below 1/10.

For the single seed, a column 1 that eventually repeats `train` would make the centre
aperiodic by Jen's theorem (`train_problem1`). So the requirement in `holes121_no_train` is
not a consequence of any statement about the periodicity of the centre.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastThreshold
open Rule30Jen Rule30Realization Rule30EastFree

/-- No complete copy of `marker` lies in the `len` ticks from `a`. -/
def Empty (x : Int → Bool) (a len : Nat) : Prop :=
  ∀ t, a ≤ t → t + 15 < a + len → ¬ Reads x t

/-- Arbitrarily late empty windows of `len` ticks. -/
def Holes (x : Int → Bool) (len : Nat) : Prop := ∀ N, ∃ a, N ≤ a ∧ Empty x a len

theorem shorter {x : Int → Bool} {len len' : Nat} (h : len' ≤ len) (holes : Holes x len) :
    Holes x len' := by
  intro N
  obtain ⟨a, ha, e⟩ := holes N
  exact ⟨a, ha, fun t lo hi => e t lo (by omega)⟩

private theorem overlap : ∀ d, d < 10 → 1 ≤ d →
    ¬ ∀ i, i < 16 - d → marker.getD (i + d) false = marker.getD i false := by decide

/-- Copies start at least 10 ticks apart. -/
theorem apart {x : Int → Bool} {s s' : Nat} (h : Reads x s) (h' : Reads x s') (lt : s < s') :
    s + 10 ≤ s' := by
  apply Classical.byContradiction
  intro near
  apply overlap (s' - s) (by omega) (by omega)
  intro i hi
  have a := h (i + (s' - s)) (by omega)
  have b := h' i (by omega)
  rw [show s + (i + (s' - s)) = s' + i by omega] at a
  rw [← a]
  exact b

/-- **Every configuration has arbitrarily late empty 24-tick windows.** -/
theorem empty24 (x : Int → Bool) : Holes x 24 := by
  intro N
  by_cases h : ∃ s, N ≤ s ∧ Reads x s
  · obtain ⟨s, hs, r⟩ := h
    refine ⟨s + 1, by omega, fun t lo hi r' => ?_⟩
    have := apart r r' (by omega)
    omega
  · exact ⟨N, Nat.le_refl N, fun t lo _ r => h ⟨t, lo, r⟩⟩

/-- The period of overlapping copies of `marker`. -/
def train : List Bool := [true, false, false, true, true, false, true, false, false, false]

/-- Column 1 repeats `train` from tick `s`. -/
def Train (x : Int → Bool) (s : Nat) : Prop :=
  ∀ t, s ≤ t → evol x t 1 = train.getD ((t - s) % 10) false

/-- A repeating `train` carries a copy every 10 ticks. -/
theorem train_starts {x : Int → Bool} {s : Nat} (tr : Train x s) (k : Nat) :
    Reads x (s + 10 * k) := by
  intro i hi
  rw [tr _ (by omega), show (s + 10 * k + i - s) % 10 = i % 10 by omega]
  have tab : ∀ j, j < 16 → train.getD (j % 10) false = marker.getD j false := by decide
  exact tab i hi

/-- **25 ticks: holes exactly when column 1 does not eventually repeat `train`.** -/
theorem empty25_iff (x : Int → Bool) : Holes x 25 ↔ ¬ ∃ s, Train x s := by
  constructor
  · rintro holes ⟨s, tr⟩
    obtain ⟨a, ha, e⟩ := holes s
    exact e (s + 10 * ((a - s + 9) / 10)) (by omega) (by omega) (train_starts tr _)
  · intro no N
    apply Classical.byContradiction
    intro full
    have start : ∀ a, N ≤ a → ∃ t, a ≤ t ∧ t ≤ a + 9 ∧ Reads x t := by
      intro a ha
      apply Classical.byContradiction
      intro none
      exact full ⟨a, ha, fun t lo hi r => none ⟨t, lo, by omega, r⟩⟩
    obtain ⟨s, hs, _, r0⟩ := start N (Nat.le_refl N)
    have chain : ∀ k, Reads x (s + 10 * k) := by
      intro k
      induction k with
      | zero => simpa using r0
      | succ k ih =>
        obtain ⟨t, lo, hi, r⟩ := start (s + 10 * k + 1) (by omega)
        have := apart ih r (by omega)
        rw [show s + 10 * (k + 1) = t by omega]
        exact r
    apply no
    refine ⟨s, fun t ht => ?_⟩
    have r := chain ((t - s) / 10) ((t - s) % 10) (by omega)
    rw [show s + 10 * ((t - s) / 10) + (t - s) % 10 = t by omega] at r
    rw [r]
    have tab : ∀ j, j < 10 → marker.getD j false = train.getD j false := by decide
    exact tab _ (by omega)

/-- **For the seed, a repeating `train` at site 1 would make the centre aperiodic.** -/
theorem train_problem1 (h : ∃ s, Train seed s) : Rule30Prize.Problem1 := by
  obtain ⟨s, tr⟩ := h
  intro hc
  apply not_adjacent 0 hc
  refine ⟨s, 10, by decide, fun t ht => ?_⟩
  show cell (t + 10) 1 = cell t 1
  rw [← evol_seed, ← evol_seed, tr _ (by omega), tr _ ht,
    show (t + 10 - s) % 10 = (t - s) % 10 by omega]

/-- **The 121-tick route needs the train excluded.** Arbitrarily late 121-tick windows
without a complete copy at site 1 of the seed imply that column 1 never settles into
`train`. -/
theorem holes121_no_train (h : Holes seed 121) : ¬ ∃ s, Train seed s :=
  (empty25_iff seed).mp (shorter (by decide) h)

end Ruliology.CellularAutomata.Rule30EastThreshold
