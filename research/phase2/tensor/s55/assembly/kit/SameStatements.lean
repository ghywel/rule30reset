import Ruliology.CellularAutomata.Rule30Quiet
/-! The general statements of the two earlier S55 modules (gptM5's proposal, R361, and geminiM5's strengthened form, E5)
that the kit commit keeps, each derived from the theorem of `Rule30Quiet` that replaces it. Their logarithmic deadlines are
not here: they are the margin of `Rule30DrivenClockWindow`, and S56 has the same saving for its windows. The deadline for one
column holds here for every row with a leftmost black cell, and is one tick earlier. -/
open Ruliology.CellularAutomata Rule30Quiet
namespace Old
variable {α : Type} {D : (Nat → α) → Prop} {x : Nat → α} {p d w k u : Nat}

def Cyclic (D : (Nat → α) → Prop) (p : Nat) : Prop := ∀ f, D f → ∀ i, f (i + p) = f i
def Reads (x f : Nat → α) (a n : Nat) : Prop := ∀ i, a ≤ i → i < a + n → x i = f i
def Identifies (D : (Nat → α) → Prop) (d : Nat) : Prop := ∀ f g, D f → D g → ∀ a, Reads f g a d → f = g
def Hit (D : (Nat → α) → Prop) (x : Nat → α) (w a : Nat) : Prop := ∃ f, D f ∧ Reads x f a w
def Misses (D : (Nat → α) → Prop) (x : Nat → α) (w a n : Nat) : Prop := ∀ i, a ≤ i → i < a + n → ¬ Hit D x w i

theorem templates (cyc : Cyclic D p) (key : Identifies D d) (dp : d ≤ p) : Templates D p d :=
  ⟨dp, cyc, fun f g hf hg a h => key f g hf hg a fun i lo hi => by
    have := h (i - a) (by omega); rwa [Nat.add_sub_of_le lo] at this⟩

/-- `detect`. -/
theorem detect (cyc : Cyclic D p) (key : Identifies D d) (dp : d ≤ p) (pw : p ≤ w) (early : w - d ≤ k + 1)
    (slip : x k ≠ x (k + p)) :
    ∃ s, k + 1 ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d) := by
  obtain ⟨s, lo, hi, run⟩ := failed_windows (templates cyc key dp) pw (k := k) (by omega) slip
  exact ⟨s, by omega, hi, run⟩

/-- `Switch`, with the exact set of internal disagreements. -/
structure Switch (D : (Nat → α) → Prop) (x : Nat → α) (p d w u : Nat) : Prop where
  rejected : Misses D x w (u + 1) (w - d)
  records : ∃ f g, D f ∧ D g ∧ f ≠ g ∧ Reads x f u w ∧ Reads x g (u + w - d + 1) w ∧
    Reads f g (u + w - d + 1) (d - 1) ∧
    ∀ t, u ≤ t → t + p < u + w - d + 1 + w → (x t ≠ x (t + p) ↔ u + w - p ≤ t ∧ t ≤ u + w - d ∧ f t ≠ g t)

/-- `alternative`. -/
theorem alternative (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d) (dp : d ≤ p) (pw : p ≤ w)
    (early : w - d ≤ k) (slip : x k ≠ x (k + p)) :
    (∃ s, k ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d + 1)) ∨
    ∃ u, u + w - p ≤ k ∧ k ≤ u + w - d ∧ Switch D x p d w u := by
  rcases failed_windows_or_pair (templates cyc key dp) pos pw (k := k) (by omega) slip with
    ⟨s, lo, hi, run⟩ | ⟨j, f, g, hi, lo, hf, hg, ne, fl, gr, agree, run⟩
  · exact .inl ⟨s, by omega, hi, run⟩
  · refine .inr ⟨j, by omega, by omega, fun i a b => run i (by omega) (by omega), f, g, hf, hg, ne, fl, ?_, ?_, ?_⟩
    · rwa [show j + w - d + 1 = j + (w - d + 1) by omega]
    · exact fun i a b => agree i (by omega) (by omega)
    · intro t a b
      rw [slips (cyc f hf) (cyc g hg) fl gr (by omega) a (by omega)]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, h3⟩

/-- `longer`: excluding a shortest switch at width b gains one failed start at every width from b on. -/
theorem longer {b : Nat} (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b)
    (bw : b ≤ w) (early : w - d ≤ k) (slip : x k ≠ x (k + p))
    (no : ∀ v f g, D f → D g → f ≠ g → Reads x f v b → Reads x g (v + b - d + 1) b → False) :
    ∃ s, k ≤ s + (w - d) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d + 1) := by
  obtain ⟨s, lo, hi, run⟩ := failed_windows_of_excluded (e := d - 1) (l := b) (r := b) (k := k) cyc (by omega)
    (by omega : p ≤ w) bw bw (by omega) slip fun f g hf hg a c long deep same ne left right => by
      have near : c < a + d := Nat.lt_of_not_le fun far => ne (congrFun
        (key f g hf hg a fun i lo hi => same i lo (by omega)) c)
      exact no (c - b) f g hf hg (fun e => ne (congrFun e c)) left (by rwa [show c - b + b - d + 1 = a by omega])
  exact ⟨s, by omega, hi, fun i a b => run i a (by omega)⟩

/-- `sharp`. -/
theorem sharp (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d) (dp : d ≤ p) (pw : p ≤ w)
    (prev : ¬ Identifies D (d - 1)) (age : Nat) :
    ∃ (y : Nat → α) (k : Nat), age ≤ k ∧ y k ≠ y (k + p) ∧
      (∃ s, Misses D y w s (w - d)) ∧ (d < w → ∀ s, ¬ Misses D y w s (w - d + 1)) := by
  obtain ⟨y, k, s, old, slip, run⟩ := failed_windows_sharp (templates cyc key dp) pos pw
    (fun R => prev fun f g hf hg a h => R.determined f g hf hg a fun i hi => h _ (by omega) (by omega)) age
  refine ⟨y, k, old, slip, ⟨s, fun i a b => (run i).2 ⟨a, b⟩⟩, fun _ t bad => ?_⟩
  have first := (run t).1 (bad t (by omega) (by omega))
  have last := (run (t + (w - d))).1 (bad _ (by omega) (by omega))
  omega

/-- `CanonicalSwitch` and `jump_of_excluded_seams`. -/
def CanonicalSwitch (D : (Nat → α) → Prop) (x f g : Nat → α) (bL bR m M : Nat) : Prop :=
  D f ∧ D g ∧ f ≠ g ∧ M ≤ bL ∧ M ≤ bR ∧ bL ≤ m + M ∧ Reads x f (m + M - bL) bL ∧ Reads x g m bR ∧ Reads f g m M

theorem jump_of_excluded_seams {d₂ bL bR : Nat} (cyc : Cyclic D p) (pos : 0 < d₂) (dp : d₂ ≤ p) (pw : p ≤ w)
    (hbLw : bL ≤ w) (hbRw : bR ≤ w) (early : w - d₂ ≤ k + 1) (slip : x k ≠ x (k + p))
    (no_seam : ∀ f g, D f → D g → f ≠ g → ∀ a, Reads f g a d₂ →
      ∃ m M, M ≤ bL ∧ M ≤ bR ∧ m ≤ a ∧ a + d₂ ≤ m + M ∧ Reads f g m M ∧ f (m + M) ≠ g (m + M) ∧
        ¬ CanonicalSwitch D x f g bL bR m M) :
    ∃ s, k + 1 ≤ s + (w - d₂) ∧ s + w ≤ k + p + 1 ∧ Misses D x w s (w - d₂) := by
  obtain ⟨s, lo, hi, run⟩ := failed_windows_of_excluded (e := d₂) (l := bL) (r := bR) (k := k) cyc dp pw hbLw hbRw
    (by omega) slip fun f g hf hg a c long deep same ne left right => by
      have diff : f ≠ g := fun e => ne (congrFun e c)
      obtain ⟨m, M, h1, h2, h3, h4, seam, last, none⟩ := no_seam f g hf hg diff a fun i l u => same i l (by omega)
      have end_ : c = m + M := by
        rcases Nat.lt_trichotomy c (m + M) with h | h | h
        · exact absurd (seam c (by omega) h) ne
        · exact h
        · exact absurd (same (m + M) (by omega) h) last
      subst end_
      refine none ⟨hf, hg, diff, h1, h2, deep, left, fun i l u => ?_, seam⟩
      by_cases e : a ≤ i
      · exact right i e (by omega)
      · exact (left i (by omega) (by omega)).trans (seam i l (by omega))
  exact ⟨s, by omega, hi, run⟩

/-- `observed_run`, for the single seed. -/
theorem observed_run {C : (Nat → Bool × Bool) → Prop} (cyc : Cyclic C p) (key : Identifies C d) (lag : 0 < p)
    (dp : d ≤ p) (pw : p ≤ w) (room : d < w) (a : Nat) :
    ∃ s, a ≤ s ∧ s + d + 1 ≤ 2 * a + (w - d) + 2 * p ∧ Misses C Rule30EdgeLocation.observed w s (w - d) := by
  obtain ⟨s, h1, h2, h3⟩ := leftmost_failed_windows (templates cyc key dp) lag pw room (x := Rule30Realization.seed)
    (lo := 0) (i := 0) (by decide) (fun j hj => by simp [Rule30Realization.seed, show j ≠ 0 by omega])
    (Int.le_refl 0) a
  refine ⟨s, h1, by omega, ?_⟩
  have e : (fun t => (Rule30Realization.evol Rule30Realization.seed t 0,
      Rule30FiniteMaskedJen.orCol Rule30Realization.seed 0 t)) = Rule30EdgeLocation.observed := by
    funext t
    simp [Rule30EdgeLocation.observed, Rule30EdgeLocation.mask, Rule30FiniteMaskedJen.orCol, Rule30Realization.evol_seed]
  exact e ▸ h3
end Old
