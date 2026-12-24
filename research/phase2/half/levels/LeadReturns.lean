module

public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod

/-! A prefix lead can lock at a nonzero value. A completed excursion from any lead
has no shorter period. The horizontal chord argument is a case of Lemma 2 in
Charlier, Harju, Puzynina and Zamboni, *Abelian bordered factors and periodicity*. -/

@[expose] public section
namespace Ruliology.CellularAutomata.LeadReturns

open Rule30Prize Rule30LeftAntiPeriod

def lead (f : Nat → Bool) (n : Nat) : Int := 2 * (blackCountFor f n : Int) - n
def swing (f : Nat → Bool) (a p : Nat) : Int := lead f (a + p) - lead f a

theorem lead_succ (f : Nat → Bool) (n : Nat) :
    lead f (n + 1) = lead f n + if f n then 1 else -1 := by
  unfold lead
  rw [blackCountFor_succ]
  cases f n <;> simp <;> omega

theorem slide (f : Nat → Bool) (a p : Nat) :
    swing f (a + 1) p - swing f a p =
    (if f (a + p) then 1 else -1) - (if f a then 1 else -1) := by
  unfold swing
  rw [show a + 1 + p = a + p + 1 by omega, lead_succ, lead_succ]
  omega

/-- Sliding by one position preserves the block count exactly at a matching pair. -/
theorem slide_iff (f : Nat → Bool) (a p : Nat) :
    swing f (a + 1) p = swing f a p ↔ f (a + p) = f a := by
  have h := slide f a p
  cases h1 : f (a + p) <;> cases h2 : f a <;> simp [h1, h2] at h ⊢ <;> omega

/-- Equality at all phases, relative to each phase's own starting lead. -/
theorem locked_iff (f : Nat → Bool) (T p : Nat) (hp : 0 < p) :
    (∀ t, T ≤ t → lead f (t + p) = lead f t) ↔
      (∀ t, T ≤ t → f (t + p) = f t) ∧ HalfDensity f := by
  have eq (t : Nat) : lead f (t + p) = lead f t ↔ 2 * winCount f t p = p := by
    unfold lead
    rw [blackCountFor_add_eq_winCount]
    omega
  constructor
  · intro h
    have per : ∀ t, T ≤ t → f (t + p) = f t := by
      intro t ht
      apply (slide_iff f t p).mp
      unfold swing
      rw [h _ ht, h _ (show T ≤ t + 1 by omega)]
      omega
    exact ⟨per, (periodic_halfDensity_iff_two_mul_winCount_eq hp per).mpr
      ((eq T).mp (h T (by omega)))⟩
  · rintro ⟨per, half⟩ t ht
    exact (eq t).mpr ((periodic_halfDensity_iff_two_mul_winCount_eq hp
      (fun s hs => per s (by omega))).mp half)

/-- At the very first positive onset, the preceding window is one black over or under. -/
theorem onset {f : Nat → Bool} {a p : Nat} (hp : 0 < p) (half : HalfDensity f)
    (per : ∀ t, a + 1 ≤ t → f (t + p) = f t) (last : f (a + p) ≠ f a) :
    swing f (a + 1) p = 0 ∧ swing f a p = (if f a then 2 else -2) := by
  have z := (locked_iff f (a+1) p hp).mpr ⟨per, half⟩ (a+1) (by omega)
  have h := slide f a p
  have hz : swing f (a+1) p = 0 := by unfold swing; omega
  refine ⟨hz, ?_⟩
  cases h1 : f (a + p) <;> cases h2 : f a <;> simp [h1, h2] at last h ⊢ <;> omega

theorem speed (f : Nat → Bool) (a n : Nat) :
    (lead f (a+n) - lead f a).natAbs ≤ n := by
  have h := blackCountFor_add_bounds f a n
  unfold lead
  omega

/-- If the lead ever returns to zero on a balanced periodic tail, there must be time
both to pay off the inherited lead and to rebuild it within one cycle. -/
theorem tie_phase {f : Nat → Bool} {T p n : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → f (t+p) = f t) (half : HalfDensity f)
    (hn : T ≤ n) (hit : lead f n = 0) :
    ∃ r, r < p ∧ lead f (T+r) = 0 ∧
      (lead f T).natAbs ≤ r ∧ (lead f T).natAbs ≤ p-r := by
  have lock := (locked_iff f T p hp).mpr ⟨per,half⟩
  let r := (n-T) % p
  have hr : r < p := Nat.mod_lt _ hp
  have repeatLead (k : Nat) : lead f (T+r+p*k) = lead f (T+r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, lock _ (by omega), ih]
  have parts : T+r+p*((n-T)/p) = n := by
    have h : r+p*((n-T)/p) = n-T := Nat.mod_add_div _ _
    omega
  have h0 := repeatLead ((n-T)/p)
  rw [parts, hit] at h0
  have a := speed f T r
  have b := speed f (T+r) (p-r)
  rw [show T+r+(p-r) = T+p by omega, lock T (by omega)] at b
  exact ⟨r, hr, h0.symm, by omega, by omega⟩

/-- Wheel 3 of the single seed, observing from genesis including the two exterior whites. -/
theorem wheel_three :
    HalfDensity (Rule30Diagonals.D 3) ∧
    ∀ n, lead (Rule30Diagonals.D 3) (2 + 2*n) = -2 ∧
         lead (Rule30Diagonals.D 3) (2 + 2*n + 1) = -3 := by
  have anti (t : Nat) (ht : 2 ≤ t) :
      Rule30Diagonals.D 3 (t + 1) = !Rule30Diagonals.D 3 t := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
    rw [show u + 2 + 1 = u + 1 + 2 by omega, Rule30CenterRuns.D_three, Rule30CenterRuns.D_three]
    by_cases h : u % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  refine ⟨halfDensity_of_antiperiodic (by decide : 0 < 1) ⟨2, anti⟩, ?_⟩
  intro n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : Rule30Diagonals.D 3 (2 + 2*n + 1) = true := by
      rw [show 2 + 2*n + 1 = 2*n + 1 + 2 by omega, Rule30CenterRuns.D_three,
          decide_eq_true (by omega)]
    have h' := anti (2 + 2*n + 1) (by omega)
    rw [h] at h'
    rw [show 2 + 2*(n+1) = 2 + 2*n + 1 + 1 by omega,
        lead_succ _ (2 + 2*n + 1 + 1), lead_succ _ (2 + 2*n + 1), ih.2, h, h']
    decide

/-- Lead returns to its initial level at b and stays strictly on one side inside. -/
def Excursion (d : Nat → Int) (a b : Nat) : Prop :=
  a < b ∧ d a = d b ∧
    ((∀ t, a < t → t < b → d a < d t) ∨ (∀ t, a < t → t < b → d t < d a))

theorem ends_differ {d : Nat → Int} {a b p : Nat} (h : Excursion d a b)
    (hp : 0 < p) (hl : a + p < b) :
    d (a + p) - d a ≠ d b - d (b - p) := by
  obtain ⟨_, he, h | h⟩ := h <;>
    have h1 := h (a+p) (by omega) hl <;>
    have h2 := h (b-p) (by omega) (by omega) <;> omega

/-- The two ends give a quantitative lower bound for the Hamming distance at each lag. -/
def misses (f : Nat → Bool) (a p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => misses f a p n + if f (a+n+p) = f (a+n) then 0 else 1

theorem cost (f : Nat → Bool) (a p n : Nat) :
    (swing f (a+n) p - swing f a p).natAbs ≤ 2 * misses f a p n := by
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [← Nat.add_assoc, misses]
    have h := slide f (a+n) p
    cases h1 : f (a+n+p) <;> cases h2 : f (a+n) <;> simp [h1, h2] at h ⊢ <;> omega

theorem no_short_period {f : Nat → Bool} {a b p : Nat} (h : Excursion (lead f) a b)
    (hp : 0 < p) (hl : a + p < b) :
    ¬ (∀ t, a ≤ t → t + p < b → f (t + p) = f t) := by
  intro per
  have hs (n : Nat) (hn : a+n+p ≤ b) : swing f (a+n) p = swing f a p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, (slide_iff f (a+n) p).mpr (per _ (by omega) (by omega))]
      exact ih (by omega)
  have e := hs (b-p-a) (by omega)
  unfold swing at e
  rw [show a + (b-p-a) = b-p by omega, show b-p+p = b by omega] at e
  exact ends_differ h hp hl e.symm

theorem problem1_of_returns
    (h : ∀ T Q : Nat, ∃ a b, T ≤ a ∧ a + Q < b ∧ Excursion (lead center) a b) :
    Problem1 := by
  rintro ⟨T, p, hp, per⟩
  obtain ⟨a, b, ha, hl, he⟩ := h T p
  exact no_short_period he hp hl (fun t ht _ => per _ (by omega))

end Ruliology.CellularAutomata.LeadReturns
