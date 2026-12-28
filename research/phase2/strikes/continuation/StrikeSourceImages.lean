module
public import Ruliology.CellularAutomata.Rule30StrikePeriods

/-! The images of right-edge launches and the first meeting of two such walks. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StrikeSourceImages

open Rule30Realization (evol)
open Rule30Strikes
open Rule30StrikePeriods (Follows PrefixReturn follows_iff_return linked_follows)
open Rule30Diagonals (R)
open Rule30Realization (seed evol_seed)

private def rowMap (black : Nat → Bool) (t : Nat) : Nat :=
  if black t then t else t + 1

/-- The row occupied by the strike from the right edge after `d` steps. -/
def arrival (a : Nat) : Nat → Nat
  | 0 => a
  | d + 1 => if R (d + 1) (arrival a d) then arrival a d else arrival a d + 1

theorem arrival_eq_strike (a : Nat) : ∀ d,
    strike seed (a, a) d = (arrival a d, (arrival a d : Int) - d)
  | 0 => by simp [strike, arrival]
  | d + 1 => by
    rw [strike, arrival_eq_strike a d]
    unfold next
    have h : evol seed (arrival a d) ((arrival a d : Int) - d - 1) =
        R (d + 1) (arrival a d) := by
      rw [show (arrival a d : Int) - d - 1 = (arrival a d : Int) - ↑(d + 1) by omega]
      rw [evol_seed]
      rfl
    rw [h]
    cases c : R (d + 1) (arrival a d) <;> simp [arrival, c] <;> omega

/-- Two edge starts meet exactly when the images agree at some common depth. -/
theorem linked_iff_arrival (a b : Nat) :
    Linked (Black seed) (a,a) (b,b) ↔ ∃ d, arrival a d = arrival b d := by
  have black (t : Nat) : Black seed (t,t) := by
    unfold Black
    rw [evol_seed]
    simpa [R] using Rule30Diagonals.R_zero t
  rw [linked_iff_meet (black a) (black b)]
  constructor
  · rintro ⟨m,n,e⟩
    rw [arrival_eq_strike, arrival_eq_strike] at e
    have h := congrArg Prod.fst e
    have h' := congrArg Prod.snd e
    have mn : m = n := by simp only at h h'; omega
    subst n
    exact ⟨m,h⟩
  · rintro ⟨d,e⟩
    exact ⟨d,d,by rw [arrival_eq_strike, arrival_eq_strike, e]⟩

theorem arrival_mono_depth (a : Nat) {d e : Nat} (h : d ≤ e) :
    arrival a d ≤ arrival a e := by
  induction e with
  | zero => simp at h; subst d; exact Nat.le_refl _
  | succ e ih =>
    by_cases he : d = e + 1
    · subst d; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega))
        (by
          change arrival a e ≤ (if R (e + 1) (arrival a e) then arrival a e else arrival a e + 1)
          split <;> omega)

private theorem rowMap_mono (black : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    rowMap black a ≤ rowMap black b := by
  by_cases he : a = b
  · subst b; exact Nat.le_refl _
  · unfold rowMap; split <;> split <;> omega

theorem arrival_mono_start {a b : Nat} (h : a ≤ b) (d : Nat) :
    arrival a d ≤ arrival b d := by
  induction d with
  | zero => exact h
  | succ d ih => exact rowMap_mono (R (d + 1)) ih

theorem arrival_period (a d P : Nat) (clock : ∀ j t, j ≤ d → R j (t + P) = R j t) :
    arrival (a + P) d = arrival a d + P := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [arrival, ih (fun j t h => clock j t (Nat.le_succ_of_le h)),
      clock _ _ (Nat.le_refl _)]
    split <;> omega

/-- Membership in the image of a cohort of launches after `d` steps. -/
def Reached (launch : Nat → Prop) (d t : Nat) : Prop :=
  ∃ a, launch a ∧ arrival a d = t

/-- A marked parent arrives from the right in the same row or from the previous row. -/
theorem reached_succ_iff (launch : Nat → Prop) (d t : Nat) :
    Reached launch (d + 1) t ↔
      (Reached launch d t ∧ R (d + 1) t = true) ∨
      ∃ s, s + 1 = t ∧ Reached launch d s ∧ R (d + 1) s = false := by
  constructor
  · rintro ⟨a,ha,eq⟩
    unfold arrival at eq
    split at eq
    · exact Or.inl ⟨⟨a,ha,eq⟩,eq ▸ ‹_›⟩
    · exact Or.inr ⟨_,eq,⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr ‹_›⟩
  · rintro (⟨⟨a,ha,e⟩,color⟩ | ⟨s,st,⟨a,ha,e⟩,color⟩)
    · exact ⟨a,ha,by simp [arrival,e,color]⟩
    · exact ⟨a,ha,by simpa [arrival,e,color] using st⟩

/-- When a finite scan reaches a depth with arrival time beyond a row, every later depth
also lies beyond that row. This turns a finite scan into a certificate for missing meeting rows. -/
theorem no_meeting_row_of_scan (a b cap row : Nat) (late : row < arrival b cap)
    (scan : ∀ d, d < cap → arrival b d = row → arrival a d ≠ row) :
    ∀ d, arrival b d = row → arrival a d ≠ row := by
  intro d e
  by_cases h : d < cap
  · exact scan d h e
  · have := arrival_mono_depth b (show cap ≤ d by omega)
    omega

private theorem seed_origin_follows {P : Nat} (positive : 0 < P) : Follows seed (0,0) P := by
  have left : ∀ z : Int, z < 0 → seed z = false := by
    intro z hz
    simp [seed, show z ≠ 0 by omega]
  have returns : PrefixReturn seed (0,0) P := by
    intro z hz
    change z ≤ 0 at hz
    change evol seed (0 + P) (z - P) = evol seed 0 z
    by_cases eq : z = 0
    · subst z
      rw [Nat.zero_add, evol_seed, show (0 : Int) - P = 0 - (P : Int) by rfl]
      change Rule30Diagonals.D 0 P = true
      exact Rule30Diagonals.D_zero P
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega)]
      simp [evol, seed, eq]
  exact (follows_iff_return left (by decide) (by unfold Black; decide) positive).2
    ⟨0,returns⟩

/-- The first failure of any positive period on the right edge is a split between clusters. -/
theorem period_cut_is_split {P E : Nat} (positive : 0 < P)
    (cut : ∀ t : Nat, Follows seed (t,t) P ↔ t < E) :
    ¬ Linked (Black seed) (E - 1, ↑(E - 1)) (E,E) := by
  intro h
  have nonzero := (cut 0).1 (seed_origin_follows positive)
  have pass := (cut (E - 1)).2 (by omega)
  exact Nat.lt_irrefl _ ((cut E).1 ((linked_follows h P).1 pass))

/-- Number of marked positions in the first `n` positions. -/
def mass (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => mass f n + (f n).toNat

private theorem mass_pred (f : Nat → Bool) (n : Nat) :
    mass (fun t => f (t + 1)) n + (f 0).toNat = mass f (n + 1) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass] at ih ⊢
    omega

/-- One cycle of occupied positions, routed either to the same phase or to its successor.
The count of occupied outputs plus the count of collisions equals the input count. -/
theorem cyclic_route_count (clock occupied : Nat → Bool) (n : Nat) :
    let left := fun t => occupied t && clock t
    let down := fun t => occupied t && !clock t
    let old := fun t => down (if t = 0 then n else t - 1)
    mass (fun t => left t || old t) (n + 1) +
      mass (fun t => left t && old t) (n + 1) = mass occupied (n + 1) := by
  dsimp only
  let left := fun t => occupied t && clock t
  let down := fun t => occupied t && !clock t
  let old := fun t => down (if t = 0 then n else t - 1)
  change mass (fun t => left t || old t) (n+1) + mass (fun t => left t && old t) (n+1) = _
  have sumOrAnd (a b : Nat → Bool) (k : Nat) :
      mass (fun t => a t || b t) k + mass (fun t => a t && b t) k = mass a k + mass b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hb : ((a k || b k).toNat) + ((a k && b k).toNat) = (a k).toNat + (b k).toNat := by
        cases a k <;> cases b k <;> decide
      simp only [mass] at ih ⊢
      omega
  have parts (k : Nat) : mass left k + mass down k = mass occupied k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have step : (left k).toNat + (down k).toNat = (occupied k).toNat := by
        dsimp only [left, down]
        cases occupied k <;> cases clock k <;> decide
      simp only [mass] at ih ⊢
      omega
  have forward (k : Nat) : mass (fun t => old (t + 1)) k = mass down k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mass, mass, ih]
      have ht : old (k + 1) = down k := by simp [old]
      rw [ht]
  have rotated : mass old (n + 1) = mass down (n + 1) := by
    have h := mass_pred old n
    rw [forward, show old 0 = down n by simp [old]] at h
    rw [← h, mass]
  rw [sumOrAnd, rotated, parts]

/-- The first encounter of two edge walks at a common depth occurs in this row. -/
def FirstMeeting (a b d row : Nat) : Prop :=
  arrival a d = arrival b d ∧ arrival b d = row ∧
    ∀ k, k < d → arrival a k ≠ arrival b k

/-- The first meeting translates with a common clock. -/
theorem first_meeting_translate (a b d row P : Nat)
    (clock : ∀ j t, j ≤ d → R j (t + P) = R j t) :
    FirstMeeting (a + P) (b + P) d (row + P) ↔ FirstMeeting a b d row := by
  have move (s k : Nat) (hk : k ≤ d) := arrival_period s k P
    (fun j t hj => clock j t (Nat.le_trans hj hk))
  unfold FirstMeeting
  rw [move a d (Nat.le_refl d), move b d (Nat.le_refl d)]
  simp only [Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨p,q,fun k hk eq => h k hk ?_⟩
    rw [move _ _ (Nat.le_of_lt hk), move _ _ (Nat.le_of_lt hk), eq]
  · rintro ⟨p,q,h⟩
    refine ⟨p,q,fun k hk eq => h k hk ?_⟩
    rw [move _ _ (Nat.le_of_lt hk), move _ _ (Nat.le_of_lt hk)] at eq
    exact Nat.add_right_cancel eq

end Ruliology.CellularAutomata.Rule30StrikeSourceImages
