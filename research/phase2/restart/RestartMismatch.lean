import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! N49 (claudeIntel). The restart criterion on the singleton orbit.

At an age `T` with a black centre, a row `P` is *prescribed* when it has the singleton's own centre and east at
`T` and its centre alternates for ever (`Prescribed`). Such a row exists and is unique
(`prescribed_exists`, `prescribed_unique`): it is the west prescribed by the singleton's own eastern half.
* `restart_break`: if the actual west first differs from the prescribed one at depth `d`, the centre alternates
  for `d - 1` more ticks and breaks the alternation exactly at `T + d`.
* `no_period_two_iff_mismatch`: the singleton's centre is not eventually of period two exactly when, at every
  black age, the actual west differs somewhere from the prescribed one.
* `no_period_two_iff_cofinal_mismatch`: mismatches at arbitrarily late black ages already suffice.
The two inputs are the kit's light cone (`evol_window`) and left-edge sensitivity (`evol_flip_leftmost`). -/

namespace PhaseTwo.RestartMismatch
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30LightCone

/-- The alternation proposed from a black age: black at even offsets. -/
def alt (j : Nat) : Bool := decide (j % 2 = 0)

theorem alt_succ (j : Nat) : alt (j+1) = !alt j := by
  unfold alt
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h, Nat.add_mod]

/-- Two rows that agree east of `-d` and differ at `-d` have the same centre for `d` ticks and opposite centres
at tick `d`. -/
theorem first_difference {x x' : Int → Bool} {d : Nat}
    (agree : ∀ q : Int, -(d:Int) < q → x' q = x q) (flip : x' (-(d:Int)) = !x (-(d:Int))) :
    (∀ j, j < d → evol x' j 0 = evol x j 0) ∧ evol x' d 0 = !evol x d 0 := by
  refine ⟨fun j hj => evol_window (fun q lo _ => agree q (by omega)), ?_⟩
  refine evol_flip_leftmost d 0 (fun q lo _ => agree q (by omega)) ?_
  rw [Int.zero_sub]; exact flip

/-- Restarting the singleton's row at age `T`. -/
theorem evol_cell (T j : Nat) (p : Int) : evol (cell T) j p = cell (T+j) p := by
  have h : (fun p => evol seed T p) = cell T := funext (evol_seed T)
  rw [← h, Rule30ZeroBoundaryBarriers.evol_restart seed T j p, evol_seed]

/-- `P` has the singleton's centre and east at age `T`, and its centre alternates for ever. -/
def Prescribed (T : Nat) (P : Int → Bool) : Prop :=
  (∀ q : Int, 0 ≤ q → P q = cell T q) ∧ ∀ j, evol P j 0 = alt j

private theorem neq_flip {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- **First difference at depth `d`, first break at `T + d`.** -/
theorem restart_break {T d : Nat} {P : Int → Bool} (pres : Prescribed T P)
    (same : ∀ k : Nat, k < d → P (-(k:Int)) = cell T (-(k:Int)))
    (diff : P (-(d:Int)) ≠ cell T (-(d:Int))) :
    (∀ j, j < d → cell (T+j) 0 = alt j) ∧ cell (T+d) 0 = !alt d := by
  have agree : ∀ q : Int, -(d:Int) < q → cell T q = P q := by
    intro q hq
    by_cases h : 0 ≤ q
    · exact (pres.1 q h).symm
    · have e : q = -(((-q).toNat : Nat) : Int) := by omega
      rw [e]; exact (same (-q).toNat (by omega)).symm
  have key := first_difference (x := P) (x' := cell T) agree (neq_flip diff)
  refine ⟨fun j hj => ?_, ?_⟩
  · have := key.1 j hj
    rw [evol_cell, pres.2 j] at this; exact this
  · have := key.2
    rw [evol_cell, pres.2 d] at this; exact this

private theorem exists_least (Q : Nat → Prop) (n : Nat) (hn : Q n) : ∃ w, Q w ∧ ∀ j, j < w → ¬ Q j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ Q j
    · obtain ⟨j, lt, hj⟩ := earlier
      exact ih j lt hj
    · exact ⟨n, hn, fun j lt hj => earlier ⟨j, lt, hj⟩⟩

/-- A prescribed row is the actual one, or the alternation from `T` breaks at its first difference. -/
theorem prescribed_eq_or_break {T : Nat} {P : Int → Bool} (pres : Prescribed T P) :
    (∀ q : Int, P q = cell T q) ∨
    ∃ d : Nat, 0 < d ∧ P (-(d:Int)) ≠ cell T (-(d:Int)) ∧ (∀ k : Nat, k < d → P (-(k:Int)) = cell T (-(k:Int))) ∧
      (∀ j, j < d → cell (T+j) 0 = alt j) ∧ cell (T+d) 0 = !alt d := by
  by_cases all : ∀ k : Nat, P (-(k:Int)) = cell T (-(k:Int))
  · left
    intro q
    by_cases h : 0 ≤ q
    · exact pres.1 q h
    · have e : q = -(((-q).toNat : Nat) : Int) := by omega
      rw [e]; exact all _
  · right
    obtain ⟨k0, hk0⟩ := Classical.not_forall.mp all
    obtain ⟨d, hd, least⟩ := exists_least (fun k => P (-(k:Int)) ≠ cell T (-(k:Int))) k0 hk0
    have same : ∀ k : Nat, k < d → P (-(k:Int)) = cell T (-(k:Int)) := fun k hk =>
      Classical.byContradiction fun h => least k hk h
    have pos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro z
      subst z
      exact hd (by simpa using pres.1 0 (by omega))
    exact ⟨d, pos, hd, same, restart_break pres same hd⟩

/-- **The prescribed row is unique.** -/
theorem prescribed_unique {T : Nat} {P P' : Int → Bool} (h : Prescribed T P) (h' : Prescribed T P') :
    ∀ q : Int, P q = P' q := by
  intro q
  by_cases hq : 0 ≤ q
  · rw [h.1 q hq, h'.1 q hq]
  · apply Classical.byContradiction
    intro ne
    have ex : ∃ k : Nat, P (-(k:Int)) ≠ P' (-(k:Int)) :=
      ⟨(-q).toNat, by rwa [show -(((-q).toNat : Nat) : Int) = q by omega]⟩
    obtain ⟨k0, hk0⟩ := ex
    obtain ⟨d, hd, least⟩ := exists_least (fun k => P (-(k:Int)) ≠ P' (-(k:Int))) k0 hk0
    have agree : ∀ r : Int, -(d:Int) < r → P' r = P r := by
      intro r hr
      by_cases h0 : 0 ≤ r
      · rw [h.1 r h0, h'.1 r h0]
      · have e : r = -(((-r).toNat : Nat) : Int) := by omega
        rw [e]
        exact (Classical.byContradiction fun c => least (-r).toNat (by omega) c).symm
    have key := (first_difference (x := P) (x' := P') agree (neq_flip hd)).2
    rw [h.2 d, h'.2 d] at key
    cases hh : alt d <;> simp [hh] at key

/-! ### The prescribed row exists: fix the west one depth at a time. -/

/-- After stage `k` the centre alternates through tick `k`; cells deeper than `k` are white. -/
def stage (E : Int → Bool) : Nat → Int → Bool
  | 0 => fun q => if 0 ≤ q then E q else false
  | k+1 => fun q => if q = -((k+1 : Nat) : Int) then xor (evol (stage E k) (k+1) 0) (alt (k+1)) else stage E k q

theorem stage_east (E : Int → Bool) : ∀ (k : Nat) (q : Int), 0 ≤ q → stage E k q = E q
  | 0, q, h => by simp [stage, h]
  | k+1, q, h => by
    have ne : q ≠ -((k+1 : Nat) : Int) := by omega
    simp only [stage, ne, ite_false]
    exact stage_east E k q h

theorem stage_deep (E : Int → Bool) : ∀ (k : Nat) (q : Int), q < -(k:Int) → stage E k q = false
  | 0, q, h => by
    have : ¬ (0 ≤ q) := by omega
    simp [stage, this]
  | k+1, q, h => by
    have ne : q ≠ -((k+1 : Nat) : Int) := by omega
    simp only [stage, ne, ite_false]
    exact stage_deep E k q (by omega)

theorem stage_stable (E : Int → Bool) (k : Nat) (q : Int) (hq : -(k:Int) ≤ q) :
    ∀ m, stage E (k+m) q = stage E k q
  | 0 => rfl
  | m+1 => by
    have ne : q ≠ -((k+m+1 : Nat) : Int) := by omega
    show stage E (k+m+1) q = stage E k q
    simp only [stage, ne, ite_false]
    exact stage_stable E k q hq m

theorem stage_alternates (E : Int → Bool) (black : E 0 = true) :
    ∀ (k j : Nat), j ≤ k → evol (stage E k) j 0 = alt j
  | 0, j, h => by
    have : j = 0 := by omega
    subst this
    show stage E 0 0 = alt 0
    simp [stage, black, alt]
  | k+1, j, h => by
    have near : ∀ q : Int, -((k+1 : Nat) : Int) < q → stage E (k+1) q = stage E k q := by
      intro q hq
      have ne : q ≠ -((k+1 : Nat) : Int) := by omega
      simp only [stage, ne, ite_false]
    by_cases hj : j ≤ k
    · rw [evol_window (x := stage E k) (x' := stage E (k+1)) (fun q lo _ => near q (by omega))]
      exact stage_alternates E black k j hj
    · have e : j = k+1 := by omega
      subst e
      have white : stage E k (-((k+1 : Nat) : Int)) = false := stage_deep E k _ (by omega)
      have tip : stage E (k+1) (-((k+1 : Nat) : Int)) = xor (evol (stage E k) (k+1) 0) (alt (k+1)) := by
        simp [stage]
      cases hb : xor (evol (stage E k) (k+1) 0) (alt (k+1)) with
      | false =>
        have same : ∀ q : Int, 0 - ((k+1 : Nat) : Int) ≤ q → q ≤ 0 + ((k+1 : Nat) : Int) →
            stage E (k+1) q = stage E k q := by
          intro q lo _
          by_cases hq : q = -((k+1 : Nat) : Int)
          · rw [hq, tip, hb, white]
          · exact near q (by omega)
        rw [evol_window same]
        revert hb
        cases evol (stage E k) (k+1) 0 <;> cases alt (k+1) <;> simp
      | true =>
        have flip : stage E (k+1) (-((k+1 : Nat) : Int)) = !stage E k (-((k+1 : Nat) : Int)) := by
          rw [tip, hb, white]; rfl
        have key := (first_difference (x := stage E k) (x' := stage E (k+1)) near flip).2
        rw [key]
        revert hb
        cases evol (stage E k) (k+1) 0 <;> cases alt (k+1) <;> simp

/-- The limit of the stages. -/
def limit (E : Int → Bool) (q : Int) : Bool := stage E (-q).toNat q

theorem limit_eq_stage (E : Int → Bool) (k : Nat) (q : Int) (hq : -(k:Int) ≤ q) :
    limit E q = stage E k q := by
  unfold limit
  have le : (-q).toNat ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  exact (stage_stable E (-q).toNat q (by omega) m).symm

/-- **The prescribed row exists at every black age.** -/
theorem prescribed_exists {T : Nat} (black : cell T 0 = true) : ∃ P, Prescribed T P := by
  refine ⟨limit (cell T), fun q hq => ?_, fun j => ?_⟩
  · rw [limit_eq_stage (cell T) 0 q (by omega)]
    exact stage_east (cell T) 0 q hq
  · rw [evol_window (x := stage (cell T) j) (x' := limit (cell T))
      (fun q lo _ => limit_eq_stage (cell T) j q (by omega))]
    exact stage_alternates (cell T) black j j (Nat.le_refl j)

private theorem nonconstant (i : Int) : ¬∃ T b, ∀ t, T ≤ t → cell t i = b := by
  simpa only [evol_seed] using
    (Rule30FiniteConfigs.no_column_eventually_constant (x:=seed) (lo:=0) rfl
      (fun p hp => by simp [seed]; omega) i)

/-- **The restart criterion.** The singleton's centre is not eventually of period two exactly when, at every
age with a black centre, the actual row differs from the prescribed row at some depth west of the centre. -/
theorem no_period_two_iff_mismatch :
    (¬ ∃ T0, ∀ t, T0 ≤ t → cell (t+2) 0 = cell t 0) ↔
    ∀ T, cell T 0 = true → ∀ P, Prescribed T P →
      ∃ d : Nat, 0 < d ∧ P (-(d:Int)) ≠ cell T (-(d:Int)) := by
  constructor
  · intro no T _ P pres
    rcases prescribed_eq_or_break pres with eq | ⟨d, pos, ne, _⟩
    · refine (no ⟨T, fun t ht => ?_⟩).elim
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      have fn : P = cell T := funext eq
      have a := pres.2 j
      have b := pres.2 (j+2)
      rw [fn, evol_cell] at a b
      rw [show T + j + 2 = T + (j+2) by omega, a, b, alt_succ, alt_succ]
      cases alt j <;> rfl
    · exact ⟨d, pos, ne⟩
  · intro every ⟨T0, per⟩
    have flips := Rule30FiniteConfigs.alternates_of_period_two per (nonconstant 0)
    have later : ∃ T, T0 ≤ T ∧ cell T 0 = true := by
      cases h : cell T0 0 with
      | true => exact ⟨T0, Nat.le_refl _, h⟩
      | false => exact ⟨T0+1, by omega, by rw [flips T0 (Nat.le_refl _), h]; rfl⟩
    obtain ⟨T, late, black⟩ := later
    have pres : Prescribed T (cell T) := by
      refine ⟨fun _ _ => rfl, fun j => ?_⟩
      rw [evol_cell]
      induction j with
      | zero => simpa [alt] using black
      | succ j ih =>
        rw [show T + (j+1) = T + j + 1 by omega, flips (T+j) (by omega), ih, alt_succ]
    obtain ⟨d, _, ne⟩ := every T black (cell T) pres
    exact ne rfl

/-- Under an alternation from `T0`, the actual row at every later black age is its own prescribed row. -/
theorem actual_prescribed {T0 T : Nat} (flips : ∀ t, T0 ≤ t → cell (t+1) 0 = !cell t 0) (late : T0 ≤ T)
    (black : cell T 0 = true) : Prescribed T (cell T) := by
  refine ⟨fun _ _ => rfl, fun j => ?_⟩
  rw [evol_cell]
  induction j with
  | zero => simpa [alt] using black
  | succ j ih =>
    rw [show T + (j+1) = T + j + 1 by omega, flips (T+j) (by omega), ih, alt_succ]

/-- **The cofinal form.** It is enough that mismatches occur at arbitrarily late black ages. -/
theorem no_period_two_iff_cofinal_mismatch :
    (¬ ∃ T0, ∀ t, T0 ≤ t → cell (t+2) 0 = cell t 0) ↔
    ∀ T0, ∃ T, T0 ≤ T ∧ cell T 0 = true ∧ ∀ P, Prescribed T P →
      ∃ d : Nat, 0 < d ∧ P (-(d:Int)) ≠ cell T (-(d:Int)) := by
  constructor
  · intro no T0
    have black : ∃ T, T0 ≤ T ∧ cell T 0 = true := by
      apply Classical.byContradiction
      intro none
      refine nonconstant 0 ⟨T0, false, fun t ht => ?_⟩
      cases h : cell t 0 with
      | false => rfl
      | true => exact (none ⟨t, ht, h⟩).elim
    obtain ⟨T, late, hb⟩ := black
    exact ⟨T, late, hb, no_period_two_iff_mismatch.mp no T hb⟩
  · intro often ⟨T0, per⟩
    have flips := Rule30FiniteConfigs.alternates_of_period_two per (nonconstant 0)
    obtain ⟨T, late, black, every⟩ := often T0
    obtain ⟨d, _, ne⟩ := every (cell T) (actual_prescribed flips late black)
    exact ne rfl

end PhaseTwo.RestartMismatch
