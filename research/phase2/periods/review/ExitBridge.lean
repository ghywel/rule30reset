module

public import SparsePhase
public import Ruliology.CellularAutomata.Rule30ExitPhase

/-!
# The active sparse phase is an exit phase at stride p

`Rule30ExitPhase.phase_of_periodic` finds a refined white phase for some
multiple p*q of a centre period. Under the sparse split condition with
p > 1, q = 1 already works. The changing phase r is white and its
successor is a different phase, which is fixed. The exit signal on that
phase is not eventually periodic, so the phase lies in one of the two
nontrivial cases of `Rule30ExitPhase.ExitBoundCore`.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseExit
open Rule30Jen Rule30Realization Rule30Prize Rule30FivePairRelay Rule30SparsePhase

private theorem nextPhase {T p a r : Nat} (hp : 1 < p) (late : T ≤ a)
    (hr : (a-T)%p = r) : (a+1-T)%p ≠ r := by
  rw [show a+1-T = a-T+1 by omega, Nat.add_mod, hr, Nat.mod_eq_of_lt hp]
  have lt : r < p := hr ▸ Nat.mod_lt _ (by omega)
  by_cases h : r+1 < p
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show r+1 = p by omega, Nat.mod_self]; omega

/-- With the sparse split condition and p > 1, take the unique active phase
r of `uniquePhase`. Every return to r from T+p on satisfies
`Rule30ExitPhase.Phase` at stride p. Its exit signal is not eventually
periodic, and the phase is one of the two nontrivial cases. -/
theorem exitAtSparse {T p : Nat} (hp : 1 < p)
    (per : ∀ t ≥ T, center (t+p) = center t)
    (no : NoSplit (count (fun t => cell t 0) T p) p) :
    ∃ r < p, Active seed 0 0 T p r ∧ ∀ a ≥ T+p, (a-T)%p = r →
      Rule30ExitPhase.Phase a p ∧
      ¬ EventuallyPeriodic (fun k => cell (a + k*p) 1) ∧
      (center (a+1) = true ∨ cell (a+1) (-1) ≠ center (a+2)) := by
  have per' : ∀ t ≥ T, evol seed (t+p) 0 = evol seed t 0 := by
    intro t ht
    rw [evol_seed, evol_seed]
    exact per t ht
  have left : seed 0 = true := by decide
  have below : ∀ i, i < (0:Int) → seed i = false := by
    intro i hi
    simp [seed]
    omega
  obtain ⟨r, hr, act, -, later⟩ := uniquePhase (lo := 0) (m := 0) left below (by omega) per'
    (by simpa only [evol_seed] using no)
  refine ⟨r, hr, act, fun a ha ar => ?_⟩
  -- The centre depends only on the phase from T on.
  have norm (x : Nat) (hx : T ≤ x) : center x = center (T + (x-T)%p) := by
    have h := Rule30ExitPhase.center_return (a:=T) (P:=p) per ((x-T)/p) ((x-T)%p)
    have d := Nat.mod_add_div (x-T) p
    rw [Nat.mul_comm] at d
    rwa [show T + (x-T)/p*p + (x-T)%p = x by omega] at h
  obtain ⟨v, hv, vr, vw, -, -⟩ := later p (by omega) (Nat.dvd_refl p) (T+p)
  have aw' : center a = false := by
    rw [norm a (by omega), ar, ← vr, ← norm v (by omega)]
    change cell v 0 = false
    rw [← evol_seed]
    exact vw
  have ph : Rule30ExitPhase.Phase a p := by
    refine ⟨by omega, fun t ht => per t (by omega), ?_, ?_⟩
    · intro k
      have h := Rule30ExitPhase.center_return (a:=a) (P:=p) (fun t ht => per t (by omega)) k 0
      simpa [aw'] using h
    · intro k
      have e : (a + k*p + 1 - T) % p = (a + 1 - T) % p := by
        rw [show a + k*p + 1 - T = a + 1 - T + k*p by omega, Nat.add_mul_mod_self_right]
      have f := act.1 (a + k*p + 1) (a+1) (by omega) (by omega) e
        (by rw [e]; exact nextPhase hp (by omega) ar)
      rw [evol_seed, evol_seed] at f
      simpa using f
  have aper : ¬ EventuallyPeriodic (fun k => cell (a + k*p) 1) := by
    rintro ⟨K, q, hq, hK⟩
    obtain ⟨v, hv, vr, -, ne, -⟩ := later (q*p) (Nat.mul_pos hq (by omega))
      ⟨q, Nat.mul_comm q p⟩ (a + K*p)
    have m0 : (v - a) % p = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq (m := v-T) (n := a-T) (k := p) (vr.trans ar.symm)
      rwa [show v - T - (a - T) = v - a by omega] at this
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero m0
    have kK : K ≤ k := by
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_lt_mul_of_pos_left lt (show 0 < p by omega)
      rw [Nat.mul_comm p K] at this
      omega
    have step := hK k kK
    simp only at step
    apply ne
    rw [evol_seed, evol_seed]
    rw [show v + q*p = a + (k+q)*p by rw [Nat.add_mul, Nat.mul_comm k p]; omega,
      show v = a + k*p by rw [Nat.mul_comm k p]; omega]
    exact step
  refine ⟨ph, aper, ?_⟩
  apply Classical.byContradiction
  intro triv
  have h1 : center (a+1) = false := by
    cases c : center (a+1)
    · rfl
    · exact absurd (Or.inl c) triv
  have he : cell (a+1) (-1) = center (a+2) :=
    Classical.byContradiction fun d => triv (Or.inr d)
  apply aper
  refine ⟨0, 1, by omega, fun k _ => ?_⟩
  simp only
  rw [Rule30ExitPhase.exit_white_of_trivial ph h1 he (k+1),
    Rule30ExitPhase.exit_white_of_trivial ph h1 he k]

end Ruliology.CellularAutomata.Rule30SparseExit
