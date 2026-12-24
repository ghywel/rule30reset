module
public import Ruliology.CellularAutomata.Rule30BlackClockReach
public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupled001

/-!
# Logarithmic coupled `001` and `011` trap-entry deficits on kit main

Combining `Rule30BlackClockReach.outside_001_log` and `Rule30BlackClockReach.constant_gate_011_log`
with the outside-trap classifications `Rule30PeriodThreeEntry.outside_001` and
`Rule30PeriodThreeEntry.outside_011` upgrades coupled period-three trap entry from `W + 65`
(`Rule30PeriodThreeCoupled001.coupled_enters_001`) and `W + 461`
(`Rule30PeriodThreeCoupledEntry.coupled_enters_011`) to `W + T - 14⌊log₂ T⌋ - 87,606` and
`W + T - 14⌊log₂ T⌋ - 87,210` across all left-bounded configurations observed from age
`T ≥ 262,144`, and sharpens the single-seed forbidden gate-word thresholds from `2T + 65` and
`2T + 461` to `2T - 14⌊log₂ T⌋ - 87,606` and `2T - 14⌊log₂ T⌋ - 87,210`.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BlackClockReach
set_option autoImplicit false

open Rule30Jen Rule30Realization Rule30Ether Rule30EtherThree Rule30EtherThreeErosion
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables
open Rule30PeriodThreeCoupledEntry Rule30PeriodThreeCoupled001

private theorem log_margin_lt_self {T : Nat} (hT : 262144 ≤ T) :
    14 * T.log2 + 88000 ≤ T := by
  have hlog : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 hT
  have hpow : 2 ^ T.log2 ≤ T := (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
  have hgrow : ∀ m, 18 ≤ m → 14 * m + 88000 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h18 : m < 18
      · have hm17 : m = 17 := by omega
        subst m; decide
      · have prev := ih (by omega)
        have h18_pow : 2 ^ 18 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.pow_succ]
        omega
  exact Nat.le_trans (hgrow T.log2 hlog) hpow

private theorem evol_left_edge {c : Int → Bool} {W : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true) :
    ∀ s : Nat, (∀ p, p < -((W + s : Nat) : Int) → evol c s p = false) ∧
      evol c s (-((W + s : Nat) : Int)) = true
  | 0 => ⟨fun p hp => hleft p (by omega), hblack⟩
  | s + 1 => by
    obtain ⟨hl, hb⟩ := evol_left_edge hleft hblack s
    refine ⟨fun p hp => ?_, ?_⟩
    · show rule (evol c s (p - 1)) (evol c s p) (evol c s (p + 1)) = false
      rw [hl (p - 1) (by omega), hl p (by omega), hl (p + 1) (by omega)]
      rfl
    · show rule (evol c s (-((W + (s + 1) : Nat) : Int) - 1))
        (evol c s (-((W + (s + 1) : Nat) : Int)))
        (evol c s (-((W + (s + 1) : Nat) : Int) + 1)) = true
      rw [hl _ (by omega), hl _ (by omega),
          show -((W + (s + 1) : Nat) : Int) + 1 = -((W + s : Nat) : Int) by omega, hb]
      rfl

/-- Coupled `001` trap entry with `-14⌊log₂ T⌋ - 87,606` western-clock deficit for any
left-bounded configuration `c` with leftmost black cell at `-W` observed from age `T ≥ 262,144`. -/
theorem coupled_enters_001_log {c : Int → Bool} {W T N : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hN : N % 3 = 1)
    (late : W + T ≤ N + 14 * T.log2 + 87606)
    (clock : ∀ j, j < N → evol c (T + j) 0 = wordAt3 w001 j) :
    InTrap trap001 (rightFilm (evol c T)) N := by
  have hsmall := log_margin_lt_self hT
  have hN49 : 49 ≤ N := by omega
  let q := (N - 49) / 3
  have hn : N = 49 + 3 * q := by dsimp [q]; omega
  let cT := evol c T
  have drive : Drive (rightFilm cT) false true false 1 (16 + q) := by
    intro i hi
    have center (t : Nat) (ht : t < N) : rightFilm cT t 0 = decide (t % 3 = 2) := by
      show evol (evol c T) t 0 = _
      rw [Rule30PeriodThreeCoupledEntry.evol_add]
      exact (clock t ht).trans (wordAt3_001 t)
    refine ⟨?_, ?_, ?_⟩
    · simpa [show (1 + 3 * i) % 3 = 1 by omega] using center (1 + 3 * i) (by omega)
    · simpa [show (1 + 3 * i + 1) % 3 = 2 by omega] using center (1 + 3 * i + 1) (by omega)
    · simpa [show (1 + 3 * i + 2) % 3 = 0 by omega] using center (1 + 3 * i + 2) (by omega)
  apply Classical.byContradiction
  intro no
  have miss : ¬InTrap trap001 (rightFilm cT) (1 + 3 * (16 + q)) := by
    rwa [show 1 + 3 * (16 + q) = N by omega]
  have both : ∃ g : Bool, ∀ i, i ≤ q →
      code (rightFilm cT) (25 + 3 * i) 14 = (if g then 12831 else 9278) := by
    rcases outside_001 (rightFilm_isR30 cT) drive miss with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨g, codes⟩ := both
  apply outside_001_log (g := g) hleft hblack hT hn late clock
  intro i hi p hp1 hp2
  have hon : EtherOn (rightFilm cT) (if g then 1 else 0) 0 (25 + 3 * i) 14 := by
    refine etherOn_of_code (g := 1) (by omega) ?_ (codes i hi)
    cases g <;> decide
  have hp := hon p hp1 hp2
  show evol c (T + 25 + 3 * i) (p : Int) = ether3 ((if g then 1 else 0) + p) 1
  rw [show T + 25 + 3 * i = T + (25 + 3 * i) by omega,
      ← Rule30PeriodThreeCoupledEntry.evol_add]
  exact hp.trans (ether3_congr rfl (by omega))

/-- Single-seed `001` trap entry with `-14⌊log₂ T⌋ - 87,606` settled-edge reduction, sharpening
`Rule30PeriodThreeCoupled001.centre_001_coupled` (`T + 65 ≤ N`). -/
theorem centre_001_coupled_log {T N : Nat} (hT : 262144 ≤ T)
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w001 j)
    (hN : N % 3 = 1) (late : T ≤ N + 14 * T.log2 + 87606) :
    InTrap trap001 trueRight (T + N) := by
  have hIn := coupled_enters_001_log (c := seed) (W := 0)
    (fun p hp => by simp [seed, show p ≠ 0 by omega]) (by simp [seed])
    hT hN (by omega) (fun j hj => by rw [evol_seed]; exact clock j hj)
  refine trap_congr (fun p => ?_) hIn
  show cell (T + N) ((p + 1 : Nat) : Int) = evol (evol seed T) N ((p + 1 : Nat) : Int)
  rw [Rule30PeriodThreeCoupledEntry.evol_add, evol_seed]

/-- Single-seed forbidden gate words beside an eventual `001` from age
`2T - 14⌊log₂ T⌋ - 87,606` on, sharpening `Rule30PeriodThreeCoupled001.centre_free_001_coupled`
(`2T + 65 ≤ t`). -/
theorem centre_free_001_coupled_log {T : Nat} (hT : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T))
    {t : Nat} (late : 2 * T ≤ t + 14 * T.log2 + 87606) (ht : (t - T) % 3 = 1)
    {v : List Bool} (hv : v ∈ words001) :
    ¬∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  intro sp
  have hsmall := log_margin_lt_self hT
  have hTt : T ≤ t := by omega
  have clock : ∀ n j, j < n → cell (T + j) 0 = wordAt3 w001 j := fun _ j _ => by
    rw [h (T + j) (by omega)]; congr 1; omega
  have inTrue : InTrap trap001 trueRight (T + (t - T)) :=
    centre_001_coupled_log hT (clock (t - T)) ht (by omega)
  have inHalf : InTrap trap001 (half w001 (fun p => trueRight T p) 0) (t - T) := by
    refine trap_congr (fun p => ?_) inTrue
    exact (agree trueRight_isR30 (c := fun s => wordAt3 w001 (s + 0)) (clock (t - T))
      (t - T) (Nat.le_refl _) p).symm
  refine avoids_001 (φ := 0) (by omega) inHalf hv 0 (fun i hi => ?_)
  have e := agree trueRight_isR30 (c := fun s => wordAt3 w001 (s + 0))
    (T := T) (N := t - T + 3 * i) (clock _) (t - T + 3 * i) (Nat.le_refl _) 0
  rw [← sp i hi]
  show half w001 (fun p => trueRight T p) 0 (t - T + 3 * (0 + i)) 1 = cell (t + 3 * i) 1
  rw [show t - T + 3 * (0 + i) = t - T + 3 * i by omega]
  refine e.symm.trans ?_
  show cell (T + (t - T + 3 * i)) ((0 + 1 : Nat) : Int) = cell (t + 3 * i) 1
  rw [show T + (t - T + 3 * i) = t + 3 * i by omega]
  rfl

private theorem constant_gate_011_after {c : Int → Bool} {W T r : Nat} (s : Nat) {g : Bool}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T)
    (h0 : ∀ j, j ≤ 3 * r → evol c (T + (s + j)) 0 = wordAt3 w011 (s + j))
    (hs3 : s % 3 = 0)
    (hg : ∀ k, k < r → evol c (T + (s + 3 * k)) 1 = g) :
    3 * r + 14 * T.log2 + 87667 ≤ W + s + T := by
  obtain ⟨hls, hbs⟩ := evol_left_edge hleft hblack s
  exact constant_gate_011_log (c := evol c s) (W := W + s) (T := T) (r := r) (g := g)
    hls hbs hT
    (fun j hj => by
      rw [Rule30PeriodThreeCoupledEntry.evol_add, show s + (T + j) = T + (s + j) by omega, h0 j hj]
      unfold wordAt3; congr 1; omega)
    (fun k hk => by
      rw [Rule30PeriodThreeCoupledEntry.evol_add, show s + (T + 3 * k) = T + (s + 3 * k) by omega,
          hg k hk])

/-- Coupled `011` trap entry with `-14⌊log₂ T⌋ - 87,210` western-clock deficit for any
left-bounded configuration `c` with leftmost black cell at `-W` observed from age `T ≥ 262,144`. -/
theorem coupled_enters_011_log {c : Int → Bool} {W T N : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hN : N % 3 = 0)
    (late : W + T ≤ N + 14 * T.log2 + 87210)
    (clock : ∀ j, j < N → evol c (T + j) 0 = wordAt3 w011 j) :
    InTrap trap011 (rightFilm (evol c T)) N := by
  have hsmall := log_margin_lt_self hT
  have hN306 : 306 ≤ N := by omega
  let q := (N - 306) / 3
  have hNq : N = 0 + 3 * (102 + q) := by dsimp [q]; omega
  let cT := evol c T
  have hd : Drive (rightFilm cT) false true true 0 (102 + q) := by
    intro i hi
    have center (t : Nat) (ht : t < N) : rightFilm cT t 0 = decide (1 ≤ t % 3) := by
      show evol (evol c T) t 0 = _
      rw [Rule30PeriodThreeCoupledEntry.evol_add]
      exact (clock t ht).trans (wordAt3_011 t)
    refine ⟨?_, ?_, ?_⟩
    · simpa [show (3 * i) % 3 = 0 by omega] using center (3 * i) (by omega)
    · simpa [show (3 * i + 1) % 3 = 1 by omega] using center (3 * i + 1) (by omega)
    · simpa [show (3 * i + 2) % 3 = 2 by omega] using center (3 * i + 2) (by omega)
  apply Classical.byContradiction
  intro no
  have no' : ¬InTrap trap011 (rightFilm cT) (0 + 3 * (102 + q)) := by rwa [← hNq]
  have hout := outside_011 (rightFilm_isR30 cT) hd no'
  have hbound := constant_gate_011_after 153 (r := q + 1) (g := false) hleft hblack hT
    (fun j hj => clock (153 + j) (by omega)) (by decide)
    (fun k hk => by
      have hc := hout k (by omega)
      have hbit := cell_of_code hc (j := 0) (by decide)
      have h0bit : (142378952 : Nat).testBit 0 = false := by decide
      rw [h0bit] at hbit
      show evol c (T + (153 + 3 * k)) 1 = false
      rw [← Rule30PeriodThreeCoupledEntry.evol_add]
      exact hbit)
  omega

/-- Single-seed `011` trap entry with `-14⌊log₂ T⌋ - 87,210` settled-edge reduction, sharpening
`Rule30PeriodThreeCoupledEntry.centre_011_coupled` (`T + 461 ≤ N`). -/
theorem centre_011_coupled_log {T N : Nat} (hT : 262144 ≤ T)
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w011 j)
    (hN : N % 3 = 0) (late : T ≤ N + 14 * T.log2 + 87210) :
    InTrap trap011 trueRight (T + N) := by
  have hIn := coupled_enters_011_log (c := seed) (W := 0)
    (fun p hp => by simp [seed, show p ≠ 0 by omega]) (by simp [seed])
    hT hN (by omega) (fun j hj => by rw [evol_seed]; exact clock j hj)
  refine trap_congr (fun p => ?_) hIn
  show cell (T + N) ((p + 1 : Nat) : Int) = evol (evol seed T) N ((p + 1 : Nat) : Int)
  rw [Rule30PeriodThreeCoupledEntry.evol_add, evol_seed]

/-- Single-seed forbidden gate words beside an eventual `011` from age
`2T - 14⌊log₂ T⌋ - 87,210` on, sharpening `Rule30PeriodThreeCoupledEntry.centre_free_011_coupled`
(`2T + 461 ≤ t`). -/
theorem centre_free_011_coupled_log {T : Nat} (hT : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t - T))
    {t : Nat} (late : 2 * T ≤ t + 14 * T.log2 + 87210) (ht : (t - T) % 3 = 0)
    {v : List Bool} (hv : v ∈ words011) :
    ¬∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  intro sp
  have hsmall := log_margin_lt_self hT
  have hTt : T ≤ t := by omega
  have clock : ∀ n j, j < n → cell (T + j) 0 = wordAt3 w011 j := fun _ j _ => by
    rw [h (T + j) (by omega)]; congr 1; omega
  have inTrue : InTrap trap011 trueRight (T + (t - T)) :=
    centre_011_coupled_log hT (clock (t - T)) ht (by omega)
  have inHalf : InTrap trap011 (half w011 (fun p => trueRight T p) 0) (t - T) := by
    refine trap_congr (fun p => ?_) inTrue
    exact (agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0)) (clock (t - T))
      (t - T) (Nat.le_refl _) p).symm
  refine avoids_011 (φ := 0) (by omega) inHalf hv 0 (fun i hi => ?_)
  have e := agree trueRight_isR30 (c := fun s => wordAt3 w011 (s + 0))
    (T := T) (N := t - T + 3 * i) (clock _) (t - T + 3 * i) (Nat.le_refl _) 0
  rw [← sp i hi]
  show half w011 (fun p => trueRight T p) 0 (t - T + 3 * (0 + i)) 1 = cell (t + 3 * i) 1
  rw [show t - T + 3 * (0 + i) = t - T + 3 * i by omega]
  refine e.symm.trans ?_
  show cell (T + (t - T + 3 * i)) ((0 + 1 : Nat) : Int) = cell (t + 3 * i) 1
  rw [show T + (t - T + 3 * i) = t + 3 * i by omega]
  rfl

end Ruliology.CellularAutomata.Rule30BlackClockReach
