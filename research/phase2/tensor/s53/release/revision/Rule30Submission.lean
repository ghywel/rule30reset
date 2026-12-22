import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30FiniteConfigs
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30WhiteEnd

/-! Eastern completions. Compatibility version for the older verifier.
The named kit excerpts below supply lemmas unavailable at that revision.
The new classification starts in namespace Rule30Settling. -/
open Ruliology.CellularAutomata

/- Rule30AlternatingPreimageSync (Molina), kit 89a5cce, lines ((13, 14), (16, 165)). -/
namespace Rule30Submission.Rule30AlternatingPreimageSync
open Ruliology.CellularAutomata Rule30Realization

/-- Increasing depth moves west, so depth `-1` is the first eastern cell. -/
def west (x : Int → Bool) (t : Nat) (d : Int) : Bool := evol x t (-d)

theorem inverse (x : Int → Bool) (t : Nat) (d : Int) :
    west x t (d+1) = (west x (t+1) d ^^ (west x t d || west x t (d-1))) := by
  have h (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl
  unfold west
  rw [show -(d+1) = -d-1 by omega, show -(d-1) = -d+1 by omega]
  exact h _ _

def carry (v : Bool × Bool) (b : Bool) : Bool × Bool := (v.2, b ^^ (v.1 || v.2))

def scan (image : Nat → Bool) (init : Bool × Bool) : Nat → Bool × Bool
  | 0 => init
  | n+1 => carry (scan image init n) (image n)

theorem scan_physical (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    scan (fun i => west x (t+1) (d+i)) (west x t (d-1), west x t d) n =
      (west x t (d+n-1), west x t (d+n)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih]
    change (west x t (d+n), west x (t+1) (d+n) ^^ (west x t (d+n-1) || west x t (d+n))) = _
    rw [show d+(↑(n+1):Int)-1 = d+n by omega, show d+(↑(n+1):Int) = d+n+1 by omega,
      Bool.or_comm (west x t (d+n-1)), ← inverse]

theorem bit_after_010 (a b : Bool) : (carry (carry (carry (a,b) false) true) false).2 = true := by
  cases a <;> cases b <;> rfl

theorem bit_after_011 (a b : Bool) : (carry (carry (carry (a,b) false) true) true).2 = false := by
  cases a <;> cases b <;> rfl

theorem reset_after_010b (a b c : Bool) :
    carry (carry (carry (carry (a,b) false) true) false) c = (true,!c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- At depth `d`, reading physical image `010c` fixes the next two preimage cells. -/
theorem physical_010_reset (x : Int → Bool) (t : Nat) (d : Int)
    (h0 : west x (t+1) d = false) (h1 : west x (t+1) (d+1) = true)
    (h2 : west x (t+1) (d+2) = false) :
    west x t (d+3) = true ∧ west x t (d+4) = !(west x (t+1) (d+3)) := by
  have h := scan_physical x t d 4
  change carry (carry (carry (carry (_,_) (west x (t+1) (d+0)))
    (west x (t+1) (d+1))) (west x (t+1) (d+2))) (west x (t+1) (d+3)) =
      (west x t (d+4-1),west x t (d+4)) at h
  rw [Int.add_zero] at h
  rw [h0,h1,h2,reset_after_010b,show d+4-1=d+3 by omega] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩

def alternate (phase : Bool) (m : Nat) : Bool := if m%2 = 0 then phase else !phase

theorem alternate_succ (phase : Bool) (m : Nat) : alternate phase (m+1) = !(alternate phase m) := by
  unfold alternate
  by_cases even : m%2 = 0
  · simp [even, show (m+1)%2 ≠ 0 by omega]
  · simp [even, show (m+1)%2 = 0 by omega]

private theorem four_alt (a b phase : Bool) :
    (carry (carry (carry (carry (a,b) phase) (!phase)) phase) (!phase)).2 = phase := by
  cases a <;> cases b <;> cases phase <;> rfl

/-- One rewind drops at most four cells from the near end and exposes one at the far end. -/
theorem rewind_one (x : Int → Bool) (t lo hi : Nat) (phase : Bool)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (t+1) m = alternate phase m)
    (m : Nat) (near : lo+4 ≤ m) (far : m < hi+1) : west x t m = alternate phase m := by
  let d := m-4
  have where_m : d+4=m := by omega
  have readings (i : Nat) (small : i < 4) :
      west x (t+1) ((d:Int)+i) = alternate phase (d+i) := by
    rw [← Int.natCast_add]
    exact band _ (by omega) (by omega)
  have h := congrArg Prod.snd (scan_physical x t (d:Int) 4)
  change (carry (carry (carry (carry (_,_) (west x (t+1) ((d:Int)+(↑(0:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(1:Nat):Int)))) (west x (t+1) ((d:Int)+(↑(2:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(3:Nat):Int)))).2 = west x t ((d:Int)+4) at h
  rw [readings 0 (by decide), readings 1 (by decide), readings 2 (by decide),
    readings 3 (by decide)] at h
  change (carry (carry (carry (carry (_,_) (alternate phase d)) (alternate phase (d+1)))
    (alternate phase (d+1+1))) (alternate phase (d+1+1+1))).2 = _ at h
  simp only [alternate_succ, Bool.not_not, four_alt] at h
  show west x t (m:Int) = _
  rw [← where_m, Int.natCast_add]
  change west x t ((d:Int)+4) = alternate phase (d+1+1+1+1)
  simpa only [alternate_succ, Bool.not_not] using h.symm

theorem rewind (x : Int → Bool) (age T : Nat) (phase : Bool) (lo hi : Nat)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (age+T) m = alternate phase m)
    (m : Nat) (near : lo+4*T ≤ m) (far : m < hi+T) : west x age m = alternate phase m := by
  induction T generalizing lo hi with
  | zero => exact band m (by omega) (by omega)
  | succ T ih =>
    exact ih (lo+4) (hi+1) (fun q a b => rewind_one x (age+T) lo hi phase band q a b)
      (by omega) (by omega)

private theorem or_opposite (b : Bool) : ((!b) || b) = true := by cases b <;> rfl

theorem constant_bridge (x : Int → Bool) (T stop : Nat) (phase : Bool)
    (center : ∀ t, T ≤ t → t < stop → west x t 0 = phase)
    (mask : ∀ t, T ≤ t → t+1 < stop → (west x t 0 || west x t (-1)) = true)
    (m t : Nat) (start : T ≤ t) (window : t+m < stop) : west x t m = alternate phase m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => simpa [alternate] using center t start (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega) (by omega), mask _ start (by omega)] at h
        simpa [alternate] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega) (by omega),
          ih (k+1) (by omega) t start (by omega), ih k (by omega) t start (by omega)] at h
        simpa [alternate_succ, or_opposite] using h

theorem black_tail_sync (x : Int → Bool) (T B m : Nat)
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = true)
    (near : 4*T ≤ m) (far : m < T+B) : x (-(m:Int)) = alternate true m := by
  have h : ∀ k, 0 ≤ k → k < B → west x T k = alternate true k := by
    intro k _ hk
    refine constant_bridge x T (T+B) true center ?_ k T (by omega) (by omega)
    intro t late fit
    simp [show west x t 0 = true from center t late (by omega)]
  exact rewind x 0 T true 0 B (by simpa only [Nat.zero_add] using h) m (by omega) (by omega)

theorem white_tail_sync (x : Int → Bool) (T B m : Nat)
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = false) (latch : evol x T 1 = true)
    (near : 4*T ≤ m) (far : m < T+B) : x (-(m:Int)) = alternate false m := by
  have latched (k : Nat) (fit : T+k < T+B) : evol x (T+k) 1 = true := by
    induction k with
    | zero => exact latch
    | succ k ih =>
      change (evol x (T+k) 0 ^^ (evol x (T+k) 1 || evol x (T+k) 2)) = true
      rw [center _ (by omega) (by omega), ih (by omega)]
      rfl
  have h : ∀ k, 0 ≤ k → k < B → west x T k = alternate false k := by
    intro k _ hk
    refine constant_bridge x T (T+B) false center ?_ k T (by omega) (by omega)
    intro t late fit
    have hs := latched (t-T) (by omega)
    rw [show T+(t-T)=t by omega] at hs
    change (evol x t 0 || evol x t 1) = true
    simp [hs]
  exact rewind x 0 T false 0 B (by simpa only [Nat.zero_add] using h) m (by omega) (by omega)
end Rule30Submission.Rule30AlternatingPreimageSync

/- Rule30MultiStrainHealing (Quint), kit 89a5cce, lines ((24, 29), (31, 238)). -/
namespace Rule30Submission.Rule30MultiStrainHealing
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization

/-! ### 1. Five-cell shielded DAG contraction and speed-`2/9` crystal invasion on `Int` -/

private theorem rule_eq_xor_or (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero_step (x : Int -> Bool) (p : Int) : evol x 0 p = x p := rfl
private theorem evol_succ_step (x : Int -> Bool) (n : Nat) (p : Int) :
    evol x (n + 1) p = rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) := rfl

private theorem evol_semiflow : forall (s d : Nat) (x : Int -> Bool) (p : Int),
    evol (fun q => evol x s q) d p = evol x (s + d) p
  | s, 0, x, p => by rw [evol_zero_step, Nat.add_zero]
  | s, d + 1, x, p => by
      rw [evol_succ_step, evol_semiflow s d x (p - 1), evol_semiflow s d x p,
          evol_semiflow s d x (p + 1), Nat.add_succ, ← evol_succ_step]

/-- Spatially alternating stationary crystal `...010101...` on `Int` (`true` on odd integers). -/
def altZ (p : Int) : Bool := p % 2 == 1

private theorem altZ_even (m : Int) : altZ (2 * m) = false := by unfold altZ; simp
private theorem altZ_odd (m : Int) : altZ (2 * m + 1) = true := by unfold altZ; simp
private theorem altZ_odd_sub (m : Int) : altZ (2 * m - 1) = true := by unfold altZ; simp

private theorem evol_altZ_fixed : forall (t : Nat) (p : Int), evol altZ t p = altZ p
  | 0, p => evol_zero_step altZ p
  | t + 1, p => by
      rw [evol_succ_step, evol_altZ_fixed t (p - 1), evol_altZ_fixed t p,
          evol_altZ_fixed t (p + 1), rule_eq_xor_or]
      unfold altZ
      by_cases hp : p % 2 = 1
      · have hm : (p - 1) % 2 = 0 := by omega
        have hpl : (p + 1) % 2 = 0 := by omega
        simp [hp, hm, hpl]
      · have hp0 : p % 2 = 0 := by omega
        have hm : (p - 1) % 2 = 1 := by omega
        have hpl : (p + 1) % 2 = 1 := by omega
        simp [hp0, hm, hpl]

private theorem evol_altZ_left_shield (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall (t : Nat) (p : Int), p < 2 * M -> evol x t p = altZ p
  | 0, p, hp => by rw [evol_zero_step]; exact hx p hp
  | t + 1, p, hp => by
      rw [evol_succ_step, rule_eq_xor_or]
      by_cases hp1 : p + 1 < 2 * M
      · rw [evol_altZ_left_shield M x hx t (p - 1) (by omega),
            evol_altZ_left_shield M x hx t p hp,
            evol_altZ_left_shield M x hx t (p + 1) hp1, ← rule_eq_xor_or]
        have hf := evol_altZ_fixed 1 p
        rw [evol_succ_step, evol_zero_step, evol_zero_step, evol_zero_step] at hf
        exact hf
      · have hpeq : p = 2 * M - 1 := by omega
        subst hpeq
        rw [evol_altZ_left_shield M x hx t (2 * M - 1 - 1) (by omega),
            evol_altZ_left_shield M x hx t (2 * M - 1) (by omega)]
        have hev : altZ (2 * M - 1 - 1) = false := by
          have hsub : 2 * M - 1 - 1 = 2 * (M - 1) := by omega
          rw [hsub]; exact altZ_even (M - 1)
        rw [hev, altZ_odd_sub M, Bool.true_or]; rfl

/-- Packs five booleans `(b0, b1, b2, b3, b4)` into a 5-bit natural number `< 32`. -/
def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0)

theorem pack5_lt : forall b0 b1 b2 b3 b4 : Bool, pack5 b0 b1 b2 b3 b4 < 32 := by decide

private theorem pack5_bits : forall b0 b1 b2 b3 b4 : Bool,
    (pack5 b0 b1 b2 b3 b4).testBit 0 = b0 ∧ (pack5 b0 b1 b2 b3 b4).testBit 1 = b1 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 2 = b2 ∧ (pack5 b0 b1 b2 b3 b4).testBit 3 = b3 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 4 = b4 := by decide

/-- One-step Rule 30 transition of a 5-cell frontier shielded by `true` at `-1` and driven by `z` at `+5`. -/
def fiveShieldStep (m : Nat) (z : Bool) : Nat :=
  let b0 := m.testBit 0; let b1 := m.testBit 1; let b2 := m.testBit 2
  let b3 := m.testBit 3; let b4 := m.testBit 4
  pack5 (xor true (b0 || b1)) (xor b0 (b1 || b2)) (xor b1 (b2 || b3))
        (xor b2 (b3 || b4)) (xor b3 (b4 || z))

theorem fiveShieldStep_lt (m : Nat) (z : Bool) : fiveShieldStep m z < 32 := pack5_lt _ _ _ _ _

/-- Checks whether the leading 2-cell pair `(b0, b1)` has reached the crystal state `(false, true)`. -/
def isPairHealed (m : Nat) : Bool := (!m.testBit 0) && m.testBit 1

/-- Iterates `fiveShieldStep` along an arbitrary boundary bit sequence `zs : Nat -> Bool`. -/
def runFive : Nat -> (Nat -> Bool) -> Nat -> Nat
  | 0, _, m => m
  | t + 1, zs, m => runFive t (fun i => zs (i + 1)) (fiveShieldStep m (zs 0))

/-- Exact reachability predicate testing if an adversarial stream can avoid `isPairHealed` for `k` steps. -/
def canAvoid : Nat -> Fin 32 -> Bool
  | 0, m => !isPairHealed m.val
  | k + 1, m =>
      (!isPairHealed m.val) &&
      (canAvoid k ⟨fiveShieldStep m.val false, fiveShieldStep_lt m.val false⟩ ||
       canAvoid k ⟨fiveShieldStep m.val true, fiveShieldStep_lt m.val true⟩)

private theorem canAvoid_nine_false : forall m : Fin 32, canAvoid 9 m = false := by decide

private theorem canAvoid_sound : forall (k : Nat) (m : Fin 32) (zs : Nat -> Bool),
    canAvoid k m = false -> exists s, s ≤ k ∧ isPairHealed (runFive s zs m.val) = true
  | 0, m, _, h => by cases hp : isPairHealed m.val <;> simp_all [canAvoid, runFive]
  | k + 1, m, zs, h => by
      simp only [canAvoid] at h
      cases hp : isPairHealed m.val
      · simp only [hp, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
        cases h0 : zs 0
        · obtain ⟨s0, hs0, hok⟩ := canAvoid_sound k ⟨fiveShieldStep m.val false, _⟩ (fun i => zs (i + 1)) h.1
          exact ⟨s0 + 1, Nat.succ_le_succ hs0, by simp only [runFive, h0]; exact hok⟩
        · obtain ⟨s0, hs0, hok⟩ := canAvoid_sound k ⟨fiveShieldStep m.val true, _⟩ (fun i => zs (i + 1)) h.2
          exact ⟨s0 + 1, Nat.succ_le_succ hs0, by simp only [runFive, h0]; exact hok⟩
      · exact ⟨0, Nat.zero_le _, hp⟩

/-- **Five-Cell Shielded DAG Contraction (`five_cell_shielded_dag_contraction`):**
for every initial 5-cell state `(b0, b1, b2, b3, b4)` shielded by `true` on one side and driven by
an **arbitrary** adversarial Boolean sequence `zs : Nat -> Bool` on the other, `runFive` hits
the healed crystal pair `(false, true)` at some step `s <= 9`. -/
theorem five_cell_shielded_dag_contraction (b0 b1 b2 b3 b4 : Bool) (zs : Nat -> Bool) :
    exists s, s ≤ 9 ∧
      (runFive s zs (pack5 b0 b1 b2 b3 b4)).testBit 0 = false ∧
      (runFive s zs (pack5 b0 b1 b2 b3 b4)).testBit 1 = true := by
  let m : Fin 32 := ⟨pack5 b0 b1 b2 b3 b4, pack5_lt b0 b1 b2 b3 b4⟩
  obtain ⟨s, hs, hh⟩ := canAvoid_sound 9 m zs (canAvoid_nine_false m)
  refine ⟨s, hs, ?_, ?_⟩
  · cases h0 : (runFive s zs m.val).testBit 0 <;> simp_all [isPairHealed, m]
  · cases h1 : (runFive s zs m.val).testBit 1 <;> simp_all [isPairHealed, m]

private def packEvol5 (x : Int -> Bool) (M : Int) (t : Nat) : Nat :=
  pack5 (evol x t (2 * M)) (evol x t (2 * M + 1)) (evol x t (2 * M + 2))
        (evol x t (2 * M + 3)) (evol x t (2 * M + 4))

private theorem runFive_eq_packEvol5 (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall (s t0 : Nat),
      runFive s (fun i => evol x (t0 + i) (2 * M + 5)) (packEvol5 x M t0) = packEvol5 x M (t0 + s)
  | 0, t0 => by simp [runFive]
  | s + 1, t0 => by
      simp only [runFive, Nat.add_zero]
      have hstep : fiveShieldStep (packEvol5 x M t0) (evol x t0 (2 * M + 5)) = packEvol5 x M (t0 + 1) := by
        unfold fiveShieldStep packEvol5
        have hb := pack5_bits (evol x t0 (2 * M)) (evol x t0 (2 * M + 1))
          (evol x t0 (2 * M + 2)) (evol x t0 (2 * M + 3)) (evol x t0 (2 * M + 4))
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
        have hsh : evol x t0 (2 * M - 1) = true :=
          (evol_altZ_left_shield M x hx t0 (2 * M - 1) (by omega)).trans (altZ_odd_sub M)
        have e0 : evol x (t0 + 1) (2 * M) = xor true (evol x t0 (2 * M) || evol x t0 (2 * M + 1)) := by
          rw [evol_succ_step, rule_eq_xor_or, hsh]
        have e1 : evol x (t0 + 1) (2 * M + 1) = xor (evol x t0 (2 * M)) (evol x t0 (2 * M + 1) || evol x t0 (2 * M + 2)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 1 - 1 = 2 * M by omega, show 2 * M + 1 + 1 = 2 * M + 2 by omega]
        have e2 : evol x (t0 + 1) (2 * M + 2) = xor (evol x t0 (2 * M + 1)) (evol x t0 (2 * M + 2) || evol x t0 (2 * M + 3)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 2 - 1 = 2 * M + 1 by omega, show 2 * M + 2 + 1 = 2 * M + 3 by omega]
        have e3 : evol x (t0 + 1) (2 * M + 3) = xor (evol x t0 (2 * M + 2)) (evol x t0 (2 * M + 3) || evol x t0 (2 * M + 4)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 3 - 1 = 2 * M + 2 by omega, show 2 * M + 3 + 1 = 2 * M + 4 by omega]
        have e4 : evol x (t0 + 1) (2 * M + 4) = xor (evol x t0 (2 * M + 3)) (evol x t0 (2 * M + 4) || evol x t0 (2 * M + 5)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 4 - 1 = 2 * M + 3 by omega, show 2 * M + 4 + 1 = 2 * M + 5 by omega]
        rw [e0, e1, e2, e3, e4]
      rw [hstep]
      have hsh_fn : (fun i => evol x (t0 + (i + 1)) (2 * M + 5)) =
          (fun i => evol x (t0 + 1 + i) (2 * M + 5)) := by funext i; congr 1; omega
      rw [hsh_fn, runFive_eq_packEvol5 M x hx s (t0 + 1)]
      exact congrArg (packEvol5 x M) (by omega)

private theorem evol_altZ_advance_one (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall t : Nat, 9 ≤ t -> forall p : Int, p < 2 * (M + 1) -> evol x t p = altZ p := by
  obtain ⟨s, hs9, hb0, hb1⟩ := five_cell_shielded_dag_contraction
    (evol x 0 (2 * M)) (evol x 0 (2 * M + 1)) (evol x 0 (2 * M + 2))
    (evol x 0 (2 * M + 3)) (evol x 0 (2 * M + 4)) (fun i => evol x (0 + i) (2 * M + 5))
  have hpack := runFive_eq_packEvol5 M x hx s 0
  unfold packEvol5 at hpack; rw [hpack, Nat.zero_add] at hb0 hb1
  have hbits := pack5_bits (evol x s (2 * M)) (evol x s (2 * M + 1))
    (evol x s (2 * M + 2)) (evol x s (2 * M + 3)) (evol x s (2 * M + 4))
  rw [hbits.1] at hb0; rw [hbits.2.1] at hb1
  have hxs : forall p : Int, p < 2 * (M + 1) -> evol x s p = altZ p := by
    intro p hp
    by_cases hpM : p < 2 * M
    · exact evol_altZ_left_shield M x hx s p hpM
    · have hc : p = 2 * M ∨ p = 2 * M + 1 := by omega
      rcases hc with rfl | rfl
      · exact hb0.trans (altZ_even M).symm
      · exact hb1.trans (altZ_odd M).symm
  intro t ht9 p hp
  have ht_eq : t = s + (t - s) := by omega
  rw [ht_eq, ← evol_semiflow s (t - s) x p]
  exact evol_altZ_left_shield (M + 1) (fun q => evol x s q) hxs (t - s) p hp

/-- **Two-Sided Alternating Crystal Shield and Speed-`2/9` Invasion Law (`evol_altZ_shield_and_two_ninths_invasion`):**
1. `altZ` is an exact stationary fixed point of `evol`;
2. If `x : Int -> Bool` agrees with `altZ` on `p < 2*M` (and is **completely arbitrary** on `p >= 2*M`),
   then for every `r : Nat`, every `t >= 9 * r`, and every `p < 2 * M + 2 * r`, `evol x t p = altZ p`. -/
theorem evol_altZ_shield_and_two_ninths_invasion :
    (forall (t : Nat) (p : Int), evol altZ t p = altZ p) ∧
    (forall (M : Int) (x : Int -> Bool), (forall p : Int, p < 2 * M -> x p = altZ p) ->
      forall (r : Nat) (t : Nat), 9 * r ≤ t ->
        forall p : Int, p < 2 * M + 2 * (r : Int) -> evol x t p = altZ p) := by
  refine ⟨evol_altZ_fixed, ?_⟩
  intro M x hx r
  induction r generalizing M x with
  | zero =>
      intro t _ p hp; simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero] at hp
      exact evol_altZ_left_shield M x hx t p hp
  | succ r ih =>
      intro t ht p hp
      have hx9 := evol_altZ_advance_one M x hx 9 (Nat.le_refl 9)
      have ht_split : t = 9 + (t - 9) := by omega
      rw [ht_split, ← evol_semiflow 9 (t - 9) x p]
      exact ih (M + 1) (fun q => evol x 9 q) hx9 (t - 9) (by omega) p (by omega)
end Rule30Submission.Rule30MultiStrainHealing

/- Rule30InverseSpatialPeriod (Lowry), kit 89a5cce, lines ((25, 166),). -/
namespace Rule30Submission.Rule30InverseSpatialPeriod

open Rule30Jen Rule30Realization

abbrev Row := Int → Bool

def Period (x : Row) (p : Nat) : Prop := ∀ j, x (j + p) = x j
def WhiteCofinal (y : Row) : Prop := ∀ b : Int, ∃ j, b ≤ j ∧ y j = false
def Nonconstant (y : Row) : Prop := ∃ i j, y i ≠ y j

private theorem recover (x : Row) (j : Int) :
    x (j-1) = xor (evol x 1 j) (x j || x (j+1)) :=
  rule_left _ _ _

private theorem agree_left {x z : Row} {lo k : Int}
    (h : ∀ i, lo<i → i≤k → evol x 1 i = evol z 1 i)
    (h0 : x k = z k) (h1 : x (k+1) = z (k+1)) :
    ∀ j, lo≤j → j ≤ k+1 → x j = z j := by
  have H : ∀ n : Nat, lo≤k-n → x (k-n) = z (k-n) ∧ x (k-n+1) = z (k-n+1) := by
    intro n
    induction n with
    | zero => intro _; simpa using And.intro h0 h1
    | succ n ih =>
      intro hl
      obtain ⟨he,he'⟩ := ih (by omega)
      have hh := recover x (k-n)
      rw [h _ (by omega) (by omega), he, he', ← recover z] at hh
      rw [show k-((n+1:Nat):Int) = k-n-1 by omega,
          show k-(n:Int)-1+1=k-n by omega]
      exact ⟨hh, he⟩
  intro j hl hj
  by_cases htop : j=k+1
  · simpa [htop] using h1
  · have hj' : k - ((k-j).toNat : Int) = j := by omega
    simpa only [hj'] using (H (k-j).toNat (by omega)).1

private theorem compress (a b c d : Bool) (h : rule b c d = false) :
    a = xor (rule a b c) b := by
  revert a b c d
  decide

private theorem white_window {x z : Row} {lo j : Int} (hl : lo<j-1)
    (h : ∀ i, lo<i → i≤j → evol x 1 i = evol z 1 i)
    (hw : evol x 1 j = false) (hb : x (j-1) = z (j-1)) :
    ∀ i, lo≤i → i ≤ j-1 → x i = z i := by
  have pair (v : Row) (hv : evol v 1 j = false) :
      v (j-2) = xor (evol v 1 (j-1)) (v (j-1)) := by
    simp only [evol, show j-1-1=j-2 by omega, show j-1+1=j by omega]
    exact compress _ _ _ _ hv
  have hz : evol z 1 j = false := (h j (by omega) (by omega)).symm.trans hw
  have hx := pair x hw
  rw [h _ (by omega) (by omega),hb,← pair z hz] at hx
  have hk : j-2+1=j-1 := by omega
  simpa only [hk] using agree_left (lo:=lo) (fun i hi hu => h i hi (by omega)) hx (hk.symm ▸ hb)

/-- A white image cell and one predecessor bit determine the entire ray to its left. -/
theorem white_determines_left {x z : Row} (h : evol x 1 = evol z 1) {j : Int}
    (hw : evol x 1 j = false) (hb : x (j-1) = z (j-1)) :
    ∀ i, i ≤ j-1 → x i = z i := by
  intro i hi
  exact white_window (lo:=i-1) (by omega) (fun k _ _ => congrFun h k) hw hb i (by omega) hi

/-- On an image with cofinally many white cells at most two distinct
whole-line predecessors are possible. -/
theorem two_predecessors {x y z : Row} (hw : WhiteCofinal (evol x 1))
    (hxy : evol x 1 = evol y 1) (hxz : evol x 1 = evol z 1) :
    x = y ∨ x = z ∨ y = z := by
  classical
  by_cases h₁ : x=y
  · exact Or.inl h₁
  by_cases h₂ : x=z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : y=z
  · exact Or.inr (Or.inr h₃)
  have witness {a b : Row} (hab : a ≠ b) : ∃ i, a i ≠ b i := by
    exact Classical.byContradiction fun hn => hab (funext fun i =>
      Classical.byContradiction fun hi => hn ⟨i,hi⟩)
  obtain ⟨a,ha⟩ := witness h₁
  obtain ⟨b,hb⟩ := witness h₂
  obtain ⟨c,hc⟩ := witness h₃
  obtain ⟨j,hj,hj0⟩ := hw (max a (max b c)+1)
  have pigeon (v w u : Bool) : v=w ∨ v=u ∨ w=u := by
    cases v <;> cases w <;> cases u <;> decide
  rcases pigeon (x (j-1)) (y (j-1)) (z (j-1)) with e | e | e
  · exact False.elim (ha (white_determines_left hxy hj0 e a (by omega)))
  · exact False.elim (hb (white_determines_left hxz hj0 e b (by omega)))
  · exact False.elim (hc (white_determines_left (hxy.symm.trans hxz) (hxy ▸ hj0) e c (by omega)))

theorem frequent_of_period {y : Row} {p : Nat} (hp : 0<p) (hy : Period y p)
    {a : Int} {bit : Bool} (ha : y a=bit) : ∀ b : Int, ∃ j, b≤j ∧ y j=bit := by
  intro b
  have H : ∀ n : Nat, y (a+(n*p:Nat))=bit := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      simpa [Nat.succ_mul, Int.add_assoc] using (hy (a+(n*p:Nat))).trans ih
  let n := (b-a).toNat
  have hn : n ≤ n*p := by simpa using Nat.mul_le_mul_left n hp
  have hb : b-a ≤ (n:Int) := by dsimp [n]; omega
  exact ⟨a+((n*p:Nat):Int),by omega,H n⟩

theorem translated (x : Row) (d j : Int) :
    evol (fun i => x (i+d)) 1 j = evol x 1 (j+d) := by
  simp only [evol, show j-1+d=j+d-1 by omega, show j+1+d=j+d+1 by omega]

private theorem carry {x : Row} {a j d : Int} (hl : a<j-1)
    (rep : ∀ k, a<k → k≤j → evol x 1 (k+d)=evol x 1 k)
    (white : evol x 1 j=false) (seed : x (j-1)=x (j+d-1)) :
    ∀ i, a≤i → i<j → x i=x (i+d) := by
  have r := white_window (x:=x) (z:=fun k => x (k+d)) hl
    (fun k hk ht => (rep k hk ht).symm.trans (translated x d k).symm) white
    (by simpa only [show j-1+d=j+d-1 by omega] using seed)
  exact fun i hi hu => r i hi (by omega)

/-- Finite-window version on any physical row. The image repeats at shift
`p` on the indicated interval, with a white marker at `r`. Its predecessor
repeats at shift `2*p` throughout the interior down to the left endpoint
`a`. No agreement outside the given output window is used. -/
theorem period_predecessor_window {x : Row} {a r : Int} {p : Nat} (hp : 0<p)
    (rep : ∀ k, a<k → k≤r+p → evol x 1 (k+p)=evol x 1 k)
    (white : evol x 1 r=false) :
    ∀ i, a≤i → i+p<r → x (i+2*(p:Int))=x i := by
  intro i hi hu
  let A := x (r-1)
  let B := x (r+p-1)
  let C := x (r+2*(p:Int)-1)
  have tri (v w u : Bool) : v=w ∨ v=u ∨ w=u := by cases v <;> cases w <;> cases u <;> decide
  rcases tri A B C with hab|hac|hbc
  · have H := carry (a:=a) (j:=r) (d:=p) (by omega) (fun k h g => rep k h (by omega)) white hab
    have v := (H i hi (by omega)).trans (H (i+p) (by omega) hu)
    simpa only [show i+p+p=i+2*(p:Int) by omega] using v.symm
  · apply Eq.symm
    apply carry (a:=a) (j:=r) (d:=2*(p:Int)) (by omega) _ white hac i hi (by omega)
    intro k hk hg
    rw [show k+2*(p:Int)=k+p+p by omega, rep (k+p) (by omega) (by omega), rep k hk (by omega)]
  · have hw := (rep r (by omega) (by omega)).trans white
    have H := carry (a:=a) (j:=r+p) (d:=p) (by omega) rep hw
      (by simpa only [show r+p+p=r+2*(p:Int) by omega] using hbc)
    have v := (H i hi (by omega)).trans (H (i+p) (by omega) (by omega))
    simpa only [show i+p+p=i+2*(p:Int) by omega] using v.symm

end Rule30Submission.Rule30InverseSpatialPeriod

/- Rule30PeriodicPreimageDepth (Molina), kit 89a5cce, lines ((14, 133),). -/
namespace Rule30Submission.Rule30PeriodicPreimageDepth
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30ZeroBoundaryBarriers Rule30LightCone

theorem shift_nat {f : Int→Bool} {lo : Int} {p : Nat}
    (period : ∀ q,lo≤q → f (q+p)=f q) (n : Nat) (q : Int) (fit : lo≤q) :
    f (q+(n*p:Nat))=f q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,period _ (by omega),ih]

theorem shift_int {f : Int→Bool} {p : Nat} (period : ∀ q,f (q+p)=f q)
    (m q : Int) : f (q+m*p)=f q := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,←Int.natCast_mul]
    exact shift_nat (lo:=q) (fun r _=>period r) n q (by omega)
  | negSucc n =>
    let r := q+(Int.negSucc n)*p
    have h := shift_nat (lo:=r) (fun a _=>period a) (n+1) r (by omega)
    have stop : r+((n+1)*p:Nat)=q := by
      simp only [r,Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.negSucc_eq]
      rw [Int.neg_mul]
      omega
    rw [stop] at h
    exact h.symm

theorem modulo_read {f : Int→Bool} {p : Nat} (period : ∀ q,f (q+p)=f q)
    (q : Int) : f q=f (q%(p:Int)) := by
  have h := shift_int period (q/(p:Int)) (q%(p:Int))
  rw [Int.emod_add_ediv_mul] at h
  exact h

def snapshot (x : Int→Bool) (p t : Nat) : List Bool :=
  (List.range p).map fun j : Nat=>evol x t j

theorem snapshot_same {x : Int→Bool} {p : Nat} (pos : 0<p)
    (period : ∀ q,x (q+p)=x q) {s t : Nat}
    (equal : snapshot x p s=snapshot x p t) :
    evol x s=evol x t := by
  funext q
  have shift (m : Nat) (r : Int) : evol x m (r+p)=evol x m r :=
    evol_shift_all period m r
  rw [modulo_read (shift s),modulo_read (shift t)]
  let k := (q%(p:Int)).toNat
  have kCast : (k:Int)=q%(p:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have lt : k<p := by
    have h := Int.emod_lt_of_pos q (show 0<(p:Int) by omega)
    omega
  have h := congrArg (fun w=>w.getD k false) equal
  simpa only [snapshot,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range lt,Option.map_some,Option.getD_some,kCast] using h

theorem whites_forever : ∀ t q,evol (fun _ : Int=>false) t q=false
  | 0, _ => rfl
  | t+1, q => by
    change rule (evol (fun _=>false) t (q-1)) (evol (fun _=>false) t q)
      (evol (fun _=>false) t (q+1))=false
    rw [whites_forever t (q-1),whites_forever t q,whites_forever t (q+1)]
    rfl

theorem black_then_white {x : Int→Bool} {d : Nat}
    (black : ∀ q,evol x d q=true) (l : Nat) (pos : 0<l) (q : Int) :
    evol x (d+l) q=false := by
  have one : (evol x (d+1))=fun _=>false := by
    funext r
    change rule (evol x d (r-1)) (evol x d r) (evol x d (r+1))=false
    rw [black,black,black]
    rfl
  rw [show d+l=(d+1)+(l-1) by omega,←evol_restart,one]
  exact whites_forever (l-1) q

/-- A black image is followed by the white fixed point. Hence its entire
prehistory and the next white row are distinct in the spatial period. -/
theorem depth_cap_global {x : Int→Bool} {p d : Nat} (pos : 0<p)
    (period : ∀ q,x (q+p)=x q) (black : ∀ q,evol x d q=true) : d+2≤2^p := by
  have inj : ∀ s ∈ List.range (d+2), ∀ t ∈ List.range (d+2),
      snapshot x p s=snapshot x p t → s=t := by
    have no_repeat {s t : Nat} (lt : s<t) (fit : t<d+2)
        (equal : snapshot x p s=snapshot x p t) : False := by
      have rows := snapshot_same pos period equal
      have future := congrArg (fun z=>evol z (d-s) 0) rows
      change evol (evol x s) (d-s) 0=evol (evol x t) (d-s) 0 at future
      rw [evol_restart,evol_restart,show s+(d-s)=d by omega,
        show t+(d-s)=d+(t-s) by omega,black,black_then_white black _ (by omega)] at future
      contradiction
    intro s hs t ht equal
    rcases Nat.lt_trichotomy s t with lt|e|gt
    · exact (no_repeat lt (List.mem_range.mp ht) equal).elim
    · exact e
    · exact (no_repeat gt (List.mem_range.mp hs) equal.symm).elim
  have distinct := nodup_map_of_inj (snapshot x p) List.nodup_range inj
  have bound := length_le_of_subset (l₂:=allLists p) distinct (by
    intro a hit
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
    have h := mem_allLists (snapshot x p t)
    simpa [snapshot] using h)
  simpa [length_allLists] using bound

def wrap (x : Int→Bool) (a : Int) (p : Nat) (q : Int) : Bool :=
  x (a+(q-a)%(p:Int))

theorem wrap_period (x : Int→Bool) (a : Int) (p : Nat) (q : Int) :
    wrap x a p (q+p)=wrap x a p q := by
  simp [wrap,show q+(p:Int)-a=q-a+p by omega]

theorem wrap_agrees {x : Int→Bool} {a : Int} {p : Nat} (pos : 0<p)
    (period : ∀ q,a≤q → x (q+p)=x q) (q : Int) (fit : a≤q) :
    wrap x a p q=x q := by
  let m := ((q-a)/(p:Int)).toNat
  have nonneg := Int.ediv_nonneg (show 0≤q-a by omega) (show 0≤(p:Int) by omega)
  have hk : (m:Int)=(q-a)/(p:Int) := Int.toNat_of_nonneg nonneg
  have hq : a+(q-a)%(p:Int)+(m*p:Nat)=q := by
    rw [Int.natCast_mul,hk,Int.add_assoc,Int.emod_add_ediv_mul]
    omega
  have same := shift_nat period m (a+(q-a)%(p:Int))
    (by have := Int.emod_nonneg (q-a) (show (p:Int)≠0 by omega); omega)
  rw [hq] at same
  exact same.symm
end Rule30Submission.Rule30PeriodicPreimageDepth

/- Rule30PeriodicRightPreimage (Molina), kit 89a5cce, lines ((339, 345),). -/
namespace Rule30Submission.Rule30PeriodicRightPreimage
open Rule30Jen Rule30Realization
theorem black_to_white : ∀ d q,evol (fun _ : Int=>true) (d+1) q=false
  | 0, _ => rfl
  | d+1, q => by
    change rule (evol (fun _=>true) (d+1) (q-1))
      (evol (fun _=>true) (d+1) q) (evol (fun _=>true) (d+1) (q+1))=false
    rw [black_to_white d (q-1),black_to_white d q,black_to_white d (q+1)]
    rfl
end Rule30Submission.Rule30PeriodicRightPreimage

/- Rule30VacuumGapAncestry (bair82), kit 89a5cce, lines ((24, 127), (175, 295)). -/
namespace Rule30Submission.Rule30VacuumGapAncestry

open Rule30Realization (evol rule_left)
open Rule30Jen (cell rule)

def Uniform (x : Int → Bool) (l r : Int) (b : Bool) : Prop :=
  ∀ j, l ≤ j → j ≤ r → x j = b

def PeriodOn (x : Int → Bool) (l r : Int) (p : Nat) : Prop :=
  ∀ j, l ≤ j → j + (p : Int) ≤ r → x (j + (p : Int)) = x j

private theorem white_inverse (x : Int → Bool) (j : Int) (out : evol x 1 j = false) :
    x (j-1) = (x j || x (j+1)) := by
  have inv : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) := rule_left _ _ _
  rw [out] at inv
  simpa using inv

/-- The white branch is selected exactly when both eastern anchor cells
are white. In the other branch all (r-l+1) inferred cells are black. -/
theorem white_predecessor (x : Int → Bool) (l r : Int) (fit : l ≤ r)
    (out : Uniform (evol x 1) l r false) :
    if x r || x (r+1) then Uniform x (l-1) (r-1) true
    else Uniform x (l-1) (r+1) false := by
  by_cases anchors : x r || x (r+1)
  · rw [ite_eq_left anchors]
    have first : x (r-1) = true := (white_inverse x r (out r fit (by omega))).trans anchors
    have extend (k : Nat) (inside : l-1 ≤ r-1-(k:Int)) : x (r-1-(k:Int)) = true := by
      induction k with
      | zero => simpa using first
      | succ k ih =>
        rw [show r-1-((k+1:Nat):Int) = r-1-(k:Int)-1 by omega,
          white_inverse x _ (out _ (by omega) (by omega)), ih (by omega)]
        rfl
    intro j low high
    simpa only [show r-1-((r-1-j).toNat:Int) = j by omega]
      using extend (r-1-j).toNat (by omega)
  · rw [ite_eq_right anchors]
    have none : x r = false ∧ x (r+1) = false := by
      cases h₀ : x r <;> cases h₁ : x (r+1) <;> simp_all
    have extend (k : Nat) (inside : l-1 ≤ r-(k:Int)) :
        x (r-(k:Int)) = false ∧ x (r-(k:Int)+1) = false := by
      induction k with
      | zero => simpa using none
      | succ k ih =>
        have prev := ih (by omega)
        rw [show r-((k+1:Nat):Int) = r-(k:Int)-1 by omega,
          show r-(k:Int)-1+1 = r-(k:Int) by omega,
          white_inverse x _ (out _ (by omega) (by omega)), prev.1, prev.2]
        exact ⟨rfl,rfl⟩
    intro j low high
    by_cases edge : j = r+1
    · simpa only [edge] using none.2
    · simpa only [show r-((r-j).toNat:Int) = j by omega]
        using (extend (r-j).toNat (by omega)).1

private theorem white_extend (x : Int → Bool) {l r : Int} (wide : l < r)
    (now : Uniform x l r false) (next : Uniform (evol x 1) l r false) :
    Uniform x (l-1) (r+1) false := by
  have onLeft : x (l-1) = false := by
    rw [white_inverse x l (next l (by omega) (by omega)),
      now l (by omega) (by omega), now (l+1) (by omega) (by omega)]
    rfl
  have onRight := next r (by omega) (by omega)
  change rule (x (r-1)) (x r) (x (r+1)) = false at onRight
  rw [now (r-1) (by omega) (by omega), now r (by omega) (by omega)] at onRight
  have onRight : x (r+1) = false := by cases h : x (r+1) <;> simp_all [rule]
  intro j lo hi
  by_cases west : j = l-1
  · simpa only [west] using onLeft
  by_cases east : j = r+1
  · simpa only [east] using onRight
  exact now j (by omega) (by omega)

/-- A vertical run of `00` determines a spatial vacuum at its start.
Each additional tick buys one cell on either side of the observed pair. -/
theorem white_pair_run_forces_gap (x : Int → Bool) (i : Int) (a k : Nat)
    (quiet : ∀ s, s ≤ k → Uniform (evol x (a+s)) i (i+1) false) :
    Uniform (evol x a) (i-(k:Int)) (i+1+(k:Int)) false := by
  induction k generalizing a with
  | zero => simpa using quiet 0 (by omega)
  | succ k ih =>
    have now := ih a (fun s hs => quiet s (by omega))
    have next := ih (a+1) (fun s hs => by
      rw [show a+1+s=a+(s+1) by omega]
      exact quiet (s+1) (by omega))
    rw [← show evol (evol x a) 1 = evol x (a+1) from
      funext (Rule30ZeroBoundaryBarriers.evol_restart x a 1)] at next
    have wider := white_extend (evol x a) (by omega) now next
    simpa only [Int.natCast_succ,
      show i-((k:Int)+1)=i-(k:Int)-1 by omega, Int.add_assoc] using wider

/-- If the `00` episode starts at age `a+1`, its black slab is at age
`a` itself. The white inverse branch would extend the episode to age `a`. -/
theorem white_pair_episode_has_black_slab (x : Int → Bool) (i : Int) (a k : Nat)
    (starts : ¬ Uniform (evol x a) i (i+1) false)
    (quiet : ∀ s, s ≤ k → Uniform (evol x (a+1+s)) i (i+1) false) :
    Uniform (evol x a) (i-(k:Int)-1) (i+(k:Int)) true := by
  have out := white_pair_run_forces_gap x i (a+1) k quiet
  rw [← show evol (evol x a) 1 = evol x (a+1) from
    funext (Rule30ZeroBoundaryBarriers.evol_restart x a 1)] at out
  have prev := white_predecessor (evol x a) _ _ (by omega) out
  split at prev
  · simpa only [show i+1+(k:Int)-1=i+(k:Int) by omega] using prev
  · exact (starts (fun j lo hi => prev j (by omega) (by omega))).elim
private theorem black_inverse (x : Int → Bool) (j : Int) (out : evol x 1 j = true) :
    x (j-1) = !(x j || x (j+1)) := by
  have inv : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) := rule_left _ _ _
  rw [out] at inv
  cases h : x j || x (j+1) <;> simpa [h] using inv

/-- Three consecutive black outputs force a period-three equality in the
predecessor, including at the west endpoint of the slab. -/
theorem black_predecessor_period_three (x : Int → Bool) {l r : Int}
    (black : Uniform (evol x 1) l r true) : PeriodOn x (l-1) r 3 := by
  intro j lo hi
  have h₀ := black_inverse x (j+1) (black _ (by omega) (by omega))
  have h₁ := black_inverse x (j+2) (black _ (by omega) (by omega))
  have h₂ := black_inverse x (j+3) (black _ (by omega) (by omega))
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega] at h₀
  rw [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at h₁
  rw [show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at h₂
  rw [h₀,h₁,h₂]
  change x (j+3) = _
  cases x (j+3) <;> cases x (j+4) <;> rfl

private theorem period_repeat {x : Int → Bool} {l r : Int} {p : Nat}
    (per : PeriodOn x l r p) {q : Int} (lo : l ≤ q) :
    ∀ n : Nat, q + (p : Int)*(n:Int) ≤ r → x (q + (p : Int)*(n:Int)) = x q := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro fit
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc] at fit ⊢
    have nonneg : 0 ≤ (p:Int)*(n:Int) := Int.mul_nonneg (by omega) (by omega)
    rw [per _ (by omega) fit, ih (by omega)]

/-- On a finite periodic image block, one white marker sufficiently far to
the west ensures a doubled predecessor period. At most `2p` sites are lost
at the east end and the west endpoint moves out by one. -/
theorem period_predecessor_finite (x : Int → Bool) {l r q : Int} {p : Nat} (hp : 0 < p)
    (period : PeriodOn (evol x 1) l r p)
    (lo : l ≤ q) (hi : q ≤ r-2*(p:Int)) (white : evol x 1 q = false) :
    PeriodOn x (l-1) (r-2*(p:Int)) (2*p) := by
  let n : Nat := (r-2*(p:Int)-q).toNat / p
  let marker := q + (p:Int)*(n:Int)
  have rem : (r-2*(p:Int)-q).toNat % p + p*n = (r-2*(p:Int)-q).toNat :=
    Nat.mod_add_div _ _
  have small : (r-2*(p:Int)-q).toNat % p < p := Nat.mod_lt _ hp
  have rem' := congrArg (fun z : Nat => (z:Int)) rem
  simp only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (by omega :
    0 ≤ r-2*(p:Int)-q)] at rem'
  have east : marker ≤ r-2*(p:Int) := by dsimp [marker]; omega
  have inner : r-3*(p:Int) < marker := by dsimp [marker]; omega
  have found : evol x 1 marker = false :=
    (period_repeat period lo n (by dsimp [marker] at east; omega)).trans white
  intro j left right
  exact Rule30InverseSpatialPeriod.period_predecessor_window (a := l-1) (r := marker) hp
    (fun k a b => period k (by omega) (by omega)) found j left (by omega)

/-- A finite solid black slab has a periodic ancestor at depth `k+1` with
period dividing `3·2^k`. The west endpoint expands each tick. The total
east-end loss is `2·(3·2^k)-6` once the stated length condition holds.
The cone around the slab's first cell guarantees a white marker at every
positive ancestor depth. -/
theorem black_slab_periodic_ancestry (x : Int → Bool) (t : Nat) (l r : Int)
    (black : Uniform (evol x t) l r true) :
    ∀ k : Nat, k+1 ≤ t → l+(k+1:Nat)+2*(3*2^k:Nat)-6 ≤ r →
      PeriodOn (evol x (t-(k+1))) (l-(k+1:Nat)) (r-2*(3*2^k:Nat)+6) (3*2^k) := by
  intro k
  induction k with
  | zero =>
    intro time len
    have out : Uniform (evol (evol x (t-1)) 1) l r true := by
      intro q lo hi
      change evol x (t-1+1) q = true
      rw [show t-1+1=t by omega]
      exact black q lo hi
    have per := black_predecessor_period_three _ out
    intro q lo hi
    exact per q lo (by omega)
  | succ k ih =>
    intro time len
    have powPos := Nat.two_pow_pos k
    let p : Nat := 3*2^k
    let endOld : Int := r-2*(p:Int)+6
    let startOld : Int := l-(k+1:Nat)
    let old := evol x (t-(k+1))
    have double : 3*2^(k+1) = 2*p := by dsimp [p]; rw [Nat.pow_succ]; omega
    rw [double, Int.natCast_mul] at len ⊢
    have fit : l+(k+1:Nat) ≤ endOld-2*(p:Int) := by dsimp [endOld]; omega
    have per : PeriodOn old startOld endOld p :=
      ih (by omega) (by dsimp [endOld] at fit; omega)
    obtain ⟨q, hq₁, hq₂, white⟩ :
        ∃ q, startOld ≤ q ∧ q ≤ l+(k+1:Nat) ∧ old q = false := by
      apply Classical.byContradiction
      intro no
      have allBlack : Uniform old startOld (l+(k+1:Nat)) true := by
        intro q hq₁ hq₂
        cases h : old q with
        | true => rfl
        | false => exact (no ⟨q, hq₁, hq₂, h⟩).elim
      have image := Rule30LightCone.evol_window (x := fun _ => true) (x' := old)
        (t := k+1) (p := l) (fun q lo hi => allBlack q lo hi)
      have reopen : evol old (k+1) l = true := by
        rw [show evol old (k+1) l = evol x t l by
          unfold old
          rw [Rule30ZeroBoundaryBarriers.evol_restart, show t-(k+1)+(k+1)=t by omega]]
        exact black l (by omega) (by dsimp [endOld] at fit; omega)
      rw [reopen, Rule30PeriodicRightPreimage.black_to_white] at image
      contradiction
    let before := evol x (t-((k+1)+1))
    have update : evol before 1 = old := by
      funext j
      change evol x (t-((k+1)+1)+1) j = evol x (t-(k+1)) j
      rw [show t-((k+1)+1)+1=t-(k+1) by omega]
    have lifted : PeriodOn before (startOld-1) (endOld-2*(p:Int)) (2*p) := by
      apply period_predecessor_finite before (by dsimp [p]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos k)) (q := q)
      · rwa [update]
      · exact hq₁
      · omega
      · rwa [update]
    dsimp [before, startOld, endOld] at lifted
    intro j left right
    exact lifted j (by omega) (by omega)
end Rule30Submission.Rule30VacuumGapAncestry

namespace Rule30Submission.Shifts
open Rule30Realization
def shiftConfig (x : Int → Bool) (i : Int) : Int → Bool := fun p => x (p + i)
theorem evol_shiftConfig (x : Int → Bool) (i : Int) :
    ∀ (t : Nat) (p : Int), evol (shiftConfig x i) t p = evol x t (p + i) :=
  fun t p => (Rule30ZeroBoundaryBarriers.evol_shift_all (x:=shiftConfig x i) (x':=x) (d:=i) (fun _ => rfl) t p).symm
end Rule30Submission.Shifts



/-!
# Which initial rows admit a column that settles?

Fix the initial row through any site, and vary all sites to its east.
Either all completions settle at every site with the same checkerboard
phase, exactly one settles and dies on a finite ring, or no completion
has a column that settles. In the first case the deadline is per site.

Slide the cut along a single initial row. The only change possible is
from one success to none. This happens exactly on the rows which acquire
a leftmost black. The discarded completion predicts the exact date, and
the 2t+1 sites ending at the edit give every possible position
at each all-white date t. At a specified site the initial western
half-lines giving first appearance at t+1 number exactly 3 times 4^t.

We use the kit's alternating preimage synchronization, checkerboard
invasion, white pair expansion, periodic right preimages and depth cap.
-/

namespace Rule30Submission.Rule30Settling

open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30AlternatingPreimageSync (alternate black_tail_sync white_tail_sync)
open Shifts (shiftConfig evol_shiftConfig)
open Rule30PeriodicPreimageDepth (modulo_read shift_int depth_cap_global black_then_white)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)
open Rule30VacuumGapAncestry (Uniform white_pair_run_forces_gap white_pair_episode_has_black_slab)

abbrev Row := Rule30InverseSpatialPeriod.Row

def Settles (x : Row) (j : Int) (b : Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → evol x t j = b

def HasConstant (x : Row) : Prop := ∃ j b, Settles x j b

def Agrees (x y : Row) (r : Int) : Prop := ∀ i, i ≤ r → x i = y i

def Striped (x : Row) (k : Int) : Prop :=
  ∃ r, ∀ i, i ≤ r → x i = altZ (i+k)

def Dies (x : Row) : Prop := ∃ T, ∀ i, evol x T i = false

/-- One initial period and a bounded test of that ring. -/
def Ring (x : Row) (p : Nat) : Prop :=
  0 < p ∧ Period x p ∧
    ∀ i : Int, 0 ≤ i → i < p → evol x (2^p-1) i = false

variable {x y : Row} {k r : Int} {p : Nat}

theorem white_from {t : Nat} (a : ∀ i, evol x t i = false) {s : Nat}
    (l : t ≤ s) (j : Int) : evol x s j = false := by
  have g : evol x t = fun _ => false := funext a
  rw [show s=t+(s-t) by omega, ←evol_restart,g]
  exact Rule30PeriodicPreimageDepth.whites_forever _ _

/-- Before first extinction a nonwhite configuration has an all-black date. -/
theorem last_black (h : Dies x) (a : ¬∀ i, x i = false) :
    ∃ t, ∀ i, evol x t i = true := by
  obtain ⟨t,d⟩ := h
  induction t with
  | zero => exact (a d).elim
  | succ t ih =>
    by_cases b : ∀ i, evol x t i = false
    · exact ih b
    obtain ⟨i,e⟩ := Classical.not_forall.mp b
    refine ⟨t,fun j => ?_⟩
    have slab := white_pair_episode_has_black_slab x i t ((i-j).toNat+(j-i).toNat)
      (fun u => e (u i (by omega) (by omega)))
      (fun s _ l _ _ => white_from d (by omega : t+1 ≤ t+1+s) l)
    exact slab _ (by omega) (by omega)

theorem ring_iff (pos : 0<p) (per : Period x p) : Ring x p ↔ Dies x := by
  constructor
  · rintro ⟨_,_,w⟩
    refine ⟨2^p-1,fun i => ?_⟩
    have a : Period (evol x (2^p-1)) p := evol_shift_all per _
    rw [modulo_read a i]
    exact w _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
  intro d
  refine ⟨pos,per,?_⟩
  by_cases a : ∀ i, x i = false
  · exact fun i _ _ => white_from (x:=x) (t:=0) a (by omega) i
  obtain ⟨t,h⟩ := last_black d a
  have cap := depth_cap_global pos per h
  intro i _ _
  rw [show 2^p-1=t+(2^p-1-t) by omega]
  exact black_then_white h _ (by omega) _

/-- The only periods needed for nonconstant extinction are 3 times a power of two. -/
theorem dies_iff (x : Row) :
    Dies x ↔ Ring x 1 ∨ ∃ n, Ring x (3*2^n) := by
  constructor
  · intro d
    by_cases a : ∀ i, x i = false
    · exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (a _).trans (a i).symm)).mpr d)
    obtain ⟨t,h⟩ := last_black d a
    cases t with
    | zero =>
      have b : ∀ i, x i = true := h
      exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (b _).trans (b i).symm)).mpr d)
    | succ n =>
      have per : Period x (3*2^n) := by
        intro i
        let p := 3*2^n
        let l := i-((n+1:Nat):Int)
        let r := i+3*(p:Int)+n
        have g := Rule30VacuumGapAncestry.black_slab_periodic_ancestry x (n+1) l r
          (fun j _ _ => h j) n (by omega) (by unfold l r p; omega) i
          (by unfold l;omega) (by unfold r p;omega)
        rw [Nat.sub_self] at g
        exact g
      exact Or.inr ⟨n,(ring_iff (by have := Nat.two_pow_pos n;omega) per).mpr d⟩
  rintro (h|⟨_,h⟩) <;> exact (ring_iff h.1 h.2.1).mp h

/-- Two spatially periodic rows cannot first separate to the east of a cut. -/
theorem periodic_unique {q : Nat} (a : 0<p) (b : 0<q)
    (px : Period x p) (py : Period y q) (same : Agrees x y r) : x = y := by
  funext i
  let m := ((i-r).toNat : Int)
  have u : i + (-m*q)*p ≤ r := by
    have z : 0 ≤ m := by unfold m;omega
    have v := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (q:Int)) z
    have w := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (p:Int)) (show 0 ≤ m*q by omega)
    rw [Int.neg_mul,Int.neg_mul]
    simp only [Int.mul_one] at v w
    unfold m at *
    omega
  rw [←shift_int px (-m*q) i, same _ u, Int.mul_right_comm (-m), shift_int py]

theorem dies_unique (dx : Dies x) (dy : Dies y) (same : Agrees x y r) : x = y := by
  rcases (dies_iff x).mp dx with a|⟨_,a⟩ <;> rcases (dies_iff y).mp dy with b|⟨_,b⟩ <;>
    exact periodic_unique a.1 b.1 a.2.1 b.2.1 same

/-- A common deadline at each chosen site, uniform over changing the east. -/
theorem uniform_site (x : Row) (k a : Int) (h : ∀ i, i ≤ a → x i = altZ (i+k))
    (j : Int) :
    ∃ T, ∀ y, Agrees x y a → ∀ t, T ≤ t → evol y t j = altZ (j+k) := by
  let m := (a+k+1)/2
  let n := ((j+k)/2+1-m).toNat
  refine ⟨9*n,?_⟩
  intro y hy t lt
  have u (i : Int) (l : i<2*m) : shiftConfig y (-k) i = altZ i := by
    have b : i + -k ≤ a := by unfold m at l;omega
    rw [shiftConfig,←hy _ b,h _ b,show i + -k + k=i by omega]
  have g := evol_altZ_shield_and_two_ninths_invasion.2 m _ u n t lt (j+k)
    (by unfold n; omega)
  rwa [evol_shiftConfig,show j+k+ -k=j by omega] at g

theorem striped_site (h : Striped x k) (j : Int) : Settles x j (altZ (j+k)) := by
  obtain ⟨r,a⟩ := h
  obtain ⟨t,b⟩ := uniform_site x k r a j
  exact ⟨t,b x (fun _ _ => rfl)⟩

private theorem at_zero {b : Bool} (h : Settles x 0 b) :
    Striped x b.toNat ∨ (b = false ∧ Dies x) := by
  obtain ⟨t,a⟩ := h
  have tail (d : Nat) (g : ∀ m : Nat, d ≤ m → x (-(m:Int)) = alternate b m) :
      Striped x b.toNat := by
    refine ⟨-(d:Int),fun i l => ?_⟩
    have v := g (-i).toNat (by omega)
    rw [show -((-i).toNat:Int)=i by omega] at v
    rw [v]
    have o : (-i).toNat%2 = 0 ∨ (-i).toNat%2 = 1 := by omega
    rcases o with u|u <;> cases b <;> simp [alternate,u,altZ] <;> omega
  cases b with
  | true =>
    left
    exact tail (4*t) (fun m l => black_tail_sync x t (m+1) m
      (fun s b _ => a s b) l (by omega))
  | false =>
    by_cases latch : ∃ s, t ≤ s ∧ evol x s 1 = true
    · obtain ⟨s,l,e⟩ := latch
      left
      exact tail (4*s) (fun m b => white_tail_sync x s (m+1) m
        (fun i c _ => a i (by omega)) e b (by omega))
    right
    refine ⟨rfl,t,fun j => ?_⟩
    have gap := white_pair_run_forces_gap x 0 t (j.toNat+(-j).toNat)
    apply gap _ j (by omega) (by omega)
    intro s _ i l r
    rcases (show i=0 ∨ i=1 by omega) with u|u <;> subst i
    · exact a _ (by omega)
    exact Bool.eq_false_iff.mpr (fun z => latch ⟨_,by omega,z⟩)

/-- Eventual constancy from the initial checkerboard phase or a bounded ring test. -/
theorem initial_iff (x : Row) (j : Int) (b : Bool) :
    Settles x j b ↔ (∃ k : Int, Striped x k ∧ altZ (j+k) = b) ∨
      (b = false ∧ (Ring x 1 ∨ ∃ n, Ring x (3*2^n))) := by
  constructor
  · rintro ⟨t,h⟩
    have atj : Settles (shiftConfig x j) 0 b := by
      refine ⟨t,fun s l => ?_⟩
      rw [evol_shiftConfig,Int.zero_add,h s l]
    rcases at_zero atj with ⟨r,v⟩|⟨e,u,d⟩
    · left
      refine ⟨(b.toNat:Int)-j,⟨r+j,fun i l => ?_⟩,?_⟩
      · have f := v (i-j) (by omega)
        rwa [shiftConfig,Int.sub_add_cancel,show i-j+b.toNat=i+(b.toNat-j) by omega] at f
      rw [show j+((b.toNat:Int)-j)=b.toNat by omega]
      cases b <;> decide
    right
    refine ⟨e,(dies_iff x).mp ⟨u,fun i => ?_⟩⟩
    have f := d (i-j)
    rwa [evol_shiftConfig,Int.sub_add_cancel] at f
  rintro (⟨k,h,rfl⟩|⟨rfl,w⟩)
  · exact striped_site h j
  obtain ⟨t,z⟩ := (dies_iff x).mpr w
  exact ⟨t,fun _ l => white_from z l j⟩

theorem has_iff (x : Row) : HasConstant x ↔ (∃ k, Striped x k) ∨ Dies x := by
  constructor
  · rintro ⟨j,b,h⟩
    rcases (initial_iff x j b).mp h with ⟨k,a,_⟩|⟨_,v⟩
    · exact Or.inl ⟨k,a⟩
    exact Or.inr ((dies_iff x).mpr v)
  rintro (⟨k,a⟩|w)
  · exact ⟨0,_,striped_site a 0⟩
  exact ⟨0,false,(initial_iff x _ _).mpr (Or.inr ⟨rfl,(dies_iff x).mp w⟩)⟩

theorem Agrees.striped (a : Agrees x y r) (h : Striped x k) : Striped y k := by
  obtain ⟨s,b⟩ := h
  exact ⟨min r s, fun i l => (a _ (by omega)).symm.trans (b _ (by omega))⟩

theorem striped_not_dies (h : Striped x k) : ¬ Dies x := by
  rintro ⟨t,d⟩
  obtain ⟨s,c⟩ := striped_site h (1-k)
  have w := c (s+t) (by omega)
  rw [white_from d (by omega : t ≤ s+t),show 1-k+k=1 by omega] at w
  contradiction

/-- Any two different eastern continuations, possibly settling different sites
at different times, already certify the checkerboard alternative. -/
theorem two_easts_iff (x : Row) (r : Int) :
    (∃ y z, Agrees x y r ∧ Agrees x z r ∧ y ≠ z ∧ HasConstant y ∧ HasConstant z) ↔
    ∃ k, Striped x k := by
  constructor
  · rintro ⟨y,z,a,b,e,u,v⟩
    rcases (has_iff y).mp u with ⟨k,h⟩|dy
    · exact ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) h⟩
    rcases (has_iff z).mp v with ⟨k,h⟩|dz
    · exact ⟨k,Agrees.striped (x:=z) (r:=r) (fun i l => (b i l).symm) h⟩
    exact (e (dies_unique (r:=r) dy dz (fun i l => (a i l).symm.trans (b i l)))).elim
  rintro ⟨k,h⟩
  let z : Row := fun i => if i=r+1 then !x i else x i
  have b : Agrees x z r := fun i l => by simp [z,show i ≠ r+1 by omega]
  refine ⟨x,z,fun _ _ => rfl,b,?_,⟨0,_,striped_site h 0⟩,⟨0,_,striped_site (b.striped h) 0⟩⟩
  intro e
  have g := congrFun e (r+1)
  simp [z] at g

theorem unique_completion (d : Dies x) (a : Agrees x y r) :
    HasConstant y ↔ y = x := by
  constructor
  · intro h
    rcases (has_iff y).mp h with ⟨k,s⟩|b
    · have f : Striped x k := Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) s
      exact (striped_not_dies f d).elim
    exact (dies_unique d b a).symm
  rintro rfl
  exact (has_iff y).mpr (Or.inr d)

/-- Given the fixed sites through r, there are all, one or no eastern
completions with even one eventually constant column. In the first case
each site has a common deadline over all completions. -/
theorem completions (x : Row) (r : Int) :
    (∃ k, Striped x k ∧ ∀ j : Int, ∃ T, ∀ y, Agrees x y r →
        ∀ t, T ≤ t → evol y t j = altZ (j+k)) ∨
    (∃ y p, Agrees x y r ∧ Ring y p ∧ ∀ z, Agrees x z r → (HasConstant z ↔ z=y)) ∨
    (∀ y, Agrees x y r → ¬HasConstant y) := by
  by_cases s : ∃ k, Striped x k
  · obtain ⟨k,a,g⟩ := s
    left
    refine ⟨k,⟨a,g⟩,fun j => ?_⟩
    obtain ⟨T,l⟩ := uniform_site x k (min a r) (fun i e => g i (by omega)) j
    exact ⟨T,fun y b => l y (fun i e => b i (by omega))⟩
  right
  by_cases w : ∃ y, Agrees x y r ∧ Dies y
  · obtain ⟨y,b,d⟩ := w
    have rr : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,h⟩ := rr
    exact Or.inl ⟨y,p,b,h,fun z c =>
      unique_completion (r:=r) d (fun i l => (b i l).symm.trans (c i l))⟩
  right
  intro y a h
  rcases (has_iff y).mp h with ⟨k,v⟩|u
  · exact s ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) v⟩
  exact w ⟨y,a,u⟩

end Rule30Submission.Rule30Settling

/-!
# When does a row acquire a white western half-line?
Use the black slab ancestry bound on successively longer intervals. This
also extends Jen's leftmost-black conclusion to perturbations of any
spatially periodic row in the basin of the white row.
-/
namespace Rule30Submission.Rule30Settling

open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor black_slab_periodic_ancestry)
open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (wrap wrap_agrees wrap_period)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30Jen (EventuallyPeriodic)

variable {x y : Row} {r : Int} {t p : Nat}

def Left (x : Row) (t : Nat) (b : Bool) := ∃ r : Int, ∀ i, i ≤ r → evol x t i = b

/-- Repeat the p-bit block ending at the cut. -/
def repeatWest (x : Row) (r : Int) (p : Nat) (i : Int) : Bool :=
  wrap (fun j => x (-j)) (-r) p (-i)

theorem repeat_period (x : Row) (r : Int) (p : Nat) : Period (repeatWest x r p) p := by
  intro i
  have g := wrap_period (fun j => x (-j)) (-r) p (-(i+p))
  rw [show -(i+(p:Int))+p= -i by omega] at g
  exact g.symm

theorem repeat_agrees (pos : 0<p) (h : ∀ i, i+(p:Int) ≤ r → x (i+p) = x i) :
    Agrees x (repeatWest x r p) r := by
  have per : ∀ q, -r≤q → x (-(q+p)) = x (-q) := by
    intro q l
    have v := h (-(q+p)) (by omega)
    rw [show -(q+(p:Int))+p= -q by omega] at v
    exact v.symm
  intro i l
  have f := wrap_agrees (x:=fun j => x (-j)) pos per (-i) (by omega)
  simp only [Int.neg_neg] at f
  exact f.symm

/-- A test using only the given half-row. The equality to the repeated
block is checked on that half-row, and the remaining test is finite. -/
theorem completion_iff (x : Row) (r : Int) :
    (∃ y, Agrees x y r ∧ Dies y) ↔
      ∃ p, Agrees x (repeatWest x r p) r ∧ Ring (repeatWest x r p) p := by
  constructor
  · rintro ⟨y,h,d⟩
    have g : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with v|⟨_,v⟩ <;> exact ⟨_,v⟩
    obtain ⟨p,ring⟩ := g
    have a : Agrees x (repeatWest x r p) r := by
      apply repeat_agrees ring.1
      intro i l
      rw [h _ l,h i (by omega),ring.2.1]
    have e := periodic_unique (r:=r) ring.1 ring.1 ring.2.1 (repeat_period x r p)
      (fun i l => (h i l).symm.trans (a i l))
    exact ⟨p,a,e ▸ ring⟩
  rintro ⟨p,h,a⟩
  exact ⟨_,h,(ring_iff a.1 a.2.1).mp a⟩

theorem same_left (h : Agrees x y r) (t : Nat) : Agrees (evol x t) (evol y t) (r-t) := by
  intro i l
  exact Rule30LightCone.evol_window (fun j _ u => h j (by omega))

/-- Extend an all-black left half-line backwards, keeping the same
depth, to a periodic whole-row ancestor of all black. -/
theorem black_extension (h : Left x t true) :
    ∃ y p r, Agrees x y r ∧ 0<p ∧ Period y p ∧ ∀ i, evol y t i = true := by
  obtain ⟨r,h⟩ := h
  cases t with
  | zero => exact ⟨fun _ => true,1,r,h,by decide,fun _ => rfl,fun _ => rfl⟩
  | succ n =>
    let p := 3*2^n
    let b := r-2*(p:Int)+6
    have pos : 0<p := by unfold p;have := Nat.two_pow_pos n;omega
    have a : ∀ i, i+(p:Int) ≤ b → x (i+p) = x i := by
      intro i l
      let L := i-((n+1:Nat):Int)
      have v := black_slab_periodic_ancestry x (n+1) L r (fun j _ u => h j u)
        n (by omega) (by unfold b p at l;unfold L;omega) i (by unfold L;omega) l
      rw [Nat.sub_self] at v
      exact v
    let y := repeatWest x b p
    have g : Agrees x y b := repeat_agrees pos a
    have u := repeat_period x b p
    refine ⟨y,p,b,g,pos,u,?_⟩
    have e : Agrees (evol y (n+1)) (fun _ => true) (min r (b-(n+1:Nat))) := by
      intro i l
      exact ((same_left g (n+1)) i (by omega)).symm.trans (h i (by omega))
    have w := periodic_unique pos (by decide : 0<1) (evol_shift_all u (n+1))
      (fun _ => rfl) e
    exact fun i => congrFun w i

theorem left_origin (h : Left x t false) :
    Left x 0 false ∨ ∃ d, d<t ∧ Left x d true := by
  induction t with
  | zero => exact Or.inl h
  | succ t ih =>
    obtain ⟨r,z⟩ := h
    have f (j : Int) (l : j ≤ r) := white_predecessor (evol x t) j r l (fun i _ a => z i a)
    by_cases b : (evol x t r || evol x t (r+1)) = true
    · right
      refine ⟨t,by omega,r-1,fun i l => ?_⟩
      have g := f i (by omega)
      rw [ite_eq_left b] at g
      exact g i (by omega) l
    have w : Left x t false := by
      refine ⟨r,fun i l => ?_⟩
      have g := f i l
      rw [ite_eq_right b] at g
      exact g i (by omega) (by omega)
    rcases ih w with e|⟨d,l,a⟩
    · exact Or.inl e
    exact Or.inr ⟨d,by omega,a⟩

/-- Entering the left-finite class is a property of the initial western
tail. A periodic representative exists exactly in the indicated case. -/
theorem enters_iff (x : Row) :
    (∃ t, Left x t false) ↔ ∃ y r, Agrees x y r ∧ Dies y := by
  constructor
  · rintro ⟨_,h⟩
    rcases left_origin h with ⟨r,g⟩|⟨t,_,b⟩
    · exact ⟨fun _ => false,r,g,0,fun _ => rfl⟩
    obtain ⟨y,_,r,u,_,_,d⟩ := black_extension b
    exact ⟨y,r,u,t+1,Rule30PeriodicPreimageDepth.black_then_white d 1 (by decide)⟩
  rintro ⟨y,r,a,t,w⟩
  exact ⟨t,r-t,fun i l => ((same_left a t) i l).trans (w i)⟩

/-- The same date works for the entire western tail class, and is
the earliest left-finite date for every member. -/
theorem same_date (d : Dies x) (a : Agrees x y r) (t : Nat) :
    Left y t false ↔ ∀ i, evol x t i=false := by
  constructor
  · rintro ⟨b,g⟩
    have per : ∃ p, Ring x p := by
      rcases (dies_iff x).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,w⟩ := per
    have c : Agrees (evol x t) (fun _ => false) (min b (r-t)) := by
      intro j l
      exact ((same_left a t) j (by omega)).trans (g j (by omega))
    have e := periodic_unique w.1 (by decide : 0<1) (evol_shift_all w.2.1 t)
      (fun _ => rfl) c
    exact fun i => congrFun e i
  intro z
  exact ⟨r-t,fun i l => ((same_left a t) i l).symm.trans (z i)⟩

/-- Changing any nonempty set of sites bounded on the left in a dying
row yields a leftmost black cell at the original extinction date. -/
theorem new_edge (z : ∀ i, evol x t i = false) (a : Agrees x y r) (ne : y ≠ x) :
    ∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false := by
  apply Rule30WhiteEnd.exists_leftmost_of_left_bound (r-t)
  · intro i l
    exact ((same_left a t) i (by omega)).symm.trans (z i)
  apply Classical.byContradiction
  intro n
  have dy : Dies y := ⟨t,fun i => Bool.eq_false_iff.mpr (fun w => n ⟨i,w⟩)⟩
  exact ne (dies_unique ⟨t,z⟩ dy a).symm

/-- At any specified tick a leftmost black cell is present exactly when
the initial row is a nonempty eastern edit of a row already extinct at
that tick. The latter is unique by dies_unique, even for different cuts. -/
theorem edge_iff (y : Row) (t : Nat) :
    (∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false) ↔
      ∃ x r, Agrees x y r ∧ y ≠ x ∧ ∀ i, evol x t i = false := by
  constructor
  · rintro ⟨e,b,w⟩
    have g : Left y t false := ⟨e-1,fun i a => w i (by omega)⟩
    obtain ⟨x,r,a,d⟩ := (enters_iff y).mp ⟨t,g⟩
    have c : Agrees x y r := fun i l => (a i l).symm
    have f := (same_date d c t).mp g
    refine ⟨x,r,c,?_,f⟩
    intro eq
    rw [eq,f] at b
    contradiction
  rintro ⟨x,r,a,u,z⟩
  exact new_edge z a u

theorem edit_jen (d : Dies x) (a : Agrees x y r) (ne : y ≠ x) (j k : Int)
    (c : EventuallyPeriodic (fun t => evol y t j))
    (e : EventuallyPeriodic (fun t => evol y t k)) : j=k := by
  obtain ⟨t,z⟩ := d
  obtain ⟨_,u,v⟩ := new_edge z a ne
  have transfer (i : Int) (h : EventuallyPeriodic (fun t => evol y t i)) :
      EventuallyPeriodic (fun n => evol (evol y t) n i) := by
    obtain ⟨T,P,pos,h⟩ := h
    refine ⟨T,P,pos,fun n l => ?_⟩
    dsimp only at h ⊢
    rw [evol_restart,evol_restart,←Nat.add_assoc,h (t+n) (by omega)]
  exact Rule30FiniteConfigs.periodic_column_unique u v j k (transfer j c) (transfer k e)

/-! ### One fixed cut, then all cuts on a single row -/

/-- Exactly one continuation of y through r has a constant column
eventually. Only the initial western half enters the test on the right. -/
theorem unique_iff (y : Row) (r : Int) :
    (∃ x, ∀ z, (Agrees y z r ∧ HasConstant z) ↔ z=x) ↔
      ∃ p, Agrees y (repeatWest y r p) r ∧ Ring (repeatWest y r p) p := by
  rw [←completion_iff]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,c⟩ := (h x).mpr rfl
    refine ⟨x,a,?_⟩
    rcases (has_iff x).mp c with ⟨k,s⟩|d
    · obtain ⟨u,v,b,g,ne,f,w⟩ := (two_easts_iff y r).mpr
        ⟨k,Agrees.striped (x:=x) (r:=r) (fun i l => (a i l).symm) s⟩
      exact (ne (((h u).mp ⟨b,f⟩).trans ((h v).mp ⟨g,w⟩).symm)).elim
    exact d
  rintro ⟨x,a,d⟩
  refine ⟨x,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨b,h⟩
    exact (unique_completion (r:=r) d (fun i l => (a i l).symm.trans (b i l))).mp h
  rintro rfl
  exact ⟨a,(has_iff _).mpr (Or.inr d)⟩

/-- Before d the only successful completion is x. At d and after
it no completion works, even with a different site or transient. -/
def Cutoff (y : Row) (d : Int) (x : Row) : Prop :=
  ∀ r z, (Agrees y z r ∧ HasConstant z) ↔ r < d ∧ z = x

variable {d : Int}

/-- d is exactly the first site where y differs from the dying row x. -/
theorem cutoff_iff (y : Row) (d : Int) (x : Row) :
    Cutoff y d x ↔ Dies x ∧ Agrees x y (d-1) ∧ y d ≠ x d := by
  constructor
  · intro h
    obtain ⟨a,c⟩ := (h (d-1) x).mpr ⟨by omega,rfl⟩
    have w : Agrees x y (d-1) := fun i l => (a i l).symm
    have fail (z : Row) (b : Agrees y z d) (f : HasConstant z) : False :=
      (Int.lt_irrefl d) ((h d z).mp ⟨b,f⟩).1
    refine ⟨?_,w,fun q => fail x ?_ c⟩
    · rcases (has_iff x).mp c with ⟨k,s⟩|u
      · exact (fail y (fun _ _ => rfl) ((has_iff y).mpr (Or.inl ⟨k,w.striped s⟩))).elim
      exact u
    intro i l
    rcases Int.lt_or_eq_of_le l with b|rfl
    · exact a _ (by omega)
    exact q
  rintro ⟨u,w,ne⟩ r z
  constructor
  · rintro ⟨a,c⟩
    have v : Agrees x z (min r (d-1)) :=
      fun i l => (w i (by omega)).trans (a i (by omega))
    have eq := (unique_completion u v).mp c
    subst z
    exact ⟨Int.lt_of_not_ge (fun l => ne (a d l)),rfl⟩
  rintro ⟨l,rfl⟩
  exact ⟨fun i b => (w i (by omega)).symm,(has_iff _).mpr (Or.inr u)⟩

private theorem first_edit (u : Dies x) (a : Agrees x y r) (ne : y ≠ x) :
    ∃ d, Cutoff y d x := by
  have diff : ∃ i, y i ≠ x i := by
    apply Classical.byContradiction
    intro n
    exact ne (funext fun i => Classical.byContradiction fun h => n ⟨i,h⟩)
  obtain ⟨i,b⟩ := diff
  obtain ⟨d,k,e⟩ := Rule30WhiteEnd.exists_leftmost_of_left_bound
    (x:=fun j => decide (y j ≠ x j)) (r+1)
    (fun j l => decide_eq_false (by rw [a j (by omega)];simp)) ⟨i,decide_eq_true b⟩
  refine ⟨d,(cutoff_iff _ _ _).mpr ⟨u,?_,of_decide_eq_true k⟩⟩
  intro j l
  exact (Classical.byContradiction (of_decide_eq_false (e j (by omega)))).symm

/-- The same discarded completion predicts all dates of the new left edge. -/
theorem edge_dates (h : Cutoff y d x) (t : Nat) :
    (∃ e, evol y t e=true ∧ ∀ i < e, evol y t i=false) ↔
      ∀ i, evol x t i=false := by
  obtain ⟨u,w,ne⟩ := (cutoff_iff _ _ _).mp h
  constructor
  · rintro ⟨e,_,a⟩
    exact (same_date u w t).mp ⟨e-1,fun i l => a i (by omega)⟩
  intro z
  exact new_edge z w (fun q => ne (congrFun q d))

/-- A loss of the last successful completion at some cut is equivalent to
the existence of a leftmost black cell on some row, including tick zero. -/
theorem moving_cut_iff (y : Row) :
    (∃ d x, Cutoff y d x) ↔ ∃ t e, evol y t e=true ∧ ∀ i < e, evol y t i=false := by
  constructor
  · rintro ⟨d,x,h⟩
    obtain ⟨t,z⟩ := ((cutoff_iff _ _ _).mp h).1
    exact ⟨t,(edge_dates h t).mpr z⟩
  rintro ⟨t,g⟩
  obtain ⟨x,_,a,ne,z⟩ := (edge_iff y t).mp g
  obtain ⟨d,h⟩ := first_edit ⟨t,z⟩ a ne
  exact ⟨d,x,h⟩

/-- All cuts, one and the same row. Only the third case has a change. -/
theorem cut_profiles (y : Row) :
    (∃ k, Striped y k ∧ ∀ r z, Agrees y z r → HasConstant z) ∨
    (Dies y ∧ ∀ r z, (Agrees y z r ∧ HasConstant z) ↔ z=y) ∨
    (∃ d x, Cutoff y d x) ∨
    (∀ r z, Agrees y z r → ¬ HasConstant z) := by
  by_cases s : ∃ k, Striped y k
  · obtain ⟨k,h⟩ := s
    exact Or.inl ⟨k,h,fun _ z a => (has_iff z).mpr (Or.inl ⟨k,a.striped h⟩)⟩
  right
  by_cases dy : Dies y
  · left
    refine ⟨dy,fun r z => ⟨fun h => (unique_completion dy h.1).mp h.2,?_⟩⟩
    rintro rfl
    exact ⟨fun _ _ => rfl,(has_iff _).mpr (Or.inr dy)⟩
  right
  by_cases c : ∃ d x, Cutoff y d x
  · exact Or.inl c
  right
  intro r z a h
  have w : Agrees z y r := fun i l => (a i l).symm
  rcases (has_iff z).mp h with ⟨k,b⟩|u
  · exact s ⟨k,w.striped b⟩
  obtain ⟨d,h⟩ := first_edit u w (fun eq => dy (eq.symm ▸ u))
  exact c ⟨d,z,h⟩

/-! ### Where the edge appears

The date of the new edge depends only on the background. Its position
also depends on the edit. If the background has spatial period p, one
tick moves the first difference at most 2p sites east, whatever lies
beyond it. So at each date the position lies in an explicit window. -/

/-- The kit's period_predecessor_finite (bair82, using Lowry's
period_predecessor_window) and black_predecessor_period_three applied
at the first disagreement. The checkerboard case has bound four. -/
theorem hidden_change (pos : 0<p) (per : Period x p)
    (a : Agrees x y (d-1)) (ne : y d ≠ x d) :
    ∃ i, i ≤ d+2*(p:Int) ∧ evol y 1 i ≠ evol x 1 i := by
  apply Classical.byContradiction
  intro no
  have h (i : Int) (l : i ≤ d+2*(p:Int)) : evol y 1 i = evol x 1 i :=
    Classical.byContradiction fun g => no ⟨i,l,g⟩
  have ex : Period (evol x 1) p := evol_shift_all per 1
  by_cases q : ∃ j, d-2 ≤ j ∧ j ≤ d ∧ evol y 1 j = false
  · obtain ⟨j,l,u,b⟩ := q
    have pe : Rule30VacuumGapAncestry.PeriodOn (evol y 1) (d-2*p) (d+2*p) p := by
      intro i _ hi
      rw [h _ hi,h _ (by omega), ex]
    have v := Rule30VacuumGapAncestry.period_predecessor_finite y pos pe
      (by omega : d-2*(p:Int) ≤ j) (by omega) b (d-2*p) (by omega) (by omega)
    rw [show d-2*(p:Int)+((2*p:Nat):Int)=d by omega] at v
    have t := Rule30PeriodicPreimageDepth.shift_int per 2 (d-2*p)
    rw [show d-2*(p:Int)+2*p=d by omega] at t
    exact ne (v.trans ((a _ (by omega)).symm.trans t.symm))
  have bb : Rule30VacuumGapAncestry.Uniform (evol y 1) (d-2) d true :=
    fun i l u => Bool.of_not_eq_false (fun b => q ⟨i,l,u,b⟩)
  have blk : Rule30VacuumGapAncestry.Uniform (evol x 1) (d-2) d true :=
    fun i l u => (h i (by omega)).symm.trans (bb i l u)
  have u := Rule30VacuumGapAncestry.black_predecessor_period_three x blk (d-3) (by omega) (by omega)
  have v := Rule30VacuumGapAncestry.black_predecessor_period_three y bb (d-3) (by omega) (by omega)
  rw [show d-3+((3:Nat):Int)=d by omega] at u v
  exact ne (v.trans ((a _ (by omega)).symm.trans u.symm))


/-- At each tick a first difference from a row of period p exists. It is
at most t sites west and at most 2pt sites east of the original one. -/
theorem first_difference (pos : 0<p) (per : Period x p)
    (a : Agrees x y (d-1)) (ne : y d ≠ x d) (t : Nat) :
    ∃ e, d-t ≤ e ∧ e ≤ d+2*(p:Int)*t ∧ Agrees (evol x t) (evol y t) (e-1) ∧
      evol y t e ≠ evol x t e := by
  induction t with
  | zero => exact ⟨d,by omega,by simp,a,ne⟩
  | succ t ih =>
    obtain ⟨e,l,u,b,f⟩ := ih
    obtain ⟨i,v,g⟩ := hidden_change pos (evol_shift_all per t) b f
    have near (j : Int) (q : j ≤ e-2) : evol x (t+1) j = evol y (t+1) j := by
      have r := same_left b 1 j (by omega)
      rwa [evol_restart,evol_restart] at r
    rw [evol_restart,evol_restart] at g
    obtain ⟨m,k,w⟩ := Rule30WhiteEnd.exists_leftmost_of_left_bound
      (x:=fun j => decide (evol y (t+1) j ≠ evol x (t+1) j)) (e-1)
      (fun j l => decide_eq_false (by rw [near j (by omega)];simp)) ⟨i,decide_eq_true g⟩
    have k := of_decide_eq_true k
    refine ⟨m,?_,?_,?_,k⟩
    · exact Classical.byContradiction fun n => k (near m (by omega)).symm
    · have q : m ≤ i := Classical.byContradiction fun n =>
        of_decide_eq_false (w i (by omega)) g
      rw [show 2*(p:Int)*((t+1:Nat):Int)=2*(p:Int)*t+2*p by
        rw [Int.natCast_add,Int.mul_add];simp]
      omega
    exact fun j l => (Classical.byContradiction (of_decide_eq_false (w j (by omega)))).symm

/-- On a date when the discarded completion x is all white, the leftmost
black cell lies in a window fixed by the period of x and the first change. -/
theorem edge_window (h : Cutoff y d x) (pos : 0<p) (per : Period x p)
    (z : ∀ i, evol x t i=false) :
    ∃ e, evol y t e=true ∧ (∀ i < e, evol y t i=false) ∧
      d-t ≤ e ∧ e ≤ d+2*(p:Int)*t := by
  obtain ⟨_,w,ne⟩ := (cutoff_iff _ _ _).mp h
  obtain ⟨e,l,u,b,f⟩ := first_difference pos per w ne t
  refine ⟨e,?_,fun i a => (b i (by omega)).symm.trans (z i),l,u⟩
  rw [z e] at f
  exact Bool.of_not_eq_false f

end Rule30Submission.Rule30Settling

namespace Rule30Submission.Rule30Settling

open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor black_slab_periodic_ancestry
  white_pair_episode_has_black_slab)
open Rule30ZeroBoundaryBarriers (evol_restart)

variable {x y : Row} {d e : Int} {t : Nat}

/-- An eastern bound requiring only the observation tick. -/
def reach : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 2*(3*2^n)-5

private theorem reach_mono (s : Nat) : reach s ≤ reach (s+1) := by
  match s with
  | 0 | 1 => decide
  | n+2 =>
    rw [reach, show n+2+1=n+1+2 by omega, reach, Nat.pow_succ]
    omega

/-- If x is black everywhere at t, the whole left half of y to e−2
is black one tick before its new edge e. -/
private theorem black_left (a : Agrees x y (d-1)) (b : ∀ i, evol x t i = true)
    (w : ∀ i < e, evol y (t+1) i=false) : ∀ i ≤ e-2, evol y t i=true := by
  intro i hi
  let l := min i (d-1-t)
  have q := white_predecessor (evol y t) l (e-1) (by unfold l; omega)
    (fun j _ u => by rw [evol_restart]; exact w _ (by omega))
  split at q
  · exact q i (by unfold l; omega) (by omega)
  have lo := same_left a t l (by unfold l; omega)
  rw [b, q l (by omega) (by omega)] at lo
  contradiction

private theorem both_black (a : Agrees x y (d-1)) (ne : y d ≠ x d)
    (b : ∀ i, evol x t i = true) (c : ∀ i ≤ e-2, evol y t i = true) :
    e ≤ d + (reach (t+1) : Int) := by
  cases t with
  | zero =>
    change e ≤ d + (1:Nat)
    apply Classical.byContradiction
    intro no
    exact ne ((c d (by omega)).trans (b d).symm)
  | succ n =>
    apply Classical.byContradiction
    intro no
    let p : Nat := 3*2^n
    have hp : 3 ≤ p := by unfold p; have := Nat.two_pow_pos n; omega
    have cap : d ≤ e-2-2*(p:Int)+6 := by
      change ¬ e ≤ d + ((2*p-5:Nat):Int) at no
      omega
    let l := d-(p:Int)-(n+1:Nat)
    have same (z : Row) (black : ∀ i ≤ e-2, evol z (n+1) i = true) :
        z d = z (d-p) := by
      have v := black_slab_periodic_ancestry z (n+1) l (e-2) (fun i _ h => black i h)
        n (by omega) (by unfold l; unfold p at *; omega)
        (d-p) (by unfold l; omega) (by unfold p at *; omega)
      rw [Nat.sub_self, show d-(p:Int)+((3*2^n:Nat):Int)=d by unfold p; omega] at v
      exact v
    exact ne ((same y c).trans ((a _ (by omega)).symm.trans (same x (fun i _ => b i)).symm))

/-- A bound for every edge date, with no supplied period or onset. -/
theorem edge_by_age (h : Cutoff y d x) (b : evol y t e=true)
    (w : ∀ i < e, evol y t i=false) : d-t ≤ e ∧ e ≤ d+(reach t : Int) := by
  obtain ⟨_,a,ne⟩ := (cutoff_iff _ _ _).mp h
  have z := (edge_dates h t).mp ⟨e,b,w⟩
  constructor
  · apply Classical.byContradiction
    intro no
    have eq := same_left a t e (by omega)
    rw [b,z] at eq
    contradiction
  induction t generalizing e with
  | zero =>
    apply Classical.byContradiction
    intro no
    exact ne ((w d (by omega)).trans (z d).symm)
  | succ t ih =>
    by_cases old : ∀ i, evol x t i = false
    · obtain ⟨j,k,q⟩ := (edge_dates h t).mpr old
      have u := ih k q old
      have v := (Rule30WhiteEnd.edge _ j k q 1).1
      rw [evol_restart] at v
      have := reach_mono t
      apply Classical.byContradiction
      intro no
      rw [w _ (by omega)] at v
      contradiction
    obtain ⟨i,f⟩ := Classical.not_forall.mp old
    have dark (j : Int) : evol x t j = true := by
      have slab := white_pair_episode_has_black_slab x i t ((i-j).toNat+(j-i).toNat)
        (fun u => f (u i (by omega) (by omega)))
        (fun s _ l _ _ => white_from z (by omega : t+1 ≤ t+1+s) l)
      exact slab _ (by omega) (by omega)
    exact both_black a ne dark (black_left a dark w)

end Rule30Submission.Rule30Settling

namespace Rule30Submission.Rule30Settling

open Rule30Realization (evol)
open Shifts (shiftConfig evol_shiftConfig)

/-! ### The exact set of edge positions

Read the initial row from west to east. At site d, remember the preceding
2t bits, nearest first. Reading the next bit b supplies the whole cone for
the output at d-t. On white we may keep going. On black we must stop. -/

abbrev State (t : Nat) := Fin (2*t) → Bool

def state (t : Nat) (x : Row) (d : Int) : State t :=
  fun i => x (d-1-i.val)

def push {t : Nat} (w : State t) (b : Bool) : State t :=
  fun i => if i.val = 0 then b else w ⟨i.val-1, by omega⟩

def fill {t : Nat} (w : State t) (b : Bool) (i : Int) : Bool :=
  if i = 0 then b else if h : (-1-i).toNat < 2*t then w ⟨(-1-i).toNat,h⟩ else false

def output {t : Nat} (w : State t) (b : Bool) : Bool :=
  evol (fill w b) t (-(t:Int))

/-- A white path of length h followed by a black edge. The first bit b is prescribed. -/
def accept {t : Nat} : Nat → State t → Bool → Bool
  | 0, w, b => output w b
  | h+1, w, b => !output w b &&
      (accept h (push w b) false || accept h (push w b) true)

theorem state_push (t : Nat) (x : Row) (d : Int) :
    push (state t x d) (x d) = state t x (d+1) := by
  funext i
  unfold state push
  split
  · congr 1; omega
  · dsimp only; congr 1; omega

theorem output_state (t : Nat) (x : Row) (d : Int) :
    output (state t x d) (x d) = evol x t (d-t) := by
  unfold output
  rw [show d-t = -(t:Int)+d by omega, ←evol_shiftConfig]
  apply Rule30LightCone.evol_window
  intro i l u
  unfold fill state shiftConfig
  split
  · congr 1; omega
  · rw [dite_eq_left (by omega)]
    congr 1
    dsimp only
    omega

private def put (x : Row) (d : Int) (b : Bool) : Row :=
  fun i => if i=d then b else x i

private theorem put_at (x : Row) (d : Int) (b : Bool) : put x d b d = b :=
  ite_eq_left rfl

private theorem state_put (t : Nat) (x : Row) (d : Int) (b : Bool) :
    state t (put x d b) d = state t x d := by
  funext i
  unfold put state
  exact ite_eq_right (by omega)

private theorem put_iff (x y : Row) (d : Int) (b : Bool) :
    Agrees (put x d b) y d ↔ Agrees x y (d-1) ∧ y d=b := by
  constructor
  · intro a
    refine ⟨fun i l => ?_,(a d (by omega)).symm.trans (put_at x d b)⟩
    rw [←a i (by omega),put,ite_eq_right (by omega)]
  rintro ⟨a,e⟩ i l
  unfold put
  split
  · subst i; exact e.symm
  · exact a i (by omega)

private def segment (y : Row) (t : Nat) (d : Int) (h : Nat) : Prop :=
  evol y t (d-t+h) = true ∧ ∀ i, d-t ≤ i → i < d-t+h → evol y t i = false

private theorem segment_next (y : Row) (t : Nat) (d : Int) (h : Nat) :
    segment y t d (h+1) ↔ evol y t (d-t) = false ∧ segment y t (d+1) h := by
  unfold segment
  rw [show d-t+((h+1:Nat):Int) = d+1-t+h by omega]
  constructor
  · rintro ⟨b,w⟩
    exact ⟨w _ (by omega) (by omega),b,fun i l u => w i (by omega) u⟩
  rintro ⟨f,b,w⟩
  refine ⟨b,fun i l u => ?_⟩
  by_cases e : i=d-t
  · rwa [e]
  exact w i (by omega) u

private theorem accept_correct (t h : Nat) (x : Row) (d : Int) :
    accept h (state t x d) (x d) = true ↔ ∃ y, Agrees x y d ∧ segment y t d h := by
  induction h generalizing x d with
  | zero =>
    rw [accept,output_state]
    constructor
    · intro e
      exact ⟨x,fun _ _ => rfl,by simpa using e,fun _ _ _ => by omega⟩
    rintro ⟨y,a,e,_⟩
    rw [same_left a t _ (by omega)]
    simpa using e
  | succ h ih =>
    rw [accept,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',output_state,state_push]
    have next (b : Bool) :
        accept h (state t x (d+1)) b = true ↔
        ∃ y, Agrees x y d ∧ y (d+1)=b ∧ segment y t (d+1) h := by
      have eq := ih (put x (d+1) b) (d+1)
      rw [state_put,put_at] at eq
      rw [eq]
      simp only [put_iff, Int.add_sub_cancel, and_assoc]
    constructor
    · rintro ⟨e,yes⟩
      have v : ∃ b, accept h (state t x (d+1)) b = true :=
        yes.elim (fun p => ⟨false,p⟩) (fun p => ⟨true,p⟩)
      obtain ⟨b,ok⟩ := v
      obtain ⟨y,a,_,q⟩ := (next b).mp ok
      exact ⟨y,a,(segment_next _ _ _ _).mpr ⟨(same_left a t _ (by omega)).symm.trans e,q⟩⟩
    rintro ⟨y,a,q⟩
    obtain ⟨e,w⟩ := (segment_next _ _ _ _).mp q
    have k := (next (y (d+1))).mpr ⟨y,a,rfl,w⟩
    refine ⟨(same_left a t _ (by omega)).trans e,?_⟩
    cases b : y (d+1) <;> rw [b] at k
    · exact Or.inl k
    · exact Or.inr k

/-- Exact positions for a fixed discarded completion and first changed site.
The finite test reads just 2t+1 bits of x. On acceptance a genuine
continuation exists. Every possible position is of this form, by same_left. -/
theorem place_iff {x : Row} {t : Nat} (z : ∀ i, evol x t i=false) (d : Int) (h : Nat) :
    accept h (state t x d) (!x d) = true ↔
      ∃ y, Cutoff y d x ∧ evol y t (d-t+h)=true ∧
        ∀ i, i < d-t+h → evol y t i=false := by
  have eq := accept_correct t h (put x d (!x d)) d
  rw [state_put,put_at] at eq
  rw [eq]
  constructor
  · rintro ⟨y,a,v,u⟩
    obtain ⟨w,e⟩ := (put_iff _ _ _ _).mp a
    refine ⟨y,(cutoff_iff _ _ _).mpr ⟨⟨t,z⟩,w,?_⟩,v,fun i l => ?_⟩
    · rw [e]
      exact fun q => (Bool.not_eq_self _).mp q
    by_cases b : d-t ≤ i
    · exact u i b l
    exact (same_left w t _ (by omega)).symm.trans (z i)
  rintro ⟨y,c,v,u⟩
  obtain ⟨_,w,e⟩ := (cutoff_iff _ _ _).mp c
  exact ⟨y,(put_iff _ _ _ _).mpr ⟨w,Bool.eq_not_of_ne e⟩,v,fun i _ l => u i l⟩


/-- Offsets from the first edit. Only the given 2t+1 bits are inspected. -/
def locations (t : Nat) (w : State t) (b : Bool) : List Int :=
  ((List.range (t + reach t + 1)).filter (fun h => accept h w (!b))).map
    (fun h : Nat => (h : Int) - t)

/-- The complete list of possible edge positions relative to the edit.
This includes later dates, even when the edge first appeared before t. -/
theorem locations_iff {x : Row} {t : Nat} (z : ∀ i, evol x t i=false) (d e : Int) :
    e-d ∈ locations t (state t x d) (x d) ↔
      ∃ y, Cutoff y d x ∧ evol y t e=true ∧ ∀ i, i < e → evol y t i=false := by
  simp only [locations,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h,⟨_,ok⟩,he⟩
    have w := (place_iff z d h).mp ok
    rwa [show d-t+(h:Int)=e by omega] at w
  rintro ⟨y,c,b,w⟩
  obtain ⟨l,r⟩ := edge_by_age c b w
  let h := (e-d+t).toNat
  have eq : d-t+(h:Int)=e := by unfold h; omega
  refine ⟨h,⟨by omega,(place_iff z d h).mpr ?_⟩,by omega⟩
  rw [eq]
  exact ⟨y,c,b,w⟩

end Rule30Submission.Rule30Settling

namespace Rule30Submission.Rule30Settling

open Rule30Realization (evol)
open Rule30AlternatingPreimageSync (scan carry)
open Rule30ZeroBoundaryBarriers (evol_restart)

/-- The entire initial row through c, read from c westwards. -/
def westRay (x : Row) (c : Int) (i : Nat) : Bool := x (c-i)

abbrev Ray := Nat → Bool

/-- A tick in coordinates moving west by one site. -/
def rayStep (r : Ray) : Ray := fun i => Rule30Jen.rule (r (i+2)) (r (i+1)) (r i)

/-- The two rightmost bits choose the parent, in east-to-west order. -/
def rayParent (y : Ray) (b : Bool × Bool) : Ray := fun i => (scan y b i).1

private theorem rayImage (y : Ray) (b : Bool × Bool) : rayStep (rayParent y b) = y := by
  funext i
  change ((y i ^^ ((scan y b i).1 || (scan y b i).2)) ^^
    ((scan y b i).2 || (scan y b i).1)) = y i
  cases h : scan y b i with
  | mk u v => cases u <;> cases v <;> cases y i <;> rfl

private theorem rayRecover (r : Ray) : rayParent (rayStep r) (r 0,r 1) = r := by
  have h (i : Nat) : scan (rayStep r) (r 0,r 1) i = (r i,r (i+1)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [scan, ih]
      simp only [carry,rayStep,Rule30Jen.rule]
      cases r (i+2) <;> cases r (i+1) <;> cases r i <;> rfl
  exact funext fun i => congrArg Prod.fst (h i)

private theorem rayDistinct (y : Ray) {xs : List (Bool × Bool)} (h : xs.Nodup) :
    (xs.map (rayParent y)).Nodup := by
  apply List.Pairwise.map _ _ h
  intro b c ne eq
  exact ne (congrArg (fun r : Ray => (r 0,r 1)) eq)

def parents (y : Ray) : List Ray :=
  [(false,false),(false,true),(true,false),(true,true)].map (rayParent y)

private theorem mem_parents (r y : Ray) : r ∈ parents y ↔ rayStep r = y := by
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact rayImage y b
  · rintro rfl
    exact List.mem_map.mpr ⟨(r 0,r 1),by cases r 0 <;> cases r 1 <;> decide,rayRecover r⟩

private theorem parents_nodup (ys : List Ray) (h : ys.Nodup) :
    (ys.flatMap parents).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun y _ => rayDistinct y (by decide),List.Pairwise.imp ?_ h⟩
  intro a b ne x hx y hy eq
  subst y
  exact ne (((mem_parents x a).mp hx).symm.trans ((mem_parents x b).mp hy))

private theorem parents_length (ys : List Ray) :
    (ys.flatMap parents).length = ys.length * 4 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

def edgeRay : Ray := fun i => decide (i=0)

/-- Initial rays for a new edge after n+1 ticks. The pair (true,false)
would give the already existing edge, so it is omitted at the final step. -/
def firstRays : Nat → List Ray
  | 0 => [(false,false),(false,true),(true,true)].map (rayParent edgeRay)
  | n+1 => (firstRays n).flatMap parents

private theorem firstRays_size (n : Nat) :
    (firstRays n).Nodup ∧ (firstRays n).length = 3*4^n := by
  induction n with
  | zero => exact ⟨rayDistinct edgeRay (by decide),rfl⟩
  | succ n ih =>
    rw [firstRays,parents_length,ih.2,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨parents_nodup _ ih.1,rfl⟩

private theorem fixed : rayStep edgeRay = edgeRay := by
  funext i
  cases i <;> rfl

private theorem mem_base (r : Ray) :
    r ∈ firstRays 0 ↔ rayStep r = edgeRay ∧ r ≠ edgeRay := by
  rw [firstRays,List.mem_map]
  constructor
  · rintro ⟨b,h,rfl⟩
    refine ⟨rayImage _ _,fun e => ?_⟩
    have eq : b = (true,false) := congrArg (fun z : Ray => (z 0,z 1)) e
    rw [eq] at h
    exact (by decide : (true,false) ∉ [(false,false),(false,true),(true,true)]) h
  · rintro ⟨h,ne⟩
    have v := rayRecover r
    rw [h] at v
    refine ⟨(r 0,r 1),?_,v⟩
    have impossible : (r 0,r 1) ≠ (true,false) := by
      intro b
      rw [b] at v
      have f := rayRecover edgeRay
      rw [fixed] at f
      exact ne (v.symm.trans f)
    cases e : r 0 <;> cases f : r 1 <;> simp_all

private theorem rayStep_west (x : Row) (c : Int) :
    rayStep (westRay x c) = westRay (evol x 1) (c-1) := by
  funext i
  simp only [rayStep, westRay, evol]
  congr 1 <;> congr 1 <;> omega

private theorem mem_firstRays (x : Row) (e : Int) (n : Nat) :
    westRay x (e + (n+1 : Nat)) ∈ firstRays n ↔
      westRay (evol x (n+1)) e = edgeRay ∧ westRay (evol x n) (e+1) ≠ edgeRay := by
  induction n generalizing x with
  | zero => rw [mem_base,rayStep_west,show e+((0+1:Nat):Int)-1=e by omega]; rfl
  | succ n ih =>
    rw [firstRays,List.mem_flatMap]
    simp only [mem_parents,rayStep_west,exists_eq_right']
    have f (k : Nat) : evol (evol x 1) k = evol x (k+1) := by
      funext i
      rw [evol_restart,Nat.add_comm]
    rw [show e+((n+1+1:Nat):Int)-1=e+((n+1:Nat):Int) by omega,ih,f,f]

/-- At this tick no black cell lies west of e, and e is black. -/
def HasEdge (x : Row) (t : Nat) (e : Int) : Prop :=
  evol x t e = true ∧ ∀ i, i < e → evol x t i = false

private theorem rayEdge (x : Row) (t : Nat) (e : Int) :
    westRay (evol x t) e = edgeRay ↔ HasEdge x t e := by
  constructor
  · intro h
    refine ⟨by simpa [westRay,edgeRay] using congrFun h 0,fun i l => ?_⟩
    have g := congrFun h (e-i).toNat
    simpa only [westRay,edgeRay,show e-((e-i).toNat:Int)=i by omega,
      decide_eq_false (by omega : (e-i).toNat ≠ 0)] using g
  · rintro ⟨b,w⟩
    funext i
    cases i with
    | zero => simpa [westRay,edgeRay] using b
    | succ i => exact w _ (by omega)

private theorem moves {x : Row} {t : Nat} {e : Int} (h : HasEdge x t e) (k : Nat) :
    HasEdge x (t+k) (e-k) := by
  have b := Rule30FiniteConfigs.evol_left_edge (x:=evol x t) h.1 h.2 k
  have w := Rule30FiniteConfigs.evol_eq_false_of_lt (x:=evol x t) h.2 k
  rw [evol_restart] at b
  exact ⟨b,fun i l => by rw [← evol_restart]; exact w i l⟩

private theorem place {x : Row} {t : Nat} {e f : Int} (a : HasEdge x t e)
    (b : HasEdge x t f) : e = f := by
  have u : ¬ e < f := fun h => Bool.noConfusion (a.1.symm.trans (b.2 e h))
  have v : ¬ f < e := fun h => Bool.noConfusion (b.1.symm.trans (a.2 f h))
  omega

/-- The number of distinct initial left rays through e+n+1 giving a first
leftmost black cell at site e on tick n+1 is exactly 3·4^n. The list is
constructive. The eastern continuation past the cut may be arbitrary. -/
theorem first_edge_count (e : Int) (n : Nat) :
    (firstRays n).Nodup ∧ (firstRays n).length = 3*4^n ∧
    (∀ r ∈ firstRays n, ∃ x, westRay x (e + (n+1 : Nat)) = r) ∧
    ∀ x, westRay x (e + (n+1 : Nat)) ∈ firstRays n ↔
      HasEdge x (n+1) e ∧ ∀ s, s < n+1 → ∀ i, ¬ HasEdge x s i := by
  refine ⟨(firstRays_size n).1,(firstRays_size n).2,?_,fun x => ?_⟩
  · intro r _
    refine ⟨fun j => r ((e + (n+1 : Nat)) - j).toNat,?_⟩
    funext i
    simp only [westRay]
    congr 1 <;> omega
  rw [mem_firstRays,rayEdge,ne_eq,rayEdge]
  constructor
  · rintro ⟨b,f⟩
    refine ⟨b,fun s l i h => ?_⟩
    have p := moves h (n-s)
    rw [show s+(n-s)=n by omega] at p
    have q := place (moves p 1) b
    rw [show i-((n-s:Nat):Int)=e+1 by omega] at p
    exact f p
  · exact fun ⟨a,b⟩ => ⟨a,b n (by omega) _⟩

end Rule30Submission.Rule30Settling
