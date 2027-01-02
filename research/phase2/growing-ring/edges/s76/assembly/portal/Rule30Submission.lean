import Ruliology.CellularAutomata.Rule30BlackRuns
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
import Ruliology.CellularAutomata.Rule30FiniteConfigs
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30LeftReset
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### From the kit, newer than the verifier's commit (G.P.J.W. Quint with Gemini): the declarations used from Rule30FiniteConfigs -/

namespace Rule30FiniteConfigs
open Rule30Jen Rule30Realization Rule30PeriodTwoSideways

/-- Spatially shift a configuration `x` by `i` cells (`p ↦ x (p + i)`). -/
def shiftConfig (x : Int → Bool) (i : Int) : Int → Bool := fun p => x (p + i)

/-- **Spatial Translation Equivariance of `evol` (`evol_shiftConfig`).** -/
theorem evol_shiftConfig (x : Int → Bool) (i : Int) :
    ∀ (t : Nat) (p : Int), evol (shiftConfig x i) t p = evol x t (p + i)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (shiftConfig x i) t (p - 1)) (evol (shiftConfig x i) t p)
      (evol (shiftConfig x i) t (p + 1)) =
      rule (evol x t (p + i - 1)) (evol x t (p + i)) (evol x t (p + i + 1))
    rw [evol_shiftConfig x i t (p - 1), evol_shiftConfig x i t p, evol_shiftConfig x i t (p + 1),
      evol_congr (show p - 1 + i = p + i - 1 by omega),
      evol_congr (show p + 1 + i = p + i + 1 by omega)]

end Rule30FiniteConfigs

/-! ### From the kit, newer than the verifier's commit (Troy Lowry with OpenAI Codex): the declarations used from Rule30InverseSpatialPeriod -/

namespace Rule30InverseSpatialPeriod
open Rule30Jen Rule30Realization

abbrev Row := Int → Bool

def Period (x : Row) (p : Nat) : Prop := ∀ j, x (j + p) = x j

end Rule30InverseSpatialPeriod

/-! ### From the kit, newer than the verifier's commit (Mateus Felipe da Silveira Vieira with Claude): the declarations used from Rule30JenFixedRules -/

namespace Rule30JenFixedRules
open Rule30Jen (EventuallyPeriodic periodic_mul common_period pigeonhole)

/-- **Between two columns that repeat everything repeats**, if the cells between them follow fixed rules. -/
theorem between {x : Nat → Int → Bool} {F : Int → Bool → Bool → Bool → Bool} {j k : Int} (hjk : j+1 < k)
    (step : ∀ t p, j < p → p < k → x (t+1) p = F p (x t (p-1)) (x t p) (x t (p+1)))
    (hj : EventuallyPeriodic fun t => x t j) (hk : EventuallyPeriodic fun t => x t k) : EventuallyPeriodic fun t => x t (j+1) := by
  obtain ⟨T, P, hP, pj, pk⟩ := common_period hj hk
  obtain ⟨a, b, hab, -, he⟩ := pigeonhole (k-j-1).toNat (fun q => (List.range (k-j-1).toNat).map fun i : Nat => x (T+q*P) (j+1+i)) fun _ => by simp
  have he := List.map_inj_left.1 he
  have le : a*P ≤ b*P := Nat.mul_le_mul_right _ (by omega)
  have far : ∀ t, T+b*P+t = T+a*P+t+(b-a)*P := fun t => by rw [Nat.sub_mul]; omega
  have ends : ∀ t p, p = j ∨ p = k → x (T+b*P+t) p = x (T+a*P+t) p := fun t p hp => by
    rw [far]; rcases hp with rfl | rfl
    · exact periodic_mul (f := fun t => x t p) pj _ _ (by omega)
    · exact periodic_mul (f := fun t => x t p) pk _ _ (by omega)
  have key : ∀ t p, j ≤ p → p ≤ k → x (T+b*P+t) p = x (T+a*P+t) p := by
    intro t
    induction t with
    | zero =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends 0 p e
      · have := he (p-j-1).toNat (List.mem_range.2 (by omega))
        rw [show j+1+(((p-j-1).toNat : Nat):Int) = p by omega] at this
        exact this.symm
    | succ t ih =>
      intro p h1 h2
      by_cases e : p = j ∨ p = k
      · exact ends _ p e
      · rw [← Nat.add_assoc, ← Nat.add_assoc, step _ p (by omega) (by omega), step _ p (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega),
          ih _ (by omega) (by omega)]
  refine ⟨T+a*P, (b-a)*P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have := key (t-(T+a*P)) (j+1) (by omega) (by omega)
  rw [far, show T+a*P+(t-(T+a*P)) = t by omega] at this
  exact this

end Rule30JenFixedRules

/-! ### From the kit, newer than the verifier's commit (ours): the declarations used from Rule30FiniteRoots -/

namespace Rule30FiniteRoots
open Rule30Jen Rule30Realization

/-- Standard evolution composition, without importing additional package modules. -/
theorem evol_add (x : Int → Bool) (a : Nat) :
    ∀ b : Nat, evol (evol x a) b = evol x (a+b)
  | 0 => rfl
  | b+1 => by
    funext i
    change rule (evol (evol x a) b (i-1)) (evol (evol x a) b i)
      (evol (evol x a) b (i+1)) =
      rule (evol x (a+b) (i-1)) (evol x (a+b) i) (evol x (a+b) (i+1))
    rw [evol_add x a b]

end Rule30FiniteRoots

/-! ### From the kit, newer than the verifier's commit (Mateo Molina with GPT, Gemini and Grok): the declarations used from Rule30AlternatingPreimageSync -/

namespace Rule30AlternatingPreimageSync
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

end Rule30AlternatingPreimageSync

/-! ### From the kit, newer than the verifier's commit (G.P.J.W. Quint with Gemini): the declarations used from Rule30MultiStrainHealing -/

namespace Rule30MultiStrainHealing
set_option autoImplicit false
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization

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

end Rule30MultiStrainHealing

/-! ### From the kit, newer than the verifier's commit (Mateo Molina with GPT, Gemini and Grok): the declarations used from Rule30PeriodicPreimageDepth -/

namespace Rule30PeriodicPreimageDepth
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

end Rule30PeriodicPreimageDepth

/-! ### From the kit, newer than the verifier's commit (Mateo Molina with GPT, Gemini and Grok): the declarations used from Rule30PeriodicRightPreimage -/

namespace Rule30PeriodicRightPreimage
open Ruliology.CellularAutomata Rule30Realization Rule30Jen

abbrev Pair := Bool × Bool

def choose (a b c d : Pair) (s : Pair) : Pair :=
  if s.1 then (if s.2 then d else c) else (if s.2 then b else a)

def run (f : Pair→Pair) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s => f (run f n s)

theorem backward_chain (f : Pair→Pair) (s : Nat→Pair)
    (h : ∀ n,f (s (n+1))=s n) (n l : Nat) :
    run f l (s (n+l))=s n := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    change f (run f l (s (n+(l+1))))=s n
    rw [show n+(l+1)=n+1+l by omega,ih (n+1),h]

theorem backward_period (f : Pair→Pair) (s : Nat→Pair) (k : Nat)
    (settled : ∀ q,run f (k+4) q=run f 4 q)
    (h : ∀ n,f (s (n+1))=s n) (n : Nat) : s (n+k)=s n := by
  have deep := backward_chain f s h n (k+4)
  have shallow := backward_chain f s h (n+k) 4
  rw [settled] at deep
  rw [Nat.add_assoc] at shallow
  exact shallow.symm.trans deep

def pairAt (x : Int→Bool) (p : Int) : Pair := (x p,x (p+1))

def pull (y : Int→Bool) (p : Int) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s =>
      let q := pull y (p+1) n s
      (Bool.xor (y (p+1)) (q.1 || q.2),q.1)

theorem pull_collision (y : Int→Bool) (q : Int) (n : Nat) :
    pull y q (n+1) (true,false)=pull y q (n+1) (true,true) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun s : Pair=>(Bool.xor (y (q+1)) (s.1||s.2),s.1)) (ih (q+1))

theorem invert (a b c : Bool) : Bool.xor (rule a b c) (b||c)=a := by
  cases a <;> cases b <;> cases c <;> decide

theorem pull_actual (x : Int→Bool) (p : Int) (n : Nat) :
    pull (evol x 1) p n (pairAt x (p+n))=pairAt x p := by
  induction n generalizing p with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull,show p+((n+1:Nat):Int)=p+1+n by omega,ih (p+1)]
    change (Bool.xor (rule (x (p+1-1)) (x (p+1)) (x (p+1+1)))
      (x (p+1)||x (p+1+1)),x (p+1))=(x p,x (p+1))
    rw [invert,show p+1-1=p by omega]

theorem pull_shift (y : Int→Bool) (p delta : Int) (n : Nat) (s : Pair)
    (per : ∀ q,p+1≤q → y (q+delta)=y q) :
    pull y (p+delta) n s=pull y p n s := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [pull]
    rw [show p+delta+1=p+1+delta by omega,per (p+1) (by omega),
      ih (p+1) (fun q h=>per q (by omega))]

theorem repeat_image_period {y : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → y (q+p)=y q) (n : Nat) :
    ∀ q,b≤q → y (q+(n*p:Nat))=y q := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro q fit
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact (per (q+(n*p:Nat)) (by omega)).trans (ih q fit)

theorem pair_from_plateau {x : Int→Bool} {b : Int} {p : Nat} (k : Nat)
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q)
    (q : Int) (hq : b-1≤q)
    (finite : ∀ s,run (pull (evol x 1) q p) (k+4) s=run (pull (evol x 1) q p) 4 s) :
    pairAt x (q+(k*p:Nat))=pairAt x q := by
  let y := evol x 1
  let f := pull y q p
  let states := fun n : Nat => pairAt x (q+(n*p:Nat))
  have chain (n : Nat) : f (states (n+1))=states n := by
    change pull y q p (pairAt x (q+((n+1)*p:Nat)))=pairAt x (q+(n*p:Nat))
    have same := pull_shift y q (n*p:Nat) p (pairAt x (q+((n+1)*p:Nat)))
      (fun r hr=>repeat_image_period per n r (by omega))
    rw [←same,show q+((n+1)*p:Nat)=q+(n*p:Nat)+p by
      rw [Nat.succ_mul,Int.natCast_add,Int.add_assoc]]
    exact pull_actual x (q+(n*p:Nat)) p
  simpa [states] using backward_period f states k finite chain 0

theorem no01_plateau :
    ∀ (a₀ a₁ b₀ b₁ c₀ c₁ s₀ s₁ : Bool),
      (a₀,a₁) ≠ (false,true) → (b₀,b₁) ≠ (false,true) → (c₀,c₁) ≠ (false,true) →
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 6 (s₀,s₁) =
      run (choose (a₀,a₁) (b₀,b₁) (c₀,c₁) (c₀,c₁)) 4 (s₀,s₁) := by
  decide +kernel

theorem plateau_of_white (f : Pair→Pair) (same : f (true,false)=f (true,true))
    (excludes : ∀ s,f s≠(false,true)) (s : Pair) : run f 6 s=run f 4 s := by
  let a := f (false,false)
  let b := f (false,true)
  let c := f (true,false)
  have tab : choose a b c c=f := by
    funext q
    obtain ⟨q₀,q₁⟩ := q
    cases q₀ <;> cases q₁ <;> try rfl
    exact same
  rcases s with ⟨s₀,s₁⟩
  rw [←tab]
  exact no01_plateau a.1 a.2 b.1 b.2 c.1 c.2 s₀ s₁ (excludes _) (excludes _) (excludes _)

theorem pull_white_range {y : Int→Bool} {a : Int} (white : y (a+1)=false)
    (n : Nat) (s : Pair) : pull y a (n+1) s≠(false,true) := by
  rw [pull,white]
  obtain ⟨l,r⟩ := pull y (a+1) n s
  cases l <;> cases r <;> decide

/-- A white bit in the periodic image eliminates the three-cycles.
The entire right ancestor has period 2p, including the expanded boundary. -/
theorem preimage_period_double {x : Int→Bool} {b : Int} {p : Nat}
    (per : ∀ q,b≤q → evol x 1 (q+p)=evol x 1 q)
    (white : ∃ r,b≤r ∧ evol x 1 r=false) :
    ∀ q,b-1≤q → x (q+(2*p:Nat))=x q := by
  cases p with
  | zero => simp
  | succ p =>
    intro q fit
    obtain ⟨r,rfit,wr⟩ := white
    let n := (q-(r-1)).toNat
    let a : Int := r-1+(n*(p+1):Nat)
    have ahead : q≤a := by
      have size := Nat.le_mul_of_pos_right n (show 0<p+1 by omega)
      have cast : ((n*(p+1):Nat):Int)=(n:Int)*((p:Int)+1) := by simp
      have exactSize : (n:Int)≤(n:Int)*((p:Int)+1) := by
        rw [←cast]
        exact Int.ofNat_le.mpr size
      dsimp [a,n] at exactSize ⊢
      omega
    have zero : evol x 1 (a+1)=false := by
      rw [show a+1=r+(n*(p+1):Nat) by dsimp [a]; omega,
        repeat_image_period per n r rfit,wr]
    have pair := pair_from_plateau 2 per a (by omega)
      (plateau_of_white _ (pull_collision (evol x 1) a p) (pull_white_range zero p))
    let d := (a-q).toNat
    let δ : Nat := 2*(p+1)
    have reach : q+d=a := by dsimp [d]; omega
    have lhs := pull_actual x (q+δ) d
    rw [show q+(δ:Int)+d=a+δ by omega,pair,
      pull_shift (evol x 1) q δ d (pairAt x a)
        (fun u hu=>repeat_image_period per 2 u (by omega)),
      ←reach,pull_actual x q d] at lhs
    exact (congrArg Prod.fst lhs).symm

def blackRetreat (s : Pair) : Pair := (Bool.xor true (s.1||s.2),s.1)

theorem black_plateau : ∀ a b : Bool,
    run blackRetreat 7 (a,b)=run blackRetreat 4 (a,b) := by decide +kernel

theorem black_image_period_three {x : Int→Bool} {b : Int}
    (black : ∀ q,b≤q → evol x 1 q=true) :
    ∀ q,b-1≤q → x (q+3)=x q := by
  intro q fit
  have per (r : Int) (h : b≤r) : evol x 1 (r+(1:Nat))=evol x 1 r := by
    rw [black _ (by omega),black r h]
  have map : pull (evol x 1) q 1=blackRetreat := by
    funext s
    simp only [pull,blackRetreat,black (q+1) (by omega)]
  have pair := pair_from_plateau 3 per q fit (fun s=>by
    rw [map]
    exact black_plateau s.1 s.2)
  exact congrArg Prod.fst pair

theorem black_to_white : ∀ d q,evol (fun _ : Int=>true) (d+1) q=false
  | 0, _ => rfl
  | d+1, q => by
    change rule (evol (fun _=>true) (d+1) (q-1))
      (evol (fun _=>true) (d+1) q) (evol (fun _=>true) (d+1) (q+1))=false
    rw [black_to_white d (q-1),black_to_white d q,black_to_white d (q+1)]
    rfl

/-- At positive depth d+1, a completely black right half-line has a
preimage of spatial period dividing 3·2^d on the expanded right half-line. -/
theorem black_image_ancestry {x : Int→Bool} (d : Nat) (b : Int)
    (black : ∀ q,b≤q → evol x (d+1) q=true) :
    ∀ q,b-(d+1:Nat)≤q → x (q+(3*2^d:Nat))=x q := by
  induction d generalizing x b with
  | zero =>
    intro q hq
    exact black_image_period_three black q hq
  | succ d ih =>
    have last (q : Int) (fit : b≤q) : evol (evol x 1) (d+1) q=true := by
      rw [Rule30ZeroBoundaryBarriers.evol_restart,
        show 1+(d+1)=d+1+1 by omega]
      exact black q fit
    have periodic := ih (x:=evol x 1) b last
    have white : ∃ r,b-(d+1:Nat)≤r ∧ evol x 1 r=false := by
      apply Classical.byContradiction
      intro none
      have allBlack (q : Int) (edge : b-(d+1:Nat)≤q) : evol x 1 q=true := by
        cases h : evol x 1 q
        · exact (none ⟨q,edge,h⟩).elim
        · rfl
      let r : Int := b+(d+1:Nat)
      have identical := Rule30LightCone.evol_window (x:=fun _=>true) (x':=evol x 1)
        (t:=d+1) (p:=r) (fun q near _=>allBlack q (by dsimp [r] at near; omega))
      rw [last r (by dsimp [r]; omega),black_to_white] at identical
      contradiction
    intro q fit
    have doubled := preimage_period_double periodic white q (by omega)
    simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using doubled

end Rule30PeriodicRightPreimage

/-! ### From the kit, newer than the verifier's commit (bair82 with OpenAI Codex and ChatGPT): the declarations used from Rule30VacuumGapAncestry -/

namespace Rule30VacuumGapAncestry
open Rule30Realization (evol rule_left)
open Rule30Jen (cell rule)

def Uniform (x : Int → Bool) (l r : Int) (b : Bool) : Prop :=
  ∀ j, l ≤ j → j ≤ r → x j = b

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

end Rule30VacuumGapAncestry

/-! ### From the kit, newer than the verifier's commit (ours): the declarations used from Rule30Settling -/

namespace Rule30Settling
open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30AlternatingPreimageSync (alternate black_tail_sync white_tail_sync)
open Rule30FiniteConfigs (shiftConfig evol_shiftConfig)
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

end Rule30Settling

namespace Rule30Settling
open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30AlternatingPreimageSync (alternate black_tail_sync white_tail_sync)
open Rule30FiniteConfigs (shiftConfig evol_shiftConfig)
open Rule30PeriodicPreimageDepth (modulo_read shift_int depth_cap_global black_then_white)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)
open Rule30VacuumGapAncestry (Uniform white_pair_run_forces_gap white_pair_episode_has_black_slab)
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
      have per : Period x (3*2^n) := fun i =>
        Rule30PeriodicRightPreimage.black_image_ancestry (x:=x) n i
          (fun j _ => h j) i (by omega)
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

end Rule30Settling

namespace Rule30Settling
open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor)
open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (wrap wrap_agrees wrap_period)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30Jen (EventuallyPeriodic)
variable {x y : Row} {r : Int} {t p : Nat}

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

theorem same_left (h : Agrees x y r) (t : Nat) : Agrees (evol x t) (evol y t) (r-t) := by
  intro i l
  exact Rule30LightCone.evol_window (fun j _ u => h j (by omega))

end Rule30Settling

/-! ### From the kit, newer than the verifier's commit (small13999 with Claude): the declarations used from Rule30RightHalfReach -/

namespace Rule30RightHalfReach
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FiniteMaskedJen
open Rule30LeftUnbounded (lcmAll lcmAll_pos dvd_lcmAll)

/-- `S` has the same cells `1, …, n` as `R`. -/
def Agree (n : Nat) (R S : Int → Bool) : Prop := ∀ p : Int, 1 ≤ p → p ≤ n → S p = R p

theorem Agree.refl (n : Nat) (R : Int → Bool) : Agree n R R := fun _ _ _ => rfl

theorem Agree.trans {n m : Nat} {R S Q : Int → Bool} (h : Agree n R S) (nm : n ≤ m) (g : Agree m S Q) : Agree n R Q :=
  fun p h1 hn => (g p h1 (by omega)).trans (h p h1 hn)

/-- A sequence of colors made from a right half; its first `n` colors depend on the first `n` cells. -/
def Causal (f : (Int → Bool) → Nat → Bool) : Prop := ∀ n R S, Agree n R S → ∀ t, t < n → f S t = f R t

/-- Period `P` from tick `T` on. -/
def Beats (f : (Int → Bool) → Nat → Bool) (T P : Nat) (S : Int → Bool) : Prop := ∀ t, T ≤ t → f S (t + P) = f S t

/-- **A trap**: the beginning `R 1, …, R n` forces one period from one tick on, whatever lies beyond. -/
def Trap (f : (Int → Bool) → Nat → Bool) (R : Int → Bool) (n : Nat) : Prop :=
  ∃ T P, 0 < P ∧ ∀ S, Agree n R S → Beats f T P S

end Rule30RightHalfReach

namespace Rule30RightHalfReach
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FiniteMaskedJen
open Rule30LeftUnbounded (lcmAll lcmAll_pos dvd_lcmAll)
variable {f : (Int → Bool) → Nat → Bool} {R S : Int → Bool} {n m : Nat}

/-- **The diagonal construction.** Let `B` be a family of beginnings such that beside each of them no tick and period do: some right
half with this beginning breaks the period later, and all its longer beginnings are in `B`. Then every beginning in `B` has a right
half whose colors never repeat. -/
theorem never_of_family (hf : Causal f) {B : (Int → Bool) → Nat → Prop}
    (go : ∀ R n, B R n → ∀ T P, 0 < P → ∃ S, Agree n R S ∧ (∃ t, T ≤ t ∧ f S (t + P) ≠ f S t) ∧ ∀ m, n ≤ m → B S m)
    (h : B R n) : ∃ S, Agree n R S ∧ ¬ EventuallyPeriodic (f S) ∧ ∀ k, ∃ m Q, k ≤ m ∧ Agree m Q S ∧ B Q m := by
  let St := { q : (Int → Bool) × Nat // B q.1 q.2 }
  have step : ∀ (k : Nat) (a : St), ∃ b : St, Agree a.1.2 a.1.1 b.1.1 ∧ a.1.2 < b.1.2 ∧
      ∃ t, k ≤ t ∧ t + lcmAll k < b.1.2 ∧ f b.1.1 (t + lcmAll k) ≠ f b.1.1 t := by
    rintro k ⟨⟨Q, m⟩, hQ⟩
    obtain ⟨S, hS, ⟨t, ht, ne⟩, long⟩ := go Q m hQ k (lcmAll k) (lcmAll_pos k)
    exact ⟨⟨(S, m + (t + lcmAll k) + 1), long _ (by omega)⟩, hS, by simp only; omega, t, ht, by simp only; omega, ne⟩
  let s : Nat → St := fun k => Nat.rec ⟨(R, n), h⟩ (fun k a => Classical.choose (step k a)) k
  have hs : ∀ k, Agree (s k).1.2 (s k).1.1 (s (k + 1)).1.1 ∧ (s k).1.2 < (s (k + 1)).1.2 ∧
      ∃ t, k ≤ t ∧ t + lcmAll k < (s (k + 1)).1.2 ∧ f (s (k + 1)).1.1 (t + lcmAll k) ≠ f (s (k + 1)).1.1 t :=
    fun k => Classical.choose_spec (step k (s k))
  have up : ∀ d k, (s k).1.2 + d ≤ (s (k + d)).1.2 ∧ Agree (s k).1.2 (s k).1.1 (s (k + d)).1.1 := by
    intro d
    induction d with
    | zero => intro k; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    | succ d ih =>
      intro k
      have a := ih k
      have b := hs (k + d)
      exact ⟨by rw [← Nat.add_assoc k d 1]; omega, a.2.trans (by omega) b.1⟩
  let S : Int → Bool := fun p => (s p.toNat).1.1 p
  have lim : ∀ k, Agree (s k).1.2 (s k).1.1 S := by
    intro k p h1 hp
    have size := (up p.toNat 0).1
    rw [Nat.zero_add] at size
    rcases Nat.le_total k p.toNat with l | l
    · obtain ⟨d, hd⟩ := Nat.le.dest l
      show (s p.toNat).1.1 p = _
      rw [← hd]; exact (up d k).2 p h1 hp
    · obtain ⟨d, hd⟩ := Nat.le.dest l
      have := (up d p.toNat).2 p h1 (by omega)
      rw [hd] at this; exact this.symm
  refine ⟨S, lim 0, ?_, fun k => ⟨_, _, ?_, lim k, (s k).2⟩⟩
  · rintro ⟨T, P, hP, per⟩
    obtain ⟨-, -, t, ht, small, ne⟩ := hs (T + P)
    obtain ⟨d, hd⟩ := dvd_lcmAll (T + P) P hP (by omega)
    have same := hf _ _ _ (lim (T + P + 1))
    apply ne
    rw [← same _ small, ← same t (by omega), hd, Nat.mul_comm]
    exact Rule30LeftReset.periodic_iter per d t (by omega)
  · have := (up k 0).1
    rw [Nat.zero_add] at this; omega

/-- **The dichotomy.** Either every beginning can be continued to a trap, or there is a beginning beyond which every longer beginning
can be continued to a right half whose colors never repeat. -/
theorem dichotomy (hf : Causal f) : (∀ R n, ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m) ∨
    ∃ R n, ∀ S m, n ≤ m → Agree n R S → ∃ Q, Agree m S Q ∧ ¬ EventuallyPeriodic (f Q) := by
  by_cases h : ∃ R n, ∀ S m, n ≤ m → Agree n R S → ¬ Trap f S m
  · obtain ⟨R, n, h⟩ := h
    refine .inr ⟨R, n, fun S m nm e => ?_⟩
    obtain ⟨Q, a, b, -⟩ := never_of_family hf (B := fun S m => n ≤ m ∧ Agree n R S) (fun S m hS T P hP => by
      apply Classical.byContradiction
      intro no
      refine h S m hS.1 hS.2 ⟨T, P, hP, fun Q hQ t ht => Classical.byContradiction fun ne => ?_⟩
      exact no ⟨Q, hQ, ⟨t, ht, ne⟩, fun k hk => ⟨by omega, hS.2.trans hS.1 hQ⟩⟩) ⟨nm, e⟩
    exact ⟨Q, a, b⟩
  · refine .inl fun R n => Classical.byContradiction fun no => h ⟨R, n, fun S m nm e t => no ⟨S, m, nm, e, t⟩⟩

/-- **If the colors always repeat, then somewhere one period holds whatever lies beyond**, and such a trap continues every beginning. -/
theorem traps_dense (hf : Causal f) (h : ∀ R, EventuallyPeriodic (f R)) (R : Int → Bool) (n : Nat) :
    ∃ S m, n ≤ m ∧ Agree n R S ∧ Trap f S m :=
  (dichotomy hf).elim (fun g => g R n) fun ⟨R, n, g⟩ =>
    let ⟨Q, _, ne⟩ := g R n (Nat.le_refl n) (.refl n R)
    absurd (h Q) ne

end Rule30RightHalfReach

namespace Rule30RightHalfReach
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30FiniteMaskedJen
open Rule30LeftUnbounded (lcmAll lcmAll_pos dvd_lcmAll)

/-- What the column `c` sees of the right half `R` driven by it: the right neighbor at the white ticks, `true` at the black ones. -/
def seen (c : Nat → Bool) (R : Int → Bool) (t : Nat) : Bool := c t || rh R c t 1

theorem rh_agree {R S : Int → Bool} (c : Nat → Bool) : ∀ (t : Nat) (p : Int), 1 ≤ p → (∀ q, 1 ≤ q → q ≤ p + t → S q = R q) →
    rh S c t p = rh R c t p
  | 0, p, h1, h => h p h1 (by omega)
  | t + 1, p, h1, h => by
    have b := rh_agree c t p h1 fun q a b => h q a (by omega)
    have r := rh_agree c t (p + 1) (by omega) fun q a b => h q a (by omega)
    show rule (if p = 1 then c t else rh S c t (p - 1)) (rh S c t p) (rh S c t (p + 1)) =
      rule (if p = 1 then c t else rh R c t (p - 1)) (rh R c t p) (rh R c t (p + 1))
    rw [b, r]
    by_cases e : p = 1
    · simp [e]
    · have l := rh_agree c t (p - 1) (by omega) fun q a b => h q a (by omega)
      simp [e, l]

theorem causal_seen (c : Nat → Bool) : Causal (seen c) := fun n R S h t ht => by
  unfold seen
  rw [rh_agree c t 1 (by omega) fun q a b => h q a (by omega)]

/-- In a row whose column `0` is `c`, the right half is the one driven by `c`. -/
theorem seen_eq {x : Int → Bool} {c : Nat → Bool} (h : ∀ t, evol x t 0 = c t) (t : Nat) : orCol x 0 t = seen c x t := by
  have e : x = conf x c := unique (fun p hp => ((realize x c).1 p hp).symm) fun t => (h t).trans ((realize x c).2 t).symm
  have one : evol x t 1 = rh x c t 1 := by
    conv => lhs; rw [e]
    rw [evol_conf]; rfl
  show (evol x t 0 || evol x t (0 + 1)) = _
  rw [h t, show (0 : Int) + 1 = 1 from rfl, one]; rfl

/-- If column `0` repeats and what it sees does not, then **no other column repeats**, on either side. -/
theorem only_column {x : Int → Bool} (h0 : EventuallyPeriodic fun t => evol x t 0) (h : ¬ EventuallyPeriodic (orCol x 0)) :
    ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  have right : ¬ EventuallyPeriodic fun t => evol x t (0 + 1) := fun h1 => by
    obtain ⟨T, P, hP, a, b⟩ := common_period h0 h1
    exact h ⟨T, P, hP, fun t ht => by show (_ || _) = (_ || _); rw [a t ht, b t ht]⟩
  have left : ¬ EventuallyPeriodic fun t => evol x t (0 - 1) := fun h1 => by
    obtain ⟨T, P, hP, a, b⟩ := common_period h0 h1
    refine h ⟨T, P, hP, fun t ht => ?_⟩
    have key : ∀ t, orCol x 0 t = xor (evol x (t + 1) 0) (evol x t (0 - 1)) := fun t => by
      rw [evol_left' x t 0]; cases evol x (t + 1) 0 <;> cases orCol x 0 t <;> rfl
    rw [key, key, show t + P + 1 = t + 1 + P by omega, a (t + 1) (by omega), b t ht]
  have west : ∀ m : Nat, ¬ EventuallyPeriodic fun t => evol x t (0 - 1 - (m : Int)) := by
    intro m
    induction m with
    | zero => simpa using left
    | succ m ih =>
      intro hm
      have := between_periodic (by omega) hm h0
      rw [show (0 : Int) - 1 - ((m + 1 : Nat) : Int) + 1 = 0 - 1 - (m : Int) by omega] at this
      exact ih this
  intro j hj hp
  rcases Int.lt_or_gt_of_ne hj with l | l
  · have := west (-j - 1).toNat
    rw [show (0 : Int) - 1 - (((-j - 1).toNat : Nat) : Int) = j by omega] at this
    exact this hp
  · by_cases e : j = 0 + 1
    · rw [e] at hp; exact right hp
    · exact right (between_periodic (by omega) h0 hp)

/-- The mechanism works for the column `c`: whatever the right half, what `c` sees of it repeats. -/
def RightHalfForces (c : Nat → Bool) : Prop := ∀ R, EventuallyPeriodic (seen c R)

theorem evol_move (x : Int → Bool) (T : Nat) (i : Int) (t : Nat) (p : Int) :
    evol (shiftConfig (evol x T) i) t p = evol x (T + t) (p + i) := by
  rw [evol_shiftConfig, Rule30FiniteRoots.evol_add]

/-- **The row of the second case.** If what the repeating column `c` sees of the right half `R` does not repeat, there is a row of Rule 30 with
this right half whose column `0` is `c` from the first tick, while **no other column ever repeats**. -/
theorem fake_row {c : Nat → Bool} (hc : EventuallyPeriodic c) {R : Int → Bool} (h : ¬ EventuallyPeriodic (seen c R)) :
    ∃ x : Int → Bool, (∀ p, 1 ≤ p → x p = R p) ∧ (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  have real := realize R c
  have same : orCol (conf R c) 0 = seen c R := funext fun t => by
    rw [seen_eq real.2]
    unfold seen
    rw [rh_agree c t 1 (by omega) fun q a _ => real.1 q a]
  exact ⟨conf R c, real.1, real.2, only_column (by simpa only [real.2] using hc) (by rwa [same])⟩

/-- **The reach of the mechanism.** For a repeating column `c` exactly one of two things holds: what `c` sees of its right half always
repeats, or some row of Rule 30 has column `0` equal to `c` and no other column that ever repeats. -/
theorem reach {c : Nat → Bool} (hc : EventuallyPeriodic c) : ¬ RightHalfForces c ↔
    ∃ x : Int → Bool, (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := Classical.not_forall.1 h
    obtain ⟨x, -, a, b⟩ := fake_row hc hR
    exact ⟨x, a, b⟩
  · rintro ⟨x, h0, h⟩ all
    obtain ⟨T, P, hP, per⟩ := all x
    obtain ⟨U, Q, hQ, a, b⟩ := common_period hc ⟨T, P, hP, per⟩
    refine h (0 - 1) (by decide) ⟨U, Q, hQ, fun t ht => ?_⟩
    show evol x (t + Q) (0 - 1) = evol x t (0 - 1)
    rw [evol_left' x _ 0, evol_left' x _ 0, h0, h0, seen_eq h0, seen_eq h0, show t + Q + 1 = t + 1 + Q by omega, a (t + 1) (by omega),
      b t ht]

end Rule30RightHalfReach

/-! ### From the kit, newer than the verifier's commit (Mateus Felipe da Silveira Vieira with Claude): the declarations used from Rule30WestwardChains -/

namespace Rule30WestwardChains
open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- Every black run that ends has length at least nine. No condition on the first cell. -/
def Runs (v : Nat → Bool) : Prop :=
  ∀ t, v t = true → v (t + 1) = false → ∃ r, r + 8 = t ∧ ∀ s, s < 9 → v (r + s) = true

/-- `u` starts black, and every black run that ends has length at least nine. -/
structure LongRuns (u : Nat → Bool) : Prop where
  start : u 0 = true
  run : Runs u

/-- `u ∨ (its right neighbor)`: white exactly at the first white tick after a black run. -/
def mask (u : Nat → Bool) : Nat → Bool
  | 0 => true
  | t + 1 => u (t + 1) || !u t

/-- Column `-1` from column `0` and from `column 0 ∨ column 1`. -/
def back (c e : Nat → Bool) (t : Nat) : Bool := xor (c (t + 1)) (e t)

/-- The chain of columns to the left of `u`. -/
def chain (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => u
  | 1 => back u (mask u)
  | j + 2 => back (chain u (j + 1)) fun t => chain u (j + 1) t || chain u j t

/-- Beside a column that reads `v` up to time `s`, the neighbor at a white tick is white after a black tick,
with a black cell behind it, and black after a white tick. The column starts black, or its neighbor is black at
the start. -/
theorem gate_aux {v : Nat → Bool} (hv : Runs v) {x : Int → Bool} {i : Int} {T : Nat}
    (h0 : v 0 = true ∨ evol x T (i + 1) = true) :
    ∀ s, (∀ r, r ≤ s + 1 → evol x (T + r) i = v r) → v (s + 1) = false →
      (v s = true → evol x (T + (s + 1)) (i + 1) = false ∧
        evol x (T + (s + 1)) (i + 2) = true) ∧
      (v s = false → evol x (T + (s + 1)) (i + 1) = true) := by
  have step : ∀ s, evol x (T + s) i = false →
      (evol x (T + s) (i + 1) || evol x (T + s) (i + 2)) = true →
      evol x (T + (s + 1)) (i + 1) = true := by
    intro s hc hor
    show rule (evol x (T + s) (i + 1 - 1)) (evol x (T + s) (i + 1))
      (evol x (T + s) (i + 1 + 1)) = true
    rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega, hc]
    unfold rule
    rw [hor]; rfl
  intro s
  induction s with
  | zero =>
    intro h hw
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨r, hr, _⟩ := hv 0 hb hw
      omega
    · refine step 0 (by rw [h 0 (by omega)]; exact hb) ?_
      have hn := h0.resolve_left (by rw [hb]; decide)
      show (evol x T (i + 1) || evol x T (i + 2)) = true
      rw [hn]; rfl
  | succ s ih =>
    intro h hw
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · obtain ⟨r, hr, hrun⟩ := hv (s + 1) hb hw
      have := Rule30FiniteBlackRuns.nine_black x (T + r) i fun k hk => by
        rw [show T + r + k = T + (r + k) by omega, h (r + k) (by omega)]; exact hrun k hk
      rwa [show T + r + 9 = T + (s + 1 + 1) by omega] at this
    · have ih' := ih (fun r hr => h r (by omega)) hb
      refine step (s + 1) (by rw [h (s + 1) (by omega)]; exact hb) ?_
      cases hs : v s
      · rw [ih'.2 hs]; rfl
      · rw [(ih'.1 hs).2]; simp

/-- **The gate.** Beside a column that reads `v` up to time `s`, `column ∨ neighbor` is `mask v s`, whatever the
right half. -/
theorem gate {v : Nat → Bool} (hv : Runs v) {x : Int → Bool} {i : Int} {T : Nat}
    (h0 : v 0 = true ∨ evol x T (i + 1) = true) (s : Nat)
    (h : ∀ r, r ≤ s → evol x (T + r) i = v r) :
    (evol x (T + s) i || evol x (T + s) (i + 1)) = mask v s := by
  rw [h s (Nat.le_refl s)]
  cases s with
  | zero =>
    show (v 0 || evol x T (i + 1)) = true
    rcases h0 with h0 | h0 <;> rw [h0] <;> simp
  | succ s =>
    show _ = (v (s + 1) || !v s)
    cases hw : v (s + 1)
    · have := gate_aux hv h0 s h hw
      cases hs : v s
      · rw [this.2 hs]; rfl
      · rw [(this.1 hs).1]; rfl
    · rfl

/-- What the reconstruction of column `chain u (j + 1)` uses besides `chain u j`. -/
def behind (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => mask u
  | j + 1 => fun t => chain u (j + 1) t || chain u j t

theorem chain_succ (u : Nat → Bool) : ∀ j t,
    chain u (j + 1) t = xor (chain u j (t + 1)) (behind u j t)
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem mask_periodic {u : Nat → Bool} {P : Nat} (hP : 0 < P) (h0 : u 0 = true)
    (hper : ∀ t, u (t + P) = u t) : ∀ t, mask u (t + P) = mask u t
  | 0 => by
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    have h := hper 0
    rw [Nat.zero_add] at h ⊢
    show (u (Q + 1) || !u Q) = true
    rw [h, h0]; rfl
  | s + 1 => by
    rw [show s + 1 + P = (s + P) + 1 by omega]
    show (u (s + P + 1) || !u (s + P)) = (u (s + 1) || !u s)
    rw [show s + P + 1 = (s + 1) + P by omega, hper, hper]

/-- `(1^a 0^q)^∞`. -/
def blocks (a q : Nat) (t : Nat) : Bool := decide (t % (a + q) < a)

theorem blocks_periodic (a q t : Nat) : blocks a q (t + (a + q)) = blocks a q t := by
  simp [blocks]

theorem blocks_longRuns {a q : Nat} (ha : 9 ≤ a) : LongRuns (blocks a q) := by
  refine ⟨?_, fun t hb hw => ?_⟩
  · show decide (0 % (a + q) < a) = true
    rw [Nat.zero_mod]; exact decide_eq_true (by omega)
  simp only [blocks, decide_eq_true_eq, decide_eq_false_iff_not] at hb hw
  have hP : 0 < a + q := by omega
  have hd := Nat.div_add_mod t (a + q)
  have hlt := Nat.mod_lt t hP
  have hm : t % (a + q) = a - 1 := by
    refine Classical.byContradiction fun hne => hw ?_
    rw [show t + 1 = (t % (a + q) + 1) + (a + q) * (t / (a + q)) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨t - 8, by omega, fun s hs => ?_⟩
  simp only [blocks, decide_eq_true_eq]
  rw [show t - 8 + s = (t % (a + q) - 8 + s) + (a + q) * (t / (a + q)) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

end Rule30WestwardChains

/-!
# Excluded words at the edge of a ring

What a column *sees* of its right neighbor is the neighbor's color at the white ticks of the column. Many repeating words are excluded
by the right half alone: every right half makes what the word sees of it repeat (`Rule30RightHalfReach.RightHalfForces`), and then no
column of a row with a leftmost black cell ends in the word (`Rule30RightHalfReach.excluded`). Such a row is white far to the west.
This module says beside which other left sides the exclusion holds. A *ring* is a row that repeats in space.

* `ring_to_the_west`: if a column and what it sees repeat, then west of some site the whole history repeats in space, from the first
  tick on. `two_columns` is the case of two repeating columns.
* `excluded_needs_ring`: so a row in which a column ends in an excluded word repeats in space far to the west. Beside every other left
  side the exclusion holds.
* `excluded_at_edge`: beside some rings it fails, for every excluded word. A finite change of a ring has the word as a column, next to
  any prescribed cells on the right, and west of some site this change never shows. `trap_at_edge` is the same for a single trap.
* `alone_or_at_edge`: every repeating column is the only one in some row, or stands at the edge of a ring.
* `one_left_side`, `long_runs_at_edge`: if a column starts black, with at least nine cells in every black run that ends, its left half
  is the same beside every right half, and its ring returns after the period of the word.
* `AtEdge.moves`: the ring does not stand still, unless the column becomes constant. `rings_unbounded`: these rings have no largest size.

So the exclusions do not extend to all rows that are rings far to the west, nor to all but finitely many spatial periods.

Nothing here excludes a new word, and no column is shown to be of the first kind in `alone_or_at_edge`. Left halves that repeat in
space beside single words are in `Rule30EtherWallWitness`, `Rule30PeriodTwoNoFloor` and `Rule30NineTenthsRing`.
-/

namespace Rule30RingEdges

open Rule30Jen Rule30Realization Rule30FiniteMaskedJen Rule30RightHalfReach Rule30Settling
open Rule30FiniteConfigs (shiftConfig between_periodic)
open Rule30FiniteRoots (evol_add)
open Rule30InverseSpatialPeriod (Period)
open Rule30LeftUnbounded (lcmAll lcmAll_pos dvd_lcmAll)
open Rule30PeriodicPreimageDepth (snapshot snapshot_same)
open Rule30WestwardChains (LongRuns behind blocks blocks_longRuns blocks_periodic chain chain_succ gate mask mask_periodic)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

variable {c u : Nat → Bool} {e x y : Row} {T P : Nat}

/-! ### Two repeating columns -/

/-- A column and what it sees of its right neighbor fix all columns to the west. -/
private theorem same_west {z : Row} {i k : Int} (h : ∀ t, evol x t i = evol z t k) (g : ∀ t, orCol x i t = orCol z k t) :
    ∀ (m : Nat) t, evol x t (i - m) = evol z t (k - m) ∧ orCol x (i - m) t = orCol z (k - m) t := by
  intro m
  induction m with
  | zero => simpa using fun t => ⟨h t, g t⟩
  | succ m ih =>
    intro t
    have e : evol x t (i - m - 1) = evol z t (k - m - 1) := by rw [evol_left', evol_left', (ih (t + 1)).1, (ih t).2]
    rw [show i - ((m + 1 : Nat) : Int) = i - m - 1 by omega, show k - ((m + 1 : Nat) : Int) = k - m - 1 by omega]
    refine ⟨e, ?_⟩
    show (_ || evol x t (i - m - 1 + 1)) = (_ || evol z t (k - m - 1 + 1))
    rw [e, Int.sub_add_cancel, Int.sub_add_cancel, (ih t).1]

/-- A ring to the west. Let column `i`, and what it sees of its right neighbor, have the period `P` from tick `T` on. Then all columns
to the west have it, and west of some site the whole history repeats in space, from the first tick on. The site is at most `4 ^ (T + P)`
cells away, and the repetition is no longer than that. -/
theorem ring_to_the_west {i : Int} (pos : 0 < P) (h : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (g : ∀ t, T ≤ t → orCol x i (t + P) = orCol x i t) : (∀ j, j ≤ i → ∀ t, T ≤ t → evol x (t + P) j = evol x t j) ∧
      ∃ (n : Nat) (r : Int), (0 < n ∧ n ≤ 4 ^ (T + P) ∧ i ≤ r + (4 ^ (T + P) : Nat)) ∧
        ∀ j, j ≤ r → ∀ t, evol x t (j - n) = evol x t j := by
  have beat (j : Int) (hj : j ≤ i) (t : Nat) (ht : T ≤ t) : evol x (t + P) j = evol x t j := by
    have move (s : Nat) : T + P + s = T + s + P := by omega
    have := (same_west (x := evol x (T + P)) (z := evol x T) (i := i) (k := i)
      (fun s => by rw [evol_add, evol_add, move]; exact h _ (by omega))
      (fun s => by unfold orCol; rw [evol_add, evol_add, move]; exact g _ (by omega)) (i - j).toNat (t - T)).1
    rwa [evol_add, evol_add, move, show T + (t - T) = t by omega, show i - ((i - j).toNat : Int) = j by omega] at this
  have early (t : Nat) : ∃ s, s < T + P ∧ ∀ j, j ≤ i → evol x t j = evol x s j := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < T + P
      · exact ⟨t, lt, fun _ _ => rfl⟩
      · obtain ⟨s, lt, same⟩ := ih (t - P) (by omega)
        refine ⟨s, lt, fun j hj => ?_⟩
        rw [← same j hj, ← beat j hj (t - P) (by omega), show t - P + P = t by omega]
  obtain ⟨a, b, lt, top, same⟩ := pigeonhole (2 * (T + P))
    (fun m => (List.range (2 * (T + P))).map fun r : Nat => evol x (r / 2) (i - m - ((r % 2 : Nat) : Int))) (by intro; simp)
  have two (r : Nat) (hr : r < 2 * (T + P)) :
      evol x (r / 2) (i - a - ((r % 2 : Nat) : Int)) = evol x (r / 2) (i - b - ((r % 2 : Nat) : Int)) := by
    have := congrArg (fun l => l.getD r false) same
    simpa [List.getD_eq_getElem?_getD, hr] using this
  have pair (t : Nat) : evol x t (i - a) = evol x t (i - b) ∧ evol x t (i - a - 1) = evol x t (i - b - 1) := by
    obtain ⟨s, lt, same⟩ := early t
    have p := two (2 * s) (by omega)
    have q := two (2 * s + 1) (by omega)
    rw [show 2 * s / 2 = s by omega, show 2 * s % 2 = 0 by omega] at p
    rw [show (2 * s + 1) / 2 = s by omega, show (2 * s + 1) % 2 = 1 by omega] at q
    rw [same _ (by omega), same _ (by omega), same _ (by omega), same _ (by omega)]
    exact ⟨by simpa using p, q⟩
  rw [Nat.pow_mul, show 2 ^ 2 = 4 from rfl] at top
  refine ⟨beat, b - a, i - a - 1, ⟨by omega, by omega, by omega⟩, fun j hj t => ?_⟩
  have := (same_west (x := x) (z := x) (i := i - a - 1) (k := i - b - 1) (fun t => (pair t).2)
    (fun t => by unfold orCol; rw [(pair t).2, Int.sub_add_cancel, Int.sub_add_cancel, (pair t).1]) (i - a - 1 - j).toNat t).1
  rw [show i - a - 1 - ((i - a - 1 - j).toNat : Int) = j by omega,
    show i - b - 1 - ((i - a - 1 - j).toNat : Int) = j - (b - a : Nat) by omega] at this
  exact this.symm

/-- Two repeating columns. If two columns of a row repeat, then west of some site the whole history repeats in space. -/
theorem two_columns {i j : Int} (ne : i ≠ j) (hi : EventuallyPeriodic fun t => evol x t i) (hj : EventuallyPeriodic fun t => evol x t j) :
    ∃ (n : Nat) (r : Int), 0 < n ∧ ∀ k, k ≤ r → ∀ t, evol x t (k - n) = evol x t k := by
  have main {i j : Int} (lt : i < j) (hi : EventuallyPeriodic fun t => evol x t i) (hj : EventuallyPeriodic fun t => evol x t j) :
      ∃ (n : Nat) (r : Int), 0 < n ∧ ∀ k, k ≤ r → ∀ t, evol x t (k - n) = evol x t k := by
    have next : EventuallyPeriodic fun t => evol x t (i + 1) := by
      by_cases h : j = i + 1
      · rwa [← h]
      · exact between_periodic (by omega) hi hj
    obtain ⟨T, P, pos, a, b⟩ := common_period hi next
    obtain ⟨-, n, r, hn, space⟩ := ring_to_the_west pos a fun t ht => by unfold orCol; rw [a t ht, b t ht]
    exact ⟨n, r, hn.1, space⟩
  rcases Int.lt_or_gt_of_ne ne with lt | lt
  · exact main lt hi hj
  · exact main lt hj hi

/-! ### Excluded words -/

/-- An excluded word needs a ring to the west. Let every right half make what the repeating column `c` sees of it repeat. If a column of
any row is `c` from some tick on, then west of some site the whole history of this row repeats in space. -/
theorem excluded_needs_ring (hc : EventuallyPeriodic c) (h : RightHalfForces c) {i : Int} {T : Nat} (col : ∀ t, evol x (T + t) i = c t) :
    ∃ (n : Nat) (r : Int), 0 < n ∧ ∀ j, j ≤ r → ∀ t, evol x t (j - n) = evol x t j := by
  let z : Row := shiftConfig (evol x T) i
  have sees (t : Nat) : orCol x i (T + t) = seen c z t := by
    rw [← seen_eq (x := z) fun t => by rw [evol_move, Int.zero_add, col]]
    unfold orCol
    rw [evol_move, evol_move, Int.zero_add, show (0 : Int) + 1 + i = i + 1 by omega]
  obtain ⟨U, P, pos, a, b⟩ := common_period hc (h z)
  have later (t : Nat) (ht : T + U ≤ t) : ∃ s, U ≤ s ∧ t = T + s ∧ t + P = T + (s + P) := ⟨t - T, by omega, by omega, by omega⟩
  obtain ⟨-, n, r, hn, space⟩ := ring_to_the_west (x := x) (i := i) (T := T + U) pos
    (fun t ht => by obtain ⟨s, hs, p, q⟩ := later t ht; rw [q, p, col, col]; exact a s hs)
    fun t ht => by obtain ⟨s, hs, p, q⟩ := later t ht; rw [q, p, sees, sees]; exact b s hs
  exact ⟨n, r, hn.1, space⟩

/-- The column `c` stands at the edge of a ring: the row `y` is a finite change of the ring `e`, and it has the column `c` at site `0`. West of
some site the change never shows. From tick `T` on `e` and all columns of `y` up to site `0` have the period `P` in time. -/
structure AtEdge (c : Nat → Bool) (e y : Row) (T P : Nat) : Prop where
  space : ∃ n, 0 < n ∧ n ≤ 4 ^ (T + P) ∧ Period e n
  pos : 0 < P
  time : evol e (T + P) = evol e T
  change : y ≠ e ∧ ∃ b : Int, ∀ i, b < i → y i = e i
  west : ∃ a : Int, ∀ i, i ≤ a → ∀ t, evol y t i = evol e t i
  column : ∀ t, evol y t 0 = c t
  beat : ∀ i, i ≤ 0 → ∀ t, T ≤ t → evol y (t + P) i = evol y t i

private theorem orCol_conf (R : Int → Bool) (c : Nat → Bool) (t : Nat) : orCol (conf R c) 0 t = seen c R t :=
  (seen_eq (realize R c).2 t).trans (causal_seen c (t + 1) R _ (fun p h _ => (realize R c).1 p h) t (by omega))

/-- A trap gives an edge. Let `c` have the period `P` from tick `T` on, and let the cells `1, …, m` of `S` force this period on what `c`
sees of the right half, whatever lies beyond them. Then `c` stands at the edge of a ring, next to these cells. -/
theorem trap_at_edge {S : Int → Bool} {m : Nat} (pos : 0 < P) (hc : ∀ t, T ≤ t → c (t + P) = c t)
    (trap : ∀ R, Agree m S R → Beats (seen c) T P R) : ∃ e y, AtEdge c e y T P ∧ Agree m S y := by
  have deaf (R : Int → Bool) (hR : Agree (max m (T + P)) S R) (t : Nat) : seen c R t = seen c S t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < T + P
      · exact causal_seen c (T + P) S R (fun p a b => hR p a (by omega)) t lt
      · have a := trap R (fun p a b => hR p a (by omega)) (t - P) (by omega)
        have b := trap S (.refl m S) (t - P) (by omega)
        rw [show t - P + P = t by omega] at a b
        rw [a, b, ih _ (by omega)]
  obtain ⟨beat, n, r, ⟨hn, size, -⟩, space⟩ := ring_to_the_west (x := conf S c) (i := 0) pos (by simpa only [(realize S c).2] using hc)
    fun t ht => by rw [orCol_conf, orCol_conf]; exact trap S (.refl m S) t ht
  let e := repeatWest (conf S c) r n
  have pe : Period e n := repeat_period _ r n
  have half (t : Nat) : Agrees (evol (conf S c) t) (repeatWest (evol (conf S c) t) r n) r := repeat_agrees hn fun j hj => by
    have := space (j + n) hj t
    rw [Int.add_sub_cancel] at this; exact this.symm
  have whole (t : Nat) : Agrees (evol (conf S c) t) (evol e t) r := by
    rw [← periodic_unique (r := r - t) hn hn (repeat_period _ r n) (evol_shift_all pe t) fun j hj =>
      (half t j (by omega)).symm.trans (same_left (half 0) t j hj)]
    exact half t
  let M : Int := max m (T + P)
  let R : Int → Bool := fun p => if p ≤ M then S p else if p = M + 1 then !e p else e p
  have right (p : Int) (hp : 1 ≤ p) : conf R c p = R p := (realize R c).1 p hp
  have same (i : Int) (hi : i ≤ 0) (t : Nat) : evol (conf R c) t i = evol (conf S c) t i := by
    have := (same_west (x := conf R c) (z := conf S c) (i := 0) (k := 0) (fun t => by rw [(realize R c).2, (realize S c).2])
      (fun t => by rw [orCol_conf, orCol_conf, deaf R fun p _ hp => ite_eq_left (by omega)]) (-i).toNat t).1
    rwa [show 0 - ((-i).toNat : Int) = i by omega] at this
  refine ⟨e, conf R c, ⟨⟨n, hn, size, pe⟩, pos, ?_, ⟨fun h => ?_, M + 1, fun i hi => ?_⟩,
    ⟨min r 0, fun i hi t => (same i (by omega) t).trans (whole t i (by omega))⟩, (realize R c).2, fun i hi t ht => ?_⟩,
    fun p h1 hp => (right p h1).trans (ite_eq_left (by omega))⟩
  · refine periodic_unique (r := min r 0) hn hn (evol_shift_all pe _) (evol_shift_all pe _) fun j hj => ?_
    rw [← whole (T + P) j (by omega), ← whole T j (by omega), beat j (by omega) T (Nat.le_refl T)]
  · have := congrFun h (M + 1)
    rw [right _ (by omega)] at this
    simp [R, show ¬ M + 1 ≤ M by omega] at this
  · rw [right _ (by omega)]
    simp [R, show ¬ i ≤ M by omega, show i ≠ M + 1 by omega]
  · rw [same i hi, same i hi]
    exact beat i hi t ht

/-- An excluded word stands at the edge of a ring, next to any prescribed cells `1, …, m`. -/
theorem excluded_at_edge (hc : EventuallyPeriodic c) (h : RightHalfForces c) (S : Int → Bool) (m : Nat) :
    ∃ e y T P, AtEdge c e y T P ∧ Agree m S y := by
  obtain ⟨S', k, mk, start, T, Q, hQ, trap⟩ := traps_dense (causal_seen c) h S m
  obtain ⟨U, P, hP, per⟩ := hc
  obtain ⟨e, y, edge, more⟩ := trap_at_edge (T := max T U) (Nat.mul_pos hP hQ)
    (fun t ht => by rw [Nat.mul_comm]; exact periodic_mul per Q t (by omega))
    fun R hR t ht => periodic_mul (trap R hR) P t (by omega)
  exact ⟨e, y, _, _, edge, start.trans mk more⟩

/-- Alone, or at the edge of a ring. For every repeating column `c` some row has the column `c` and no other repeating column, or `c`
stands at the edge of a ring. -/
theorem alone_or_at_edge (hc : EventuallyPeriodic c) :
    (∃ x : Row, (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j) ∨ ∃ e y T P, AtEdge c e y T P := by
  by_cases h : RightHalfForces c
  · obtain ⟨e, y, T, P, h, -⟩ := excluded_at_edge hc h (fun _ => false) 0
    exact .inr ⟨e, y, T, P, h⟩
  · exact .inl ((reach hc).1 h)

/-- If the column does not become constant, the ring does not stand still. -/
theorem AtEdge.moves (h : AtEdge c e y T P) (hc : ∀ N b, ∃ t, N ≤ t ∧ c t ≠ b) : evol e (T + 1) ≠ evol e T := by
  intro still
  obtain ⟨a, west⟩ := h.west
  have fixed (s : Nat) : evol e (T + s) = evol e T := by
    induction s with
    | zero => rfl
    | succ s ih => rw [← Nat.add_assoc, ← evol_add, ih, evol_add, still]
  have const (t : Nat) (ht : T ≤ t) : evol y t a = evol e T a := by
    rw [west a (Int.le_refl a), ← fixed (t - T), show T + (t - T) = t by omega]
  rcases (has_iff y).1 ⟨_, _, T, const⟩ with ⟨k, s⟩ | ⟨s, dead⟩
  · obtain ⟨N, hN⟩ := striped_site s 0
    obtain ⟨t, ht, ne⟩ := hc N _
    exact ne ((h.column t).symm.trans (hN t ht))
  · obtain ⟨t, ht, ne⟩ := hc s false
    exact ne ((h.column t).symm.trans (white_from dead ht 0))

/-! ### Columns with long black runs -/

/-- What a column with long black runs sees of its right neighbor does not depend on the right half. -/
private theorem orCol_mask (hu : LongRuns u) (col : ∀ t, evol x t 0 = u t) (t : Nat) : orCol x 0 t = mask u t := by
  have := gate hu.run (x := x) (i := 0) (T := 0) (.inl hu.start) t fun r _ => by rw [Nat.zero_add]; exact col r
  rwa [Nat.zero_add] at this

private theorem seen_mask (hu : LongRuns u) (R : Int → Bool) (t : Nat) : seen u R t = mask u t :=
  (orCol_conf R u t).symm.trans (orCol_mask hu (realize R u).2 t)

/-- One left side for every right side. Let `u` start black, with at least nine cells in every black run that ends. A row has the column
`u` exactly if its cells `0, -1, -2, …` are the starts of the chain of `u`. -/
theorem one_left_side (hu : LongRuns u) : (∀ t, evol x t 0 = u t) ↔ ∀ j : Nat, x (-j) = chain u j 0 := by
  have reads {z : Row} (col : ∀ t, evol z t 0 = u t) (j : Nat) : ∀ t, evol z t (-j) = chain u j t ∧ orCol z (-j) t = behind u j t := by
    induction j with
    | zero => exact fun t => ⟨col t, orCol_mask hu col t⟩
    | succ j ih =>
      intro t
      have e : evol z t (-j - 1) = chain u (j + 1) t := by rw [evol_left', chain_succ, (ih (t + 1)).1, (ih t).2]
      rw [show -((j + 1 : Nat) : Int) = -j - 1 by omega]
      refine ⟨e, ?_⟩
      show (_ || evol z t (-j - 1 + 1)) = _
      rw [e, Int.sub_add_cancel, (ih t).1]; rfl
  refine ⟨fun h j => (reads h j 0).1, fun h => ?_⟩
  have : conf x u = x := funext fun p => by
    by_cases hp : 1 ≤ p
    · exact (realize x u).1 p hp
    · have a := (reads (realize x u).2 (-p).toNat 0).1
      rw [← h, show -((-p).toNat : Int) = p by omega] at a
      exact a
  rw [← this]
  exact (realize x u).2

/-- If such a `u` has the period `P`, it stands at the edge of a ring that returns after `P` ticks, from the first tick on and next to any
prescribed cells `1, …, m`. -/
theorem long_runs_at_edge (hu : LongRuns u) (pos : 0 < P) (per : ∀ t, u (t + P) = u t) (S : Int → Bool) (m : Nat) :
    ∃ e y, AtEdge u e y 0 P ∧ Agree m S y :=
  trap_at_edge pos (fun t _ => per t) fun R _ t _ => by rw [seen_mask hu, seen_mask hu]; exact mask_periodic pos hu.start per t

/-- Rings without a largest size. For every `B` some excluded word stands at the edge of a ring whose spatial periods are all larger
than `B`. -/
theorem rings_unbounded (B : Nat) : ∃ c e y P, RightHalfForces c ∧ AtEdge c e y 0 P ∧ ∀ n, 0 < n → Period e n → B < n := by
  have big := lcmAll_pos (2 ^ B)
  obtain ⟨L, hL⟩ : ∃ L, L = 10 * lcmAll (2 ^ B) := ⟨_, rfl⟩
  have long : LongRuns (blocks L 1) := blocks_longRuns (by omega)
  obtain ⟨e, y, h, -⟩ := long_runs_at_edge long (by omega) (blocks_periodic L 1) (fun _ => false) 0
  refine ⟨_, e, y, _, fun R => ⟨0, L + 1, by omega, fun t _ => ?_⟩, h, fun n hn pe => Classical.byContradiction fun le => ?_⟩
  · rw [seen_mask long, seen_mask long]
    exact mask_periodic (by omega) long.start (blocks_periodic L 1) t
  have ret : evol e (L + 1) = e := (congrArg (evol e) (Nat.zero_add _)).symm.trans h.time
  have mul (d k : Nat) (hk : evol e d = e) : evol e (d * k) = e := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← evol_add, ih, hk]
  obtain ⟨a, b, lt, top, same⟩ := pigeonhole n (snapshot e n) (by intro; simp [snapshot])
  have same := snapshot_same hn pe same
  have back : evol e (b - a) = e := by
    have big : a ≤ (L + 1) * a := Nat.le_mul_of_pos_left a (by omega)
    have := congrArg (fun z => evol z ((L + 1) * a - a)) same
    simp only [evol_add] at this
    rw [show a + ((L + 1) * a - a) = (L + 1) * a by omega, mul _ _ ret, show b + ((L + 1) * a - a) = (L + 1) * a + (b - a) by omega,
      ← evol_add, mul _ _ ret] at this
    exact this.symm
  obtain ⟨k, hk⟩ : b - a ∣ L := hL ▸ Nat.dvd_trans
    (dvd_lcmAll _ _ (by omega) (Nat.le_trans (by omega : b - a ≤ 2 ^ n) (Nat.pow_le_pow_right (by decide) (by omega)))) (Nat.dvd_mul_left _ _)
  refine h.moves (fun N b => ?_) ?_
  · have read (r : Nat) (hr : r < L + 1) : blocks L 1 (r + N * (L + 1)) = decide (r < L) := by
      rw [blocks, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have far : N ≤ N * (L + 1) := Nat.le_mul_of_pos_right N (by omega)
    cases b
    · exact ⟨0 + N * (L + 1), by omega, by rw [read 0 (by omega)]; simp; omega⟩
    · exact ⟨L + N * (L + 1), by omega, by rw [read L (by omega)]; simp⟩
  · have := mul _ k back
    rw [← hk] at this
    rw [← evol_add, this] at ret
    exact ret

end Rule30RingEdges

end Rule30Submission
