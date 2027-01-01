import Ruliology.CellularAutomata.Rule30FiniteConfigs
import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30RingOrbits
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### From the kit, newer than the verifier's commit (ours): the declarations used from Rule30GateTrapWords -/

namespace Rule30GateTrapWords
set_option Elab.async false

/-- A list of codes as a bitmap: bit `n` is set for each code `n` of the list. -/
def maskN : List Nat → Nat
  | [] => 0
  | n :: rest => 2 ^ n ||| maskN rest

theorem maskN_spec : ∀ (L : List Nat) (n : Nat), (maskN L).testBit n = true → n ∈ L
  | [], n, h => by simp [maskN] at h
  | m :: rest, n, h => by
    simp only [maskN, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_two_pow] at h
      have e : m = n := by simpa using h
      subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (maskN_spec rest n h)

end Rule30GateTrapWords

/-! ### From the kit, newer than the verifier's commit (Troy Lowry with OpenAI Codex): the declarations used from Rule30InverseSpatialPeriod -/

namespace Rule30InverseSpatialPeriod
open Rule30Jen Rule30Realization

abbrev Row := Int → Bool

def Period (x : Row) (p : Nat) : Prop := ∀ j, x (j + p) = x j

end Rule30InverseSpatialPeriod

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

/-! ### From the kit, newer than the verifier's commit (bair82 with Gemini and ChatGPT): the declarations used from Rule30NineStepQuadruple -/

namespace Rule30NineStepQuadruple
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)

/-- Pack `L` consecutive cells `x i, x (i+1), ..., x (i+L-1)` LSB-first into an `L`-bit `Nat`. -/
def packBits (x : Int → Bool) (i : Int) : Nat → Nat
  | 0 => 0
  | L + 1 => packBits x i L + (if x (i + (L : Int)) then 2 ^ L else 0)

theorem packBits_lt (x : Int → Bool) (i : Int) (L : Nat) :
    packBits x i L < 2 ^ L := by
  induction L with
  | zero => unfold packBits; decide
  | succ L ih =>
    unfold packBits
    rw [Nat.pow_succ]
    cases x (i + (L : Int)) <;> simp <;> omega

theorem testBit_packBits_ge (x : Int → Bool) (i : Int) (L j : Nat) (hj : L ≤ j) :
    (packBits x i L).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (packBits_lt x i L) (Nat.pow_le_pow_right (by decide) hj)

theorem testBit_packBits (x : Int → Bool) (i : Int) (L j : Nat) (hj : j < L) :
    (packBits x i L).testBit j = x (i + (j : Int)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    unfold packBits
    have hlt := packBits_lt x i L
    by_cases hjL : j = L
    · subst j
      cases hx : x (i + (L : Int))
      · simp [testBit_packBits_ge x i L L (Nat.le_refl L)]
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hlt]
        rfl
    · have hjlt : j < L := by omega
      cases hx : x (i + (L : Int))
      · simp [ih hjlt]
      · simp only [↓reduceIte]
        have hpow_L : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by
          rw [← Nat.pow_add, show L - j + j = L by omega]
        have hdiv : (packBits x i L + 2 ^ L) / 2 ^ j =
            packBits x i L / 2 ^ j + 2 ^ (L - j) := by
          rw [hpow_L, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (L - j) % 2 = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show L - j ≠ 0 by omega)
          rw [hq, Nat.pow_succ]; omega
        have hmod : (packBits x i L / 2 ^ j + 2 ^ (L - j)) % 2 =
            (packBits x i L / 2 ^ j) % 2 := by omega
        have htb : (packBits x i L + 2 ^ L).testBit j = (packBits x i L).testBit j := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
        rw [htb, ih hjlt]

/-- Bitwise 1-step Rule 30 evolution on LSB-packed bits. -/
def evolBits (w : Nat) : Nat :=
  w ^^^ ((w >>> 1) ||| (w >>> 2))

theorem packBits_evol_one (x : Int → Bool) (i : Int) (L : Nat) :
    (evolBits (packBits x i (L + 2))) &&& (2 ^ L - 1) = packBits (evol x 1) (i + 1) L := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  by_cases hj : j < L
  · rw [decide_eq_true hj, Bool.true_and, testBit_packBits (evol x 1) (i + 1) L j hj]
    unfold evolBits
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [testBit_packBits x i (L + 2) j (by omega),
        testBit_packBits x i (L + 2) (1 + j) (by omega),
        testBit_packBits x i (L + 2) (2 + j) (by omega)]
    change xor (x (i + (j : Int))) (x (i + ((1 + j : Nat) : Int)) || x (i + ((2 + j : Nat) : Int))) =
           rule (x (i + 1 + (j : Int) - 1)) (x (i + 1 + (j : Int))) (x (i + 1 + (j : Int) + 1))
    rw [show i + 1 + (j : Int) - 1 = i + (j : Int) by omega,
        show i + 1 + (j : Int) = i + ((1 + j : Nat) : Int) by omega,
        show i + ((1 + j : Nat) : Int) + 1 = i + ((2 + j : Nat) : Int) by omega]
    rfl
  · rw [decide_eq_false hj, Bool.false_and, testBit_packBits_ge (evol x 1) (i + 1) L j (by omega)]

end Rule30NineStepQuadruple

/-! ### From the kit, newer than the verifier's commit (Oncu Kayalar with Antigravity): the declarations used from Rule30SmallWidthFactors -/

namespace Rule30SmallWidthFactors
set_option Elab.async false
set_option autoImplicit false
open Ruliology.CellularAutomata.Rule30Jen (rule allLists mem_allLists length_allLists)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)

/-- Periodic bi-infinite configuration obtained by repeating the lowest `L` bits of `mask`. -/
def ringCfg (L mask : Nat) (i : Int) : Bool :=
  mask.testBit (i % (L : Int)).toNat

end Rule30SmallWidthFactors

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

/-! ### From the kit, newer than the verifier's commit (ours): the declarations used from Rule30Settling -/

namespace Rule30Settling
open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30PeriodicPreimageDepth (modulo_read shift_int)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)

abbrev Row := Rule30InverseSpatialPeriod.Row

def Agrees (x y : Row) (r : Int) : Prop := ∀ i, i ≤ r → x i = y i

end Rule30Settling

namespace Rule30Settling
open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30PeriodicPreimageDepth (modulo_read shift_int)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)
variable {x y : Row} {k r : Int} {p : Nat}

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

end Rule30Settling

namespace Rule30Settling
open Rule30Realization (evol)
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

/-! ### From the kit, newer than the verifier's commit (Trevor Cappallo with Claude): the declarations used from Rule30SuperluminalWaves -/

namespace Rule30SuperluminalWaves
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30LightCone (evol_window evol_flip_leftmost)

theorem evol_shift (x : Int → Bool) (e : Int) (t : Nat) (i : Int) :
    evol (fun q => x (q + e)) t i = evol x t (i + e) :=
  (Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun q => x (q + e)) (x' := x) (d := e)
    (fun _ => rfl) t i).symm

/-- A configuration with period `p` has the same evolution after a shift by a multiple of `p`. -/
theorem evol_periodic {x : Int → Bool} {p : Nat} (hp : ∀ i, x (i + p) = x i) (c : Nat)
    (t : Nat) (i : Int) : evol x t (i + c * p) = evol x t i := by
  have hx : (fun q => x (q + ((c * p : Nat) : Int))) = x := by
    funext q
    induction c generalizing q with
    | zero => simp
    | succ c ih =>
      rw [show q + (((c + 1) * p : Nat) : Int) = (q + p) + ((c * p : Nat) : Int) by
        rw [Nat.add_mul, Nat.one_mul]; push_cast; omega, ih, hp]
  have := evol_shift x ((c * p : Nat) : Int) t i
  rw [hx] at this
  rw [this]
  push_cast
  rfl

end Rule30SuperluminalWaves

/-! ### From the kit, newer than the verifier's commit (ours): the declarations used from Rule30EveryKLine -/

namespace Rule30EveryKLine
open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- One step of rule 30 on the line. -/
def stepLine (c : Int → Bool) : Int → Bool := fun p => rule (c (p - 1)) (c p) (c (p + 1))

theorem evol_succ (x : Int → Bool) (t : Nat) : evol x (t + 1) = stepLine (evol x t) := rfl

end Rule30EveryKLine

/-! ### From the kit, newer than the verifier's commit (Mateo Molina with Gemini, Claude and GPT): the declarations used from Rule30EtherExpansion -/

namespace Rule30EtherExpansion
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30EveryKLine (stepLine evol_succ)

theorem evol_zero_fn (u : Int → Bool) : evol u 0 = u := rfl

def defect (E E' : Int → Bool) (x : Int) : Bool := xor (E' x) (E x)

def ExactRight (R : Int) (D : Int → Bool) : Prop :=
  D R = true ∧ ∀ x : Int, R < x → D x = false

theorem defect_step_law (E E' : Int → Bool) (x : Int) :
    defect (stepLine E) (stepLine E') x =
      xor (defect E E' (x - 1))
        (xor ((xor (E x) (defect E E' x)) || (xor (E (x + 1)) (defect E E' (x + 1))))
             (E x || E (x + 1))) := by
  (try unfold defect); (try unfold stepLine); (try unfold rule)
  cases E (x - 1) <;> cases E' (x - 1) <;> cases E x <;> cases E' x <;>
    cases E (x + 1) <;> cases E' (x + 1) <;> rfl

theorem defect_right_edge_iter (t : Nat) (E E' : Int → Bool) (R0 : Int)
    (hR : ExactRight R0 (defect E E')) :
    ExactRight (R0 + (t : Int)) (defect (evol E t) (evol E' t)) := by
  induction t with
  | zero => simpa [evol_succ, evol_zero_fn] using hR
  | succ t ih =>
    have eR : R0 + ((t + 1 : Nat) : Int) = R0 + (t : Int) + 1 := by omega
    rw [eR]
    refine ⟨?_, ?_⟩
    · (try simp only [evol_succ])
      rw [defect_step_law, show R0 + (t : Int) + 1 - 1 = R0 + (t : Int) by omega,
          ih.1, ih.2 (R0 + (t : Int) + 1) (by omega), ih.2 (R0 + (t : Int) + 1 + 1) (by omega)]
      cases evol E t (R0 + (t : Int) + 1) <;> cases evol E t (R0 + (t : Int) + 1 + 1) <;> rfl
    · intro x hx; (try simp only [evol_succ])
      rw [defect_step_law, ih.2 (x - 1) (by omega), ih.2 x (by omega), ih.2 (x + 1) (by omega)]
      cases evol E t x <;> cases evol E t (x + 1) <;> rfl

end Rule30EtherExpansion

/-! ### From the kit, newer than the verifier's commit (Mateo Molina with Gemini, Claude and GPT): the declarations used from Rule30WallLocking -/

namespace Rule30WallLocking
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30EveryKLine (stepLine evol_succ)
open Rule30EtherExpansion (defect ExactRight evol_zero_fn defect_step_law defect_right_edge_iter)

theorem periodic_mul_nat (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) (n : Nat) (x : Int) :
    u (x + S * (n : Int)) = u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x + S * ((n + 1 : Nat) : Int) = (x + S * (n : Int)) + S by
      rw [Int.natCast_add, Int.mul_add, show S * ((1 : Nat) : Int) = S by simp, Int.add_assoc]]
    rw [h, ih]

theorem periodic_mul_dvd (S1 S2 : Nat) (h12 : S1 ∣ S2) (u : Int → Bool)
    (h : ∀ x, u (x + (S1 : Int)) = u x) :
    ∀ x, u (x + (S2 : Int)) = u x := by
  obtain ⟨k, hk⟩ := h12
  intro x; rw [hk, Int.natCast_mul]
  exact periodic_mul_nat (S1 : Int) u h k x

theorem exists_exactRight_of_bound (x0 B : Int) (D : Int → Bool)
    (hB : ∀ x, B < x → D x = false) (hx0 : D x0 = true) :
    ∃ R : Int, x0 ≤ R ∧ R ≤ B ∧ ExactRight R D := by
  have hxB : x0 ≤ B := by
    by_cases h : x0 ≤ B
    · exact h
    · exfalso; have := hB x0 (by omega); rw [this] at hx0; cases hx0
  have haux : ∀ n : Nat, ∀ b : Int, (∀ x, b < x → D x = false) →
      (∃ x, b - (n : Int) ≤ x ∧ x ≤ b ∧ D x = true) →
      ∃ R, b - (n : Int) ≤ R ∧ R ≤ b ∧ ExactRight R D := by
    intro n; induction n with
    | zero =>
      intro b hb ⟨x, hx1, hx2, hDx⟩
      have hxb : x = b := by omega
      subst hxb; exact ⟨x, by omega, by omega, hDx, hb⟩
    | succ n ih =>
      intro b hb ⟨x, hx1, hx2, hDx⟩
      cases hDb : D b with
      | true => exact ⟨b, by omega, by omega, hDb, hb⟩
      | false =>
        have hb1 : ∀ y, b - 1 < y → D y = false := by
          intro y hy
          by_cases hyb : b < y
          · exact hb y hyb
          · have : y = b := by omega
            subst this; exact hDb
        have hxlt : x ≤ b - 1 := by
          by_cases h : x ≤ b - 1
          · exact h
          · have hxb : x = b := by omega
            rw [hxb, hDb] at hDx; cases hDx
        obtain ⟨R, hR1, hR2, hRex⟩ := ih (b - 1) hb1 ⟨x, by omega, hxlt, hDx⟩
        exact ⟨R, by omega, by omega, hRex⟩
  obtain ⟨R, hR1, hR2, hRex⟩ := haux (B - x0).toNat B hB ⟨x0, by omega, hxB, hx0⟩
  exact ⟨R, by omega, hR2, hRex⟩

end Rule30WallLocking

/-!
# When two columns of a rule 30 history repeat

Jen showed that beside white at most one column of a finite row repeats (`Rule30Jen`). Here the starting
row is any row of the whole line, and a column repeats if it does so from some tick on.

* `repeating_columns`: the repeating columns are none, a single one, all up to some column, or all.
* `two_repeat_iff`: two columns repeat exactly when, from some tick on, a western half-line of the
  history is the history of a spatially periodic row.
* `background_iff`: if the row is a spatially periodic row `e` far to the west, two columns repeat
  exactly when a western half-line of the history becomes and stays that of `e` at the same ticks.

The proof goes as follows. Two repeating columns make every column between them repeat
(`Rule30FiniteConfigs.between_periodic`), and two neighbours with a common period hand it to every
column west of them, because a cell is fixed by the two columns east of it. Among these columns two
neighbouring pairs are equal, so the half-line repeats in space as well. Its row at the onset extends to
a periodic row of the whole line (`Rule30Settling.repeatWest`), and the half-line cannot tell the two
apart. Two periodic rows that agree on a half-line are equal (`Rule30Settling.periodic_unique`), which
names the row.
-/

namespace Rule30TwoColumns

open Rule30Jen Rule30Realization Rule30Settling
open Rule30InverseSpatialPeriod (Period)
open Rule30ZeroBoundaryBarriers (evol_restart)
open Rule30PeriodicPreimageDepth (shift_nat modulo_read)

/-- Column `i` of the history of `y` repeats from some tick on. -/
def Repeats (y : Row) (i : Int) : Prop := EventuallyPeriodic fun t => evol y t i

/-- Two columns of the history of `y` repeat, each with its own period. -/
def TwoRepeat (y : Row) : Prop := ∃ i j, i ≠ j ∧ Repeats y i ∧ Repeats y j

variable {y e : Row}

/-- Two repeating columns give a western half-line of columns with one period and one onset. -/
private theorem TwoRepeat.half (h : TwoRepeat y) :
    ∃ c T P, 0 < P ∧ ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i := by
  have main {i j : Int} (lt : i < j) (a : Repeats y i) (b : Repeats y j) :
      ∃ c T P, 0 < P ∧ ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i := by
    have n : Repeats y (i + 1) := by
      by_cases e : j = i + 1
      · rwa [← e]
      · exact Rule30FiniteConfigs.between_periodic (by omega) a b
    obtain ⟨T, P, pos, u, v⟩ := common_period a n
    refine ⟨i, T, P, pos, fun k hk => ?_⟩
    have := (Rule30FiniteConfigs.periodic_left_all u v (i - k).toNat).1
    rwa [show i - ((i - k).toNat : Int) = k by omega] at this
  obtain ⟨i, j, ne, a, b⟩ := h
  rcases Int.lt_or_gt_of_ne ne with lt | lt
  · exact main lt a b
  · exact main lt b a

/-- If two columns repeat, then every column west of a repeating one repeats. -/
private theorem TwoRepeat.west (h : TwoRepeat y) {j : Int} (hj : Repeats y j) :
    ∀ i, i ≤ j → Repeats y i := by
  obtain ⟨c, T, P, pos, per⟩ := h.half
  have up : ∀ n : Nat, c + n ≤ j → Repeats y (c + n) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨T, P, pos, per _ (by omega)⟩
    | succ n ih =>
      intro hn
      rw [Int.natCast_succ, ← Int.add_assoc]
      by_cases e : c + n + 1 = j
      · rwa [e]
      · exact Rule30FiniteConfigs.between_periodic (k := j) (by omega) (ih (by omega)) hj
  intro i hi
  by_cases le : i ≤ c
  · exact ⟨T, P, pos, per i le⟩
  · have := up (i - c).toNat (by omega)
    rwa [show c + ((i - c).toNat : Int) = i by omega] at this

/-- The repeating columns of a history are none, a single one, all up to some column, or all. -/
theorem repeating_columns (y : Row) :
    (∀ i, ¬ Repeats y i) ∨ (∃ c, ∀ i, Repeats y i ↔ i = c) ∨ (∃ c, ∀ i, Repeats y i ↔ i ≤ c) ∨
      ∀ i, Repeats y i := by
  by_cases none : ∀ i, ¬ Repeats y i
  · exact Or.inl none
  obtain ⟨c, hc⟩ := Classical.not_forall_not.mp none
  refine Or.inr ?_
  by_cases two : TwoRepeat y
  · refine Or.inr ?_
    by_cases all : ∀ i, Repeats y i
    · exact Or.inr all
    obtain ⟨m, hm⟩ := Classical.not_forall.mp all
    have last : ∀ n : Nat, ¬ Repeats y (c + n) → ∃ k, ∀ i, Repeats y i ↔ i ≤ k := by
      intro n
      induction n with
      | zero => intro h; exact absurd (by simpa using hc) h
      | succ n ih =>
        intro h
        by_cases q : Repeats y (c + n)
        · exact ⟨c + n, fun i =>
            ⟨fun r => Classical.byContradiction fun lt => h (two.west r _ (by omega)),
            fun le => two.west q i le⟩⟩
        · exact ih q
    have gt : c < m := Classical.byContradiction fun le => hm (two.west hc m (by omega))
    exact Or.inl (last (m - c).toNat (by rwa [show c + ((m - c).toNat : Int) = m by omega]))
  · exact Or.inl ⟨c, fun i => ⟨fun r => Classical.byContradiction fun ne => two ⟨i, c, ne, r, hc⟩,
      fun e => e ▸ hc⟩⟩

/-- Two neighbouring columns equal to two others from some tick on: so are all columns west of them. -/
private theorem same_west {s n : Int} {T : Nat} (a : ∀ t, T ≤ t → evol y t s = evol y t (s - n))
    (b : ∀ t, T ≤ t → evol y t (s - 1) = evol y t (s - n - 1)) (k : Nat) :
    ∀ t, T ≤ t → evol y t (s - k) = evol y t (s - k - n) ∧
      evol y t (s - k - 1) = evol y t (s - k - n - 1) := by
  induction k with
  | zero => intro t ht; simpa using ⟨a t ht, b t ht⟩
  | succ k ih =>
    intro t ht
    have u := ih t ht
    have v := ih (t + 1) (by omega)
    rw [show s - ((k + 1 : Nat) : Int) = s - k - 1 by omega,
      show s - k - 1 - n = s - k - n - 1 by omega]
    refine ⟨u.2, ?_⟩
    rw [Rule30FiniteConfigs.evol_left y t (s - k - 1),
      Rule30FiniteConfigs.evol_left y t (s - k - n - 1), v.2, u.2,
      show s - k - 1 + 1 = s - (k : Int) by omega, show s - k - n - 1 + 1 = s - k - n by omega, u.1]

/-- A half-line of repeating columns repeats in space as well. -/
private theorem half_space {c : Int} {T P : Nat} (pos : 0 < P)
    (h : ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i) :
    ∃ (d : Int) (n : Nat), d ≤ c ∧ 0 < n ∧ ∀ i, i ≤ d → ∀ t, T ≤ t → evol y t (i - n) = evol y t i := by
  let word (m : Nat) : List Bool :=
    (List.range (2 * P)).map fun r : Nat => evol y (T + r / 2) (c - m - ((r % 2 : Nat) : Int))
  obtain ⟨m, n, lt, _, e⟩ := pigeonhole (2 * P) word (by intro m; simp [word])
  have read (r : Nat) (hr : r < 2 * P) : evol y (T + r / 2) (c - m - ((r % 2 : Nat) : Int)) =
      evol y (T + r / 2) (c - n - ((r % 2 : Nat) : Int)) := by
    have := congrArg (fun l => l.getD r false) e
    simpa [word, List.getD_eq_getElem?_getD, hr] using this
  have all (t : Nat) (ht : T ≤ t) :
      evol y t (c - m) = evol y t (c - n) ∧ evol y t (c - m - 1) = evol y t (c - n - 1) := by
    obtain ⟨s, hs⟩ : ∃ s, s = (t - T) % P := ⟨_, rfl⟩
    have lt : s < P := hs ▸ Nat.mod_lt _ pos
    have move (i : Int) (hi : i ≤ c) : evol y t i = evol y (T + s) i := by
      have w : t = T + s + (t - T) / P * P := by
        have := Nat.mod_add_div (t - T) P
        rw [Nat.mul_comm, ← hs] at this; omega
      conv => lhs; rw [w]
      exact periodic_mul (f := fun t => evol y t i) (h i hi) _ _ (by omega)
    have a := read (2 * s) (by omega)
    have b := read (2 * s + 1) (by omega)
    rw [show 2 * s / 2 = s by omega, show 2 * s % 2 = 0 by omega] at a
    rw [show (2 * s + 1) / 2 = s by omega, show (2 * s + 1) % 2 = 1 by omega] at b
    rw [move _ (by omega), move _ (by omega), move _ (by omega), move _ (by omega)]
    exact ⟨by simpa using a, by simpa using b⟩
  refine ⟨c - m, n - m, by omega, by omega, fun i hi t ht => ?_⟩
  have := (same_west (y := y) (s := c - m) (n := ((n - m : Nat) : Int)) (T := T)
    (fun t ht => by
      rw [show c - (m : Int) - ((n - m : Nat) : Int) = c - n by omega]; exact (all t ht).1)
    (fun t ht => by
      rw [show c - (m : Int) - ((n - m : Nat) : Int) = c - n by omega]; exact (all t ht).2)
    (c - m - i).toNat t ht).1
  rw [show c - (m : Int) - ((c - m - i).toNat : Int) = i by omega] at this
  exact this.symm

/-- Every later row of a spatially periodic row has the same spatial period. This is
`Rule30SuperluminalWaves.evol_periodic` for one period. -/
theorem later_period {n : Nat} (per : Period e n) (t : Nat) : Period (evol e t) n := fun i => by
  simpa using Rule30SuperluminalWaves.evol_periodic per 1 t i

/-- The rows of a spatially periodic row repeat in time. -/
theorem periodic_in_time {n : Nat} (pos : 0 < n) (per : Period e n) :
    ∃ T P, 0 < P ∧ ∀ t, T ≤ t → evol e (t + P) = evol e t := by
  obtain ⟨a, b, lt, _, eq⟩ := pigeonhole n (fun t => (List.range n).map fun r : Nat => evol e t r)
    (by intro; simp)
  have same : evol e b = evol e a := by
    funext i
    have lo := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show (0 : Int) < n by omega)
    have := congrArg (fun l => l.getD (i % n).toNat false) eq
    rw [modulo_read (later_period per b) i, modulo_read (later_period per a) i,
      ← Int.toNat_of_nonneg lo]
    simpa [List.getD_eq_getElem?_getD, show (i % n).toNat < n by omega] using this.symm
  refine ⟨a, b - a, by omega, fun t ht => funext fun i => ?_⟩
  have u := evol_restart e b (t - a) i
  rw [show b + (t - a) = t + (b - a) by omega] at u
  have v := evol_restart e a (t - a) i
  rw [show a + (t - a) = t by omega] at v
  rw [← u, ← v]
  exact congrFun (congrFun (congrArg evol same) (t - a)) i

/-- Two columns of a history repeat exactly when, from some tick on, a western half-line of it is the
history of a spatially periodic row. -/
theorem two_repeat_iff : TwoRepeat y ↔ ∃ (e : Row) (n : Nat) (c : Int) (S : Nat), 0 < n ∧ Period e n ∧
    ∀ t i, i ≤ c → evol y (S + t) i = evol e t i := by
  constructor
  · intro h
    obtain ⟨c0, T, P, pos, per⟩ := h.half
    obtain ⟨c, n, le, hn, space⟩ := half_space pos per
    have pe := repeat_period (evol y T) c n
    have agree : Agrees (evol y T) (repeatWest (evol y T) c n) c := repeat_agrees hn fun i hi => by
      have := space (i + n) hi T (Nat.le_refl _)
      rwa [Int.add_sub_cancel, eq_comm] at this
    refine ⟨_, n, c, T, hn, pe, fun t i hi => ?_⟩
    have far : i - ((t * n : Nat) : Int) ≤ c - t := by
      have := Nat.le_mul_of_pos_right t hn
      omega
    have a := Rule30SuperluminalWaves.evol_periodic pe t t (i - ((t * n : Nat) : Int))
    rw [show i - ((t * n : Nat) : Int) + (t : Int) * n = i by push_cast; omega] at a
    have b := same_left agree t _ far
    have back := shift_nat (f := fun q => evol y (T + t) (-q)) (lo := -c) (p := n)
      (fun q hq => by
        show evol y (T + t) (-(q + n)) = evol y (T + t) (-q)
        rw [show -(q + (n : Int)) = -q - n by omega]
        exact space _ (by omega) _ (by omega)) t (-i) (by omega)
    have back : evol y (T + t) (-(-i + ((t * n : Nat) : Int))) = evol y (T + t) (- -i) := back
    rw [Int.neg_neg, show -(-i + ((t * n : Nat) : Int)) = i - ((t * n : Nat) : Int) by omega] at back
    rw [a, ← b, ← back]
    exact (evol_restart y T t _).symm
  · rintro ⟨e, n, c, S, hn, he, h⟩
    obtain ⟨T, P, pos, per⟩ := periodic_in_time hn he
    have one (i : Int) (hi : i ≤ c) : Repeats y i := by
      refine ⟨S + T, P, pos, fun t ht => ?_⟩
      show evol y (t + P) i = evol y t i
      rw [show t + P = S + (t - S + P) by omega, h _ i hi, per _ (by omega), ← h _ i hi,
        show S + (t - S) = t by omega]
    exact ⟨c, c - 1, by omega, one c (by omega), one _ (by omega)⟩

/-- Let a row be a spatially periodic row `e` far to the west. Two columns of its history repeat exactly
when, from some tick on, a western half-line of it is the history of `e`. -/
theorem background_iff {n : Nat} (pos : 0 < n) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) :
    TwoRepeat y ↔ ∃ (c : Int) (S : Nat), ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  rw [two_repeat_iff]
  constructor
  · rintro ⟨f, m, c, S, hm, pf, h⟩
    have eq : f = evol e S :=
      periodic_unique (r := min c (b - S)) hm pos pf (later_period per S) fun i hi => by
      rw [← same_left west S i (by omega)]
      exact (h 0 i (by omega)).symm
    refine ⟨c, S, fun t ht i hi => ?_⟩
    rw [show t = S + (t - S) by omega, h _ i hi, eq]
    exact evol_restart e S (t - S) i
  · rintro ⟨c, S, h⟩
    refine ⟨evol e S, n, c, S, pos, later_period per S, fun t i hi => ?_⟩
    rw [h _ (by omega) i hi]
    exact (evol_restart e S t i).symm

end Rule30TwoColumns

/-!
# At most one column repeats after a finite change of a periodic row

By Jen's theorem at most one column of the history of a finite row repeats. There the row stands in a
white sea. Here the white sea is replaced by a row `e` of spatial period 1, 2, 3, 4, 5, 6, 8 or 10. A
column repeats if it does so from some tick on. The history of `e` is the undisturbed one, and a cell is
wrong if it differs from it.

* `one_column`: change finitely many cells of `e`, at least one. Then at most one column repeats, unless
  `e` runs into the checkerboard; in that case every column becomes constant.
* `two_columns`: let a row be equal to `e` far to the west, with anything to the east. If two columns of
  its history repeat, then every column does, and each fixed western half-line becomes and stays the
  undisturbed history.

The next four are for a row `e` that does not run into the checkerboard.

* `same_iff`: let the spatial period be 1, 2, 3, 4, 5 or 6, and let a row be equal to `e` far to the
  west, with anything to the east. Two columns of its history repeat exactly when no cell is wrong at
  tick 7.
* `fast_iff`: let a row be equal to `e` at all columns below `a`, with anything from `a` on. Two columns
  of its history repeat exactly when no cell `(t, x)` with `4 * (x - a) + 468 < 5 * t` is wrong.
* `west_of_difference`: if such a cell is wrong, then the wrong cells go west without end, one column in
  three ticks or faster, up to a constant.
* `spreads`: after a finite change of at least one cell the outermost wrong cells of row `N` are at
  least `4 * N / 3` columns apart, up to a constant.

Two examples show the limits.

* `slowest`: after one cell of the row `11100` is flipped, the wrong cells go west no faster than one
  column in three ticks.
* `seven_eleven`: for every multiple of 7 and for every multiple of 11 there is a row that never runs
  into the checkerboard, and yet two columns repeat after one of its cells is flipped.

If two columns repeat, then from some tick on all columns up to some column `c` are right
(`Rule30TwoColumns.background_iff`). Nothing is known of the cells east of `c`. A search keeps every
window that can stand there while the columns up to `c` stay right. Let `e` stay off the checkerboard.
After tick 49 the search finds that column `c + 1` is right after at most three ticks, and column
`c + 5` after at most four. So the right part grows faster than light. But the last changed cell moves
one cell east at every tick and would be overtaken.

At the spatial periods 1 to 6 no wait is needed from tick 7 on. So as soon as the columns up to `c` are
right for good, the whole row is right. The same then holds one tick earlier, and so on back to tick 7.

The speed comes from the same search. Let cell `c` be wrong after six ticks in which all columns up to
`c` were right. Then cell `c - 3` is wrong at most nine ticks later, and the columns up to it were right
until then (`onward`). This step repeats itself.

The search is run on rings of 4, 5, 6, 8 and 10 cells, read as numbers. Spatial periods 9 and 12 stay
open: there suitable cells farther east can hold a wrong cell beside column `c` for many ticks, and no
search of this kind has ended.
-/

namespace Rule30JenPeriodicRows

open Rule30Jen Rule30Realization Rule30Settling Rule30TwoColumns
open Rule30GateTrapWords (maskN maskN_spec)
open Rule30InverseSpatialPeriod (Period)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30NineStepQuadruple (packBits packBits_lt testBit_packBits testBit_packBits_ge evolBits
  packBits_evol_one)
open Rule30SmallWidthFactors (ringCfg)
open Rule30WallLocking (exists_exactRight_of_bound periodic_mul_dvd)

variable {y e r : Row} {c : Int} {L W : Nat}

/-! ### Rows of spatial period `L` as numbers

`packBits r c n` is the number spelled by the `n` cells of `r` from column `c` on, the cell at `c`
lowest. -/

private theorem bit (r : Row) (c : Int) (n k : Nat) :
    (packBits r c n).testBit k = (decide (k < n) && r (c + k)) := by
  by_cases h : k < n
  · rw [testBit_packBits _ _ _ _ h, decide_eq_true h, Bool.true_and]
  · rw [testBit_packBits_ge _ _ _ _ (by omega), decide_eq_false h, Bool.false_and]

private theorem pack_add (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) = packBits r c a + 2 ^ a * packBits r (c + a) b := by
  induction b with
  | zero => simp [packBits]
  | succ b ih =>
    rw [← Nat.add_assoc, packBits, packBits, ih, Nat.mul_add, Nat.add_assoc, Nat.pow_add,
      show c + (a : Int) + b = c + ((a + b : Nat) : Int) by omega]
    split <;> simp

private theorem pack_low (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) % 2 ^ a = packBits r c a := by
  rw [pack_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packBits_lt r c a)]

private theorem pack_high (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) >>> a = packBits r (c + a) b := by
  rw [pack_add, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
    Nat.div_eq_of_lt (packBits_lt r c a), Nat.zero_add]

private theorem pack_round (per : Period r L) (c : Int) (n : Nat) :
    packBits r (c + L) n = packBits r c n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bit, bit, show c + (L : Int) + k = c + k + L by omega, per]

/-- `n` cells of the next row, from the `n + 2` cells above them. -/
private def tick (n x : Nat) : Nat := evolBits x &&& (2 ^ n - 1)

/-- Two copies of a ring of `L` cells side by side, and one more cell. -/
private def copies (L m : Nat) : Nat := m + 2 ^ L * (m + 2 ^ L * (m % 2))

/-- The ring seen from the next column. -/
private def rot (L m : Nat) : Nat := (copies L m >>> 1) % 2 ^ L

/-- One tick of the ring. -/
private def turn (L m : Nat) : Nat := tick L (copies L m >>> (L - 1))

private theorem pack_copies (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits r c (L + (L + 1)) = copies L (packBits r c L) := by
  have one := pack_low r c 1 (L - 1)
  rw [show 1 + (L - 1) = L by omega, show 2 ^ 1 = 2 from rfl] at one
  rw [pack_add, pack_add, pack_round per, pack_round per, pack_round per, ← one]; rfl

private theorem pack_rot (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits r (c + 1) L = rot L (packBits r c L) := by
  have h := pack_high r c 1 (L + L)
  rw [show 1 + (L + L) = L + (L + 1) by omega, pack_copies pos per] at h
  rw [rot, h]
  exact (pack_low _ _ _ _).symm

private theorem pack_turn (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits (evol r 1) c L = turn L (packBits r c L) := by
  have h := pack_high r c (L - 1) (L + 2)
  rw [show L - 1 + (L + 2) = L + (L + 1) by omega, pack_copies pos per] at h
  rw [turn, h, tick, packBits_evol_one, show c + ((L - 1 : Nat) : Int) + 1 = c + L by omega,
    pack_round (later_period per 1)]

private def turns (L : Nat) : Nat → Nat → Nat
  | 0, m => m
  | t + 1, m => turn L (turns L t m)

private theorem pack_turns (pos : 0 < L) (per : Period e L) (t s : Nat) (c : Int) :
    packBits (evol e (t + s)) c L = turns L s (packBits (evol e t) c L) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [turns, ← ih, ← pack_turn pos (later_period per (t + s))]; rfl

/-! ### A search for the next column

Let the columns up to `c` be right, that is, equal to the undisturbed history `e`, and read the
undisturbed row as a ring `m` seen from column `c`. Nothing is known of the cells to the east. A list
holds every number that the `W` cells after column `c` can spell. -/

/-- Column `c` stays right over the next tick: it is black, or the cell after it is right. -/
private def calm (m v : Nat) : Bool := m.testBit 0 || v.testBit 0 == m.testBit 1

/-- The same numbers, each once. Short windows are read off a bitmap, which is quicker. -/
private def once (W : Nat) (l : List Nat) : List Nat :=
  if W ≤ 8 then (List.range (2 ^ W)).filter (maskN l).testBit else l.eraseDups

/-- The windows that can follow those of a list while column `c` stays right. -/
private def slides (W m : Nat) (l : List Nat) : List Nat :=
  once W ((l.filter (calm m)).flatMap fun v =>
    [tick W (m % 2 + 2 * v), tick W (m % 2 + 2 * (v + 2 ^ W))])

/-- Within `F` ticks no window of the list is left. -/
private def dies (L W : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, l => l.isEmpty
  | F + 1, m, l => l.isEmpty || dies L W F (turn L m) (slides W m l)

/-- Keep the windows that have the property `good` for `w` ticks. Those that then have the property
`bad` break column `c` within `F` more ticks. -/
private def held (L W F : Nat) (good bad : Nat → Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, m, l => dies L W F m (l.filter (bad m))
  | w + 1, m, l => held L W F good bad w (turn L m) (slides W m (l.filter (good m)))

private theorem calm_iff (hL : 2 ≤ L) (hW : 0 < W) {t : Nat} (a : evol y t (c - 1) = evol e t (c - 1))
    (b : evol y t c = evol e t c) : evol y (t + 1) c = evol e (t + 1) c ↔
      calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true := by
  unfold calm
  rw [bit, bit, bit, decide_eq_true hW, decide_eq_true (show 0 < L by omega),
    decide_eq_true (show 1 < L by omega)]
  simp only [Int.natCast_zero, Int.add_zero, Bool.true_and, Int.natCast_one]
  show rule (evol y t (c - 1)) (evol y t c) (evol y t (c + 1)) =
    rule (evol e t (c - 1)) (evol e t c) (evol e t (c + 1)) ↔ _
  rw [a, b]
  cases evol e t (c - 1) <;> cases evol e t c <;> cases evol y t (c + 1) <;>
    cases evol e t (c + 1) <;> decide

private theorem maskN_mem {l : List Nat} {n : Nat} (h : n ∈ l) : (maskN l).testBit n = true := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [maskN, Nat.testBit_or, Nat.testBit_two_pow]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · rw [ih h, Bool.or_true]

private theorem once_mem {l : List Nat} {n : Nat} (lt : n < 2 ^ W) (h : n ∈ l) : n ∈ once W l := by
  unfold once
  split
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr lt, maskN_mem h⟩
  · exact List.mem_eraseDups.mpr h

private theorem slides_ok (pos : 0 < L) {t : Nat} {l : List Nat} (b : evol y t c = evol e t c)
    (q : calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true)
    (h : packBits (evol y t) (c + 1) W ∈ l) :
    packBits (evol y (t + 1)) (c + 1) W ∈ slides W (packBits (evol e t) c L) l := by
  have first : packBits (evol y t) c 1 = packBits (evol e t) c L % 2 := by
    have := pack_low (evol e t) c 1 (L - 1)
    rw [show 1 + (L - 1) = L by omega] at this
    rw [show 2 = 2 ^ 1 from rfl, this]
    show 0 + _ = 0 + _
    rw [Int.natCast_zero, Int.add_zero, b]
  have next : packBits (evol y (t + 1)) (c + 1) W = tick W (packBits (evol e t) c L % 2 + 2 *
      (packBits (evol y t) (c + 1) W + 2 ^ W * packBits (evol y t) (c + 1 + W) 1)) := by
    show packBits (evol (evol y t) 1) (c + 1) W = _
    rw [← packBits_evol_one, show W + 2 = 1 + (W + 1) by omega, pack_add, first, pack_add]
    rfl
  refine once_mem (packBits_lt _ _ _) (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨h, q⟩, ?_⟩)
  have z := packBits_lt (evol y t) (c + 1 + W) 1
  rw [next]
  rcases (show packBits (evol y t) (c + 1 + W) 1 = 0 ∨
    packBits (evol y t) (c + 1 + W) 1 = 1 by omega) with z | z <;>
    rw [z] <;> simp

/-- From tick `T` on the columns up to `c` are right. -/
private def Right (y e : Row) (c : Int) (T : Nat) : Prop :=
  ∀ t, T ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i

/-- From tick `T` through tick `U` the columns up to `c` are right. -/
private def Through (y e : Row) (c : Int) (T U : Nat) : Prop :=
  ∀ t, T ≤ t → t ≤ U → ∀ i, i ≤ c → evol y t i = evol e t i

private theorem Through.calm {T U : Nat} (h : Through y e c T U) (hL : 2 ≤ L) (hW : 0 < W) {t : Nat}
    (ht : T ≤ t) (hu : t < U) :
    Rule30JenPeriodicRows.calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true :=
  (calm_iff hL hW (h t ht (by omega) _ (by omega)) (h t ht (by omega) c (Int.le_refl _))).mp
    (h (t + 1) (by omega) hu c (Int.le_refl _))

private theorem dies_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {F t : Nat} {l : List Nat}
    (d : dies L W F (packBits (evol e t) c L) l = true) (h : Through y e c t (t + F)) :
    packBits (evol y t) (c + 1) W ∉ l := by
  induction F generalizing t l with
  | zero => intro m; rw [List.isEmpty_iff.mp d] at m; exact List.not_mem_nil m
  | succ F ih =>
    intro m
    rcases Bool.or_eq_true _ _ ▸ d with d | d
    · rw [List.isEmpty_iff.mp d] at m; exact List.not_mem_nil m
    · rw [← pack_turn (by omega) (later_period per t)] at d
      exact ih (t := t + 1) d (fun s hs he => h s (by omega) (by omega))
        (slides_ok (by omega) (h t (Nat.le_refl _) (by omega) c (Int.le_refl _))
          (h.calm hL hW (Nat.le_refl _) (by omega)) m)

private theorem held_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {good bad : Nat → Nat → Bool}
    {F w t : Nat} {l : List Nat}
    (d : held L W F good bad w (packBits (evol e t) c L) l = true) (h : Through y e c t (t + w + F))
    (g : ∀ s, s < w → good (packBits (evol e (t + s)) c L) (packBits (evol y (t + s)) (c + 1) W) = true)
    (m : packBits (evol y t) (c + 1) W ∈ l) :
    bad (packBits (evol e (t + w)) c L) (packBits (evol y (t + w)) (c + 1) W) ≠ true := by
  induction w generalizing t l with
  | zero => exact fun b => dies_ok hL hW per d h (List.mem_filter.mpr ⟨m, b⟩)
  | succ w ih =>
    rw [held, ← pack_turn (by omega) (later_period per t)] at d
    have := ih (t := t + 1) d (fun s hs he => h s (by omega) (by omega))
      (fun s hs => by rw [show t + 1 + s = t + (s + 1) by omega]; exact g (s + 1) (by omega))
      (slides_ok (by omega) (h t (Nat.le_refl _) (by omega) c (Int.le_refl _))
        (h.calm hL hW (Nat.le_refl _) (by omega)) (List.mem_filter.mpr ⟨m, g 0 (by omega)⟩))
    rwa [show t + 1 + w = t + (w + 1) by omega] at this

/-- The cell after column `c` is wrong. -/
private def off (m v : Nat) : Bool := v.testBit 0 != m.testBit 1

/-- A search that ends makes the next column right, if the columns up to `c` have been right for `w`
ticks. -/
private theorem off_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {F w t : Nat}
    (d : held L W F (fun _ _ => true) off w (packBits (evol e t) c L) (List.range (2 ^ W)) = true)
    (h : Through y e c t (t + w + F)) : evol y (t + w) (c + 1) = evol e (t + w) (c + 1) := by
  have := held_ok hL hW per d h (fun _ _ => rfl) (List.mem_range.mpr (packBits_lt _ _ _))
  rw [off, bit, bit, decide_eq_true hW, decide_eq_true (show 1 < L by omega)] at this
  simpa using this

/-- The ring alternates. -/
private def alters (L m : Nat) : Bool :=
  (List.range L).all fun k => m.testBit ((k + 1) % L) != m.testBit k

/-! ### The rings of 6, 8 and 10 cells -/

/-- `n` rows of a ring, one a tick. -/
private def orbit (L : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m => m :: orbit L n (turn L m)

/-- The cycles on rings of 6, 8 and 10 cells apart from the checkerboard: white; `10001000` and
`11100000` on 8 cells; `1110011100`, `1011100000` and `0101110000` on 10 cells. The cell at the front
column comes first. -/
private def rows (L : Nat) : List Nat :=
  0 :: if L = 8 then orbit 8 8 17 ++ orbit 8 40 7
    else if L = 10 then orbit 10 5 231 ++ orbit 10 15 29 ++ orbit 10 15 58 else []

/-- The checkerboard whose cell at the front column is black. -/
private def board (L : Nat) : Nat := (2 ^ L - 1) / 3

private def known (L : Nat) : Nat := maskN (board L :: 2 * board L :: rows L)

private def reaches (L k : Nat) : Nat → Nat → Bool
  | 0, m => k.testBit m
  | t + 1, m => k.testBit m || reaches L k t (turn L m)

/-- How many ticks the columns up to the front must have been right to make the next cell right. -/
private def need (m : Nat) : Nat :=
  ([(19, 1), (29, 2), (111, 1), (131, 1), (189, 2), (221, 1), (237, 1), (243, 3), (499, 1),
    (549, 1), (627, 1), (643, 1), (973, 1)].lookup m).getD 0

/-- From how many ticks on the next column is right for good. -/
private def wait (L m : Nat) : Nat :=
  if 2 < need (turns L 2 m) then 3 else if 1 < need (turns L 1 m) then 2
  else if 0 < need m then 1 else 0

/-- The waits of `n` columns in a row. -/
private def lag (L : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => wait L m + lag L n (rot L (turns L (wait L m) m))

/-- The entry of `need` for the row three ticks after `m` is right. Three cells to the east decide it,
or eight. -/
private def entry (L m : Nat) : Bool :=
  let w := need (turns L 3 m)
  let p := turns L (3 - w) m
  decide (w ≤ 3) && (held L 3 8 (fun _ _ => true) off w p (List.range (2 ^ 3)) ||
    held L 8 22 (fun _ _ => true) off w p (List.range (2 ^ 8)))

/-- If three cells after column `c` are right for six ticks and then the third of them is wrong, column
`c` is wrong within nine more ticks. Six cells to the east decide it. -/
private def breaks (L m : Nat) : Bool :=
  held L 6 9 (fun m v => v % 8 == (m >>> 1) % 8) (fun m v => v.testBit 2 != m.testBit 3) 6 m
    (List.range (2 ^ 6))

set_option maxRecDepth 100000 in
/-- The cycles are closed, every other row runs into them, and the checkerboard alternates. -/
private theorem cycles : [6, 8, 10].all (fun L =>
    (List.range (2 ^ L)).all (reaches L (known L) 46) &&
    (board L :: 2 * board L :: rows L).all (fun m => (known L).testBit (turn L m)) &&
    (alters L (board L) && alters L (2 * board L))) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every entry is right, and five columns take at most four ticks. -/
private theorem entries : [6, 8, 10].all (fun L =>
    (rows L).all (fun m => entry L m && decide (lag L 5 m ≤ 4))) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Three columns take at most nine ticks. -/
private theorem breaking : [6, 8, 10].all (fun L => (rows L).all (breaks L)) = true := by decide +kernel

private theorem facts (hL : L = 6 ∨ L = 8 ∨ L = 10) :
    (∀ m, m < 2 ^ L → reaches L (known L) 46 m = true) ∧
    (∀ m ∈ board L :: 2 * board L :: rows L, (known L).testBit (turn L m) = true) ∧
    (∀ m ∈ rows L, entry L m = true ∧ lag L 5 m ≤ 4 ∧ breaks L m = true) ∧
    alters L (board L) = true ∧ alters L (2 * board L) = true := by
  have mem : L ∈ [6, 8, 10] := by rcases hL with rfl | rfl | rfl <;> decide
  have h := List.all_eq_true.mp cycles L mem
  have g := List.all_eq_true.mp entries L mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h g
  exact ⟨h.1.1, h.1.2, fun m hm => ⟨(g m hm).1, (g m hm).2,
    List.all_eq_true.mp (List.all_eq_true.mp breaking L mem) m hm⟩, h.2⟩

private theorem alternates (per : Period r L) (alt : alters L (packBits r c L) = true) (pos : 0 < L)
    (i : Int) : r (i + 1) ≠ r i := by
  have lo := Int.emod_nonneg (i - c) (show (L : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (i - c) (show (0 : Int) < L by omega)
  have q := Int.emod_add_ediv_mul (i - c) L
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (i - c) % L := ⟨_, Int.toNat_of_nonneg lo⟩
  have a := Rule30PeriodicPreimageDepth.shift_int per ((i - c) / L) (c + k)
  have b := Rule30PeriodicPreimageDepth.shift_int per ((i - c) / L) (c + k + 1)
  rw [show c + (k : Int) + (i - c) / L * L = i by omega] at a
  rw [show c + (k : Int) + 1 + (i - c) / L * L = i + 1 by omega] at b
  have h := bne_iff_ne.mp (List.all_eq_true.mp alt k (List.mem_range.mpr (by omega)))
  rw [bit, bit, decide_eq_true (Nat.mod_lt _ pos), decide_eq_true (show k < L by omega),
    Bool.true_and, Bool.true_and, ← a] at h
  rw [b]
  by_cases e : k + 1 < L
  · rwa [Nat.mod_eq_of_lt e, Int.natCast_add, ← Int.add_assoc] at h
  · rw [show k + 1 = L by omega, Nat.mod_self] at h
    rwa [show c + (k : Int) + 1 = c + ((0 : Nat) : Int) + L by omega, per]

/-- From tick 46 on, an undisturbed row that never alternates is on one of the cycles, seen from any
column. -/
private theorem late (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 46 ≤ t) (c : Int) :
    packBits (evol e t) c L ∈ rows L := by
  have pos : 0 < L := by omega
  obtain ⟨start, closed, _, alt⟩ := facts hL
  have go : ∀ n t, reaches L (known L) n (packBits (evol e t) c L) = true →
      ∃ s, s ≤ t + n ∧ (known L).testBit (packBits (evol e s) c L) = true := by
    intro n
    induction n with
    | zero => intro t h; exact ⟨t, by omega, h⟩
    | succ n ih =>
      intro t h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ⟨t, by omega, h⟩
      · rw [← pack_turn pos (later_period per t)] at h
        obtain ⟨s, a, b⟩ := ih (t + 1) h
        exact ⟨s, by omega, b⟩
  obtain ⟨s, hs, h⟩ := go 46 0 (start _ (packBits_lt _ _ _))
  have all : ∀ k, (known L).testBit (packBits (evol e (s + k)) c L) = true := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have := closed _ (maskN_spec _ _ ih)
      rwa [← pack_turn pos (later_period per (s + k))] at this
  have m := maskN_spec _ _ (all (t - s))
  rw [show s + (t - s) = t by omega] at m
  obtain ⟨i, hi⟩ := free t
  rcases List.mem_cons.mp m with m | m
  · exact absurd hi (alternates (later_period per t) (m ▸ alt.1) pos i)
  rcases List.mem_cons.mp m with m | m
  · exact absurd hi (alternates (later_period per t) (m ▸ alt.2) pos i)
  · exact m

/-- The next column, one tick at a time. -/
private theorem next_right (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {u : Nat} (hu : 49 ≤ u)
    (h : Through y e c (u - need (packBits (evol e u) c L)) (u + 22)) :
    evol y u (c + 1) = evol e u (c + 1) := by
  have pos : 0 < L := by omega
  have good := ((facts hL).2.2.1 _ (late hL per free (t := u - 3) (by omega) c)).1
  have now := pack_turns pos per (u - 3) 3 c
  rw [show u - 3 + 3 = u by omega] at now
  simp only [entry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← now] at good
  obtain ⟨le, good⟩ := good
  rw [← pack_turns pos per,
    show u - 3 + (3 - need (packBits (evol e u) c L)) = u - need (packBits (evol e u) c L) by
    omega] at good
  have now : u - need (packBits (evol e u) c L) + need (packBits (evol e u) c L) = u := by omega
  rcases good with g | g
  · have := off_ok (by omega) (by decide) per g fun s hs he => h s hs (by omega)
    rwa [now] at this
  · have := off_ok (by omega) (by decide) per g fun s hs he => h s hs (by omega)
    rwa [now] at this

private theorem wait_ok {m s : Nat} (hs : s < 3) (h : wait L m ≤ s) : need (turns L s m) ≤ s := by
  unfold wait at h
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
  · show need m ≤ 0
    (repeat' split at h) <;> omega
  all_goals (repeat' split at h) <;> omega

/-- The next `n` columns become right after their waits. -/
private theorem advance (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) (n : Nat) {c : Int} {T : Nat} (hT : 49 ≤ T)
    {U : Nat} (h : Through y e c T (U + 22*n)) :
    Through y e (c + n) (T + lag L n (packBits (evol e T) c L)) U := by
  have pos : 0 < L := by omega
  induction n generalizing c T with
  | zero => intro t ht he i hi; exact h t ht he i (by omega)
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, m = packBits (evol e T) c L := ⟨_, rfl⟩
    have next : Through y e (c + 1) (T + wait L m) (U + 22*n) := by
      intro t ht he i hi
      by_cases le : i ≤ c
      · exact h t (by omega) (by omega) i le
      rw [show i = c + 1 by omega]
      refine next_right hL per free (by omega) fun s hs hu => h s (Nat.le_trans ?_ hs) (by omega)
      have q := pack_turns pos per T (t - T) c
      rw [show T + (t - T) = t by omega, ← hm] at q
      have small : need (packBits (evol e t) c L) ≤ t - T := by
        by_cases big : 3 ≤ t - T
        · have g := ((facts hL).2.2.1 _ (late hL per free (t := t - 3) (by omega) c)).1
          have now := pack_turns pos per (t - 3) 3 c
          rw [show t - 3 + 3 = t by omega] at now
          simp only [entry, Bool.and_eq_true, decide_eq_true_eq, ← now] at g
          omega
        · rw [q]; exact wait_ok (by omega) (by omega)
      omega
    have := ih (by omega) next
    rw [pack_rot pos (later_period per _), pack_turns pos per, ← hm] at this
    intro t ht he i hi
    rw [lag, ← hm] at ht
    exact this t (by omega) he i (by omega)

private theorem on_ring {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : Period e n) :
    ∃ L, (L = 6 ∨ L = 8 ∨ L = 10) ∧ Period e L := by
  rcases hn with h | h | h
  · exact ⟨6, by decide, periodic_mul_dvd _ _ h _ per⟩
  · exact ⟨8, by decide, periodic_mul_dvd _ _ h _ per⟩
  · exact ⟨10, by decide, periodic_mul_dvd _ _ h _ per⟩

/-- An alternating row is the checkerboard, moved by at most one cell. -/
private theorem stripe (alt : ∀ i, r (i + 1) = !r i) : ∃ k : Int, ∀ i, r i = altZ (i + k) := by
  have two : Period r 2 := fun i => by
    rw [show i + ((2 : Nat) : Int) = i + 1 + 1 by omega, alt, alt, Bool.not_not]
  have one := alt 0
  refine ⟨(r 0).toNat, fun i => ?_⟩
  rw [Rule30PeriodicPreimageDepth.modulo_read two i]
  show r (i % 2) = ((i + _) % 2 == 1)
  cases h : r 0 <;> rw [h] at one <;> rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with m | m <;> rw [m]
  · rw [show (i + ((false.toNat : Nat) : Int)) % 2 = 0 by simpa using m]; exact h
  · rw [show (i + ((false.toNat : Nat) : Int)) % 2 = 1 by simpa using m]; exact one
  · rw [show (i + ((true.toNat : Nat) : Int)) % 2 = 1 by show (i + 1) % 2 = 1; omega]; exact h
  · rw [show (i + ((true.toNat : Nat) : Int)) % 2 = 0 by show (i + 1) % 2 = 0; omega]; exact one

/-- West of a front on the checkerboard every column becomes right, whatever stands to the east. -/
private theorem beside_board {T : Nat} (alt : ∀ i, evol e T (i + 1) = !evol e T i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (c : Int) :
    ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e T i := by
  obtain ⟨k, hk⟩ := stripe alt
  obtain ⟨M, hM⟩ : ∃ M, M = (b - T + k) / 2 := ⟨_, rfl⟩
  refine ⟨T + 9 * (c + k - 2 * M + 1).toNat, fun t ht i hi => ?_⟩
  have h := evol_altZ_shield_and_two_ninths_invasion.2 M (fun p => evol y T (p + -k))
    (fun p hp => by
      show evol y T (p + -k) = altZ p
      rw [same_left west T _ (by omega), hk]; congr 1; omega)
    (c + k - 2 * M + 1).toNat (t - T) (by omega) (i + k) (by omega)
  rw [Rule30SuperluminalWaves.evol_shift, show i + k + -k = i by omega] at h
  rw [hk, ← h]
  have := Rule30ZeroBoundaryBarriers.evol_restart y T (t - T) i
  rw [show T + (t - T) = t by omega] at this
  exact this.symm

/-! ### The first wrong cell -/

/-- A wrong cell comes from a wrong cell in any row above it, at most one column a tick to the east. -/
private theorem above {N u : Nat} (le : N ≤ u) {j : Int} (ne : evol y u j ≠ evol e u j) :
    ∃ i, i ≤ j + (u - N : Nat) ∧ evol y N i ≠ evol e N i := by
  apply Classical.byContradiction
  intro none
  have eq : Agrees (evol y N) (evol e N) (j + (u - N : Nat)) :=
    fun i hi => Classical.byContradiction fun ne => none ⟨i, hi, ne⟩
  have v := same_left eq (u - N) j (by omega)
  rw [Rule30ZeroBoundaryBarriers.evol_restart, Rule30ZeroBoundaryBarriers.evol_restart,
    show N + (u - N) = u by omega] at v
  exact ne v

/-- If the columns up to `c` are right at tick `T` but not through tick `U`, then the first wrong cell
among them is at column `c`. -/
private theorem first {T U : Nat} (start : ∀ i, i ≤ c → evol y T i = evol e T i)
    (no : ¬ Through y e c T U) :
    ∃ u, T < u ∧ u ≤ U ∧ Through y e c T (u - 1) ∧ evol y u c ≠ evol e u c := by
  have short (V : Nat) (hV : V ≤ T) : Through y e c T V := fun t ht hu i hi => by
    rw [show t = T by omega]; exact start i hi
  induction U with
  | zero => exact absurd (short 0 (by omega)) no
  | succ U ih =>
    by_cases le : U + 1 ≤ T
    · exact absurd (short _ le) no
    by_cases h : Through y e c T U
    · refine ⟨U + 1, by omega, Nat.le_refl _, h, fun eq => no fun t ht hu i hi => ?_⟩
      by_cases lt : t ≤ U
      · exact h t ht lt i hi
      rw [show t = U + 1 by omega]
      by_cases at_c : i = c
      · rw [at_c]; exact eq
      · show rule (evol y U (i - 1)) (evol y U i) (evol y U (i + 1)) = rule _ _ _
        rw [h U (by omega) (Nat.le_refl _) _ (by omega), h U (by omega) (Nat.le_refl _) i hi,
          h U (by omega) (Nat.le_refl _) _ (by omega)]
    · obtain ⟨u, a, b, q⟩ := ih h
      exact ⟨u, a, by omega, q⟩

/-- Let the columns up to `c` be right for six ticks and then cell `c` wrong. Cell `c - 3` is wrong
within nine more ticks, and the columns up to it are right until then. -/
private theorem onward (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 46 ≤ t)
    (h : Through y e c t (t + 5)) (ne : evol y (t + 6) c ≠ evol e (t + 6) c) :
    ∃ u, t + 9 ≤ u ∧ u ≤ t + 15 ∧ Through y e (c - 3) t (u - 1) ∧
      evol y u (c - 3) ≠ evol e u (c - 3) := by
  have no : ¬ Through y e (c - 3) t (t + 6 + 9) := by
    intro q
    refine held_ok (by omega) (by decide) per
      ((facts hL).2.2.1 _ (late hL per free ht (c - 3))).2.2 q (fun s hs => ?_)
      (List.mem_range.mpr (packBits_lt _ _ _)) ?_
    · rw [beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, bit, bit]
      by_cases hj : j < 3
      · rw [decide_eq_true (show j < 6 by omega), decide_eq_true (show 1 + j < L by omega),
          h (t + s) (by omega) (by omega) _ (by omega),
          show c - 3 + 1 + (j : Int) = c - 3 + ((1 + j : Nat) : Int) by omega]
      · simp [hj]
    · rw [bit, bit, decide_eq_true (show 2 < 6 by decide), decide_eq_true (show 3 < L by omega),
        show c - 3 + 1 + ((2 : Nat) : Int) = c by omega, show c - 3 + ((3 : Nat) : Int) = c by omega]
      simpa using ne
  obtain ⟨u, a, b, q, w⟩ := first (fun i hi => h t (Nat.le_refl _) (by omega) i (by omega)) no
  refine ⟨u, Classical.byContradiction fun early => ?_, b, q, w⟩
  by_cases le : u ≤ t + 5
  · exact w (h u (by omega) le _ (by omega))
  · obtain ⟨i, hi, ne⟩ := above (N := t + 5) (by omega) w
    exact ne (h _ (by omega) (Nat.le_refl _) i (by omega))

/-- So the first wrong cell goes on west, three columns in at most nine ticks. -/
private theorem march (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {N : Nat} (n : Nat) {t : Nat} {c : Int}
    (hn : N ≤ t + 6 + n) (le : t + 6 ≤ N) (ht : 46 ≤ t) (h : Through y e c t (t + 5))
    (ne : evol y (t + 6) c ≠ evol e (t + 6) c) :
    ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * c + t + 24 := by
  induction n generalizing t c with
  | zero => exact ⟨c, by rwa [show N = t + 6 by omega], by omega⟩
  | succ n ih =>
    obtain ⟨u, h1, h2, h3, w⟩ := onward hL per free ht h ne
    by_cases lt : u ≤ N
    · obtain ⟨i, hi, b⟩ := ih (t := u - 6) (by omega) (by omega) (by omega)
        (fun s hs he => h3 s (by omega) (by omega)) (by rwa [show u - 6 + 6 = u by omega])
      exact ⟨i, hi, by omega⟩
    · obtain ⟨i, hi, ne⟩ := above (N := N) (by omega) w
      exact ⟨i, ne, by omega⟩

/-- From tick 53 on, a wrong cell has another one at least five columns west of it, at most four ticks
earlier or 110 ticks later. -/
private theorem jump (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 53 ≤ t) {x : Int}
    (ne : evol y t x ≠ evol e t x) : ¬ Through y e (x - 5) (t - 4) (t + 110) := by
  intro h
  have := ((facts hL).2.2.1 _ (late hL per free (t := t - 4) (by omega) (x - 5))).2.1
  exact ne (advance hL per free 5 (U := t) (by omega) h t (by omega) (Nat.le_refl _) x (by omega))

/-- The row `y` is `e` at all columns below `a`, with anything from `a` on, and `e` never runs into the
checkerboard. If a cell `(t, x)` with `4 * (x - a) + 468 < 5 * t` is wrong, then at every later tick `N`
some cell at column `x + (t + 315 - N) / 3` or west of it is wrong. -/
theorem west_of_difference {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i)
    {a : Int} (west : ∀ i, i < a → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i)
    {t : Nat} {x : Int} (ne : evol y t x ≠ evol e t x) (behind : 4 * (x - a) + 468 < 5 * (t : Int))
    {N : Nat} (le : t ≤ N) : ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * x + t + 315 := by
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  have edge {t : Nat} {x : Int} (ne : evol y t x ≠ evol e t x) : a ≤ x + t := Int.le_of_not_gt
    fun lt => ne (same_left (r := a - 1) (fun i hi => west i (by omega)) t x (by omega))
  suffices go : ∀ (n t : Nat) (x : Int), x + t < a + n → t ≤ N → evol y t x ≠ evol e t x →
      4 * (x - a) + 468 < 5 * (t : Int) →
      ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * x + t + 315 from
    go (x + t - a + 1).toNat t x (by omega) le ne behind
  intro n
  induction n with
  | zero => intro t x h _ ne _; have := edge ne; omega
  | succ n ih =>
    intro t x h le ne behind
    have := edge ne
    by_cases now : N = t
    · exact ⟨x, by rwa [now], by omega⟩
    by_cases calm : Through y e (x - 5) (t - 4) (t + 1)
    · obtain ⟨u, h1, h2, h3, w⟩ := first (calm (t - 4) (Nat.le_refl _) (by omega))
        (jump hL pL free (by omega) ne)
      have lt : t + 1 < u := Nat.lt_of_not_le fun le => w (calm u (by omega) le _ (Int.le_refl _))
      by_cases hu : u ≤ N
      · obtain ⟨i, hi, b⟩ := march hL pL free (N := N) N (t := u - 6) (c := x - 5) (by omega)
          (by omega) (by omega) (fun s hs he => h3 s (by omega) (by omega))
          (by rwa [show u - 6 + 6 = u by omega])
        exact ⟨i, hi, by omega⟩
      · obtain ⟨i, hi, ne⟩ := above (N := N) (by omega) w
        exact ⟨i, ne, by omega⟩
    · obtain ⟨u, h1, h2, j, hj, w⟩ :
          ∃ u, t - 4 ≤ u ∧ u ≤ t + 1 ∧ ∃ j, j ≤ x - 5 ∧ evol y u j ≠ evol e u j :=
        Classical.byContradiction fun none => calm fun u hu he j hj =>
          Classical.byContradiction fun ne => none ⟨u, hu, he, j, hj, ne⟩
      obtain ⟨i, hi, b⟩ := ih u j (by omega) (by omega) w (by omega)
      exact ⟨i, hi, by omega⟩

/-- In the same setting two columns repeat exactly when none of the cells `(t, x)` with
`4 * (x - a) + 468 < 5 * t` is wrong. -/
theorem fast_iff {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i)
    {a : Int} (west : ∀ i, i < a → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    TwoRepeat y ↔
      ∀ (t : Nat) (x : Int), 4 * (x - a) + 468 < 5 * (t : Int) → evol y t x = evol e t x := by
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  refine (background_iff (b := a - 1) (by omega : 0 < L) pL fun i hi => west i (by omega)).trans
    ⟨fun ⟨c, S, h⟩ t x behind => Classical.byContradiction fun ne => ?_,
      fun fast => ⟨a, 94, fun t ht i hi => fast t i (by omega)⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, N = S + t + (3 * (x - c) + 315).toNat := ⟨_, rfl⟩
  obtain ⟨i, ne, hi⟩ := west_of_difference hn per west free ne behind (N := N) (by omega)
  exact ne (h N (by omega) i (by omega))

/-- The row `e` has spatial period 1, 2, 3, 4, 5, 6, 8 or 10, and `y` is `e` far to the west; nothing is
assumed about the rest of `y`. If two columns of its history repeat, then every column does, and each
fixed western half-line becomes and stays the undisturbed history of `e`. -/
theorem two_columns {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (two : TwoRepeat y) :
    (∀ i, Repeats y i) ∧ ∀ c, ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  have all (c : Int) : ∃ S, Right y e c S := by
    by_cases free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i
    · have fast := (fast_iff hn per (a := b + 1) (fun i hi => west i (by omega)) free).mp two
      exact ⟨(4 * (c - b) + 469).toNat, fun t ht i hi => fast t i (by omega)⟩
    · obtain ⟨T, hT⟩ := Classical.not_forall.mp free
      have alt (i : Int) : evol e T (i + 1) = !evol e T i := Bool.eq_not_of_ne fun h => hT ⟨i, h⟩
      obtain ⟨S, h⟩ := beside_board alt west c
      obtain ⟨S', h'⟩ := beside_board (y := e) (b := 0) alt (fun _ _ => rfl) c
      exact ⟨max S S', fun t ht i hi => (h t (by omega) i hi).trans (h' t (by omega) i hi).symm⟩
  refine ⟨fun i => ?_, all⟩
  obtain ⟨S, h⟩ := all i
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  obtain ⟨T, P, pos, q⟩ := periodic_in_time (by omega) pL
  refine ⟨max S T, P, pos, fun t ht => ?_⟩
  show evol y (t + P) i = evol y t i
  rw [h _ (by omega) i (Int.le_refl _), h _ (by omega) i (Int.le_refl _), q t (by omega)]

/-! ### Spatial periods 1 to 6 -/

/-- If the columns up to `c` are right from now on, column `c + 1` is right now. -/
private def soon (L m : Nat) : Bool :=
  held L 3 8 (fun _ _ => true) off 0 m (List.range (2 ^ 3)) ||
    held L 8 20 (fun _ _ => true) off 0 m (List.range (2 ^ 8))

set_option maxRecDepth 100000 in
/-- After seven ticks this holds for every row of a ring of 4, 5 or 6 cells but the checkerboard. -/
private theorem settled : [4, 5, 6].all (fun L => ((List.range (2 ^ L)).map (turns L 7)).eraseDups.all
    fun m => soon L m || alters L m) = true := by decide +kernel

/-- For a row `e` of spatial period 1, 2, 3, 4, 5 or 6 that never runs into the checkerboard the whole
row is decided at tick 7. Let `y` be `e` far to the west, with anything to the east. Two columns of its
history repeat exactly when the rows of both histories at tick 7 are the same, and so are then all later
ones. -/
theorem same_iff {n : Nat} (hn : n ∣ 4 ∨ n ∣ 5 ∨ n ∣ 6) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    TwoRepeat y ↔ evol y 7 = evol e 7 := by
  obtain ⟨L, hL, pL⟩ : ∃ L, (L = 4 ∨ L = 5 ∨ L = 6) ∧ Period e L := by
    rcases hn with h | h | h
    · exact ⟨4, by decide, periodic_mul_dvd _ _ h _ per⟩
    · exact ⟨5, by decide, periodic_mul_dvd _ _ h _ per⟩
    · exact ⟨6, by decide, periodic_mul_dvd _ _ h _ per⟩
  have next {t : Nat} {c : Int} (ht : 7 ≤ t) (h : Right y e c t) :
      evol y t (c + 1) = evol e t (c + 1) := by
    have m := pack_turns (by omega) pL (t - 7) 7 c
    rw [show t - 7 + 7 = t by omega] at m
    have s := List.all_eq_true.mp
      (List.all_eq_true.mp settled L (by rcases hL with rfl | rfl | rfl <;> decide)) _
      (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_range.mpr (packBits_lt _ c L), m.symm⟩))
    rcases Bool.or_eq_true _ _ ▸ s with s | s
    · rcases Bool.or_eq_true _ _ ▸ s with s | s
      · exact off_ok (w := 0) (by omega) (by decide) pL s fun u hu _ => h u hu
      · exact off_ok (w := 0) (by omega) (by decide) pL s fun u hu _ => h u hu
    · obtain ⟨i, hi⟩ := free t
      exact absurd hi (alternates (later_period pL t) s (by omega) i)
  have fill {t : Nat} (ht : 7 ≤ t) {c : Int} (h : Right y e c t) (i : Int) : Right y e i t := by
    have go (k : Nat) : Right y e (c + k) t := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        intro s hs j hj
        by_cases le : j ≤ c + k
        · exact ih s hs j le
        · rw [show j = c + k + 1 by omega]
          exact next (by omega) fun u hu => ih u (by omega)
    exact fun s hs j hj => go (i - c).toNat s hs j (by omega)
  refine (background_iff (by omega : 0 < L) pL west).trans
    ⟨fun ⟨c, S, h⟩ => ?_, fun same => ⟨0, 7, fun t ht i _ => ?_⟩⟩
  · have back (k : Nat) : ∀ i, Right y e i (7 + (S - k)) := by
      induction k with
      | zero => exact fill (by omega) (c := c) fun t ht => h t (by omega)
      | succ k ih =>
        refine fill (by omega) (c := b - (7 + (S - (k + 1)) : Nat)) fun t ht j hj => ?_
        by_cases eq : t = 7 + (S - (k + 1))
        · exact same_left (r := b) west t j (by omega)
        · exact ih j t (by omega) j (Int.le_refl _)
    exact funext fun i => back S i 7 (by omega) i (Int.le_refl _)
  · have u := Rule30ZeroBoundaryBarriers.evol_restart y 7 (t - 7) i
    have v := Rule30ZeroBoundaryBarriers.evol_restart e 7 (t - 7) i
    rw [show 7 + (t - 7) = t by omega] at u v
    rw [← u, ← v, same]

/-! ### Finite changes -/

/-- The last changed cell moves one cell east at every tick. -/
private theorem last_cell {b : Int} (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ∃ R : Int, ∀ t : Nat, evol y t (R + t) ≠ evol e t (R + t) := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨R, _, _, h⟩ := exists_exactRight_of_bound i b
    (Rule30EtherExpansion.defect e y)
    (fun x hx => by simp [Rule30EtherExpansion.defect, east x hx])
    (by simpa [Rule30EtherExpansion.defect] using hi)
  refine ⟨R, fun t same => ?_⟩
  have := (Rule30EtherExpansion.defect_right_edge_iter t e y R h).1
  simp [Rule30EtherExpansion.defect, same] at this

/-- Jen's theorem on a row of small spatial period. The row `e` has spatial period 1, 2, 3, 4, 5, 6, 8
or 10, and `y` differs from it in finitely many cells, at least one. Then at most one column of the
history of `y` repeats, unless `e` runs into the checkerboard; then every column becomes constant. -/
theorem one_column {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {a b : Int}
    (west : ∀ i, i < a → y i = e i) (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ((∀ T, ∃ i, evol e T (i + 1) = evol e T i) → ¬ TwoRepeat y) ∧
    ((∃ T, ∀ i, evol e T (i + 1) = !evol e T i) →
      ∀ i, ∃ (S : Nat) (v : Bool), ∀ t, S ≤ t → evol y t i = v) := by
  refine ⟨fun free two => ?_, fun ⟨T, alt⟩ i => ?_⟩
  · obtain ⟨R, edge⟩ := last_cell east ne
    exact edge (4 * (R - a) + 469).toNat ((fast_iff hn per west free).mp two _ _ (by omega))
  · obtain ⟨S, h⟩ := beside_board alt (b := a - 1) (fun j hj => west j (by omega)) i
    exact ⟨S, _, fun t ht => h t ht i (Int.le_refl _)⟩

/-- In the same setting, if `e` does not run into the checkerboard, the leftmost and rightmost wrong cells
of row `N` are at least `4 * N / 3` columns apart, up to a constant. They may coincide. -/
theorem spreads {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {a b : Int}
    (west : ∀ i, i < a → y i = e i) (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    ∃ C : Nat, ∀ N : Nat, ∃ i j : Int, evol y N i ≠ evol e N i ∧ evol y N j ≠ evol e N j ∧
      4 * (N : Int) ≤ 3 * (j - i) + C := by
  obtain ⟨R, edge⟩ := last_cell east ne
  obtain ⟨t, ht⟩ : ∃ t, t = (4 * (R - a) + 469).toNat := ⟨_, rfl⟩
  refine ⟨4 * t + 315, fun N => ?_⟩
  by_cases le : t ≤ N
  · obtain ⟨i, hi, b⟩ := west_of_difference hn per west free (edge t) (by omega) le
    exact ⟨i, R + N, hi, edge N, by omega⟩
  · exact ⟨R + N, R + N, edge N, edge N, by omega⟩

/-! ### One flipped cell: spatial periods 5, 7 and 11 -/

/-- Column `c` stays right for `k` ticks whichever window of the list stands next to it, and then the
test `P` holds. -/
private def quiet (L W : Nat) (P : Nat → List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, m, l => P m l
  | k + 1, m, l => l.all (calm m) && quiet L W P k (turn L m) (slides W m l)

/-- Column `c` stays right for `a` ticks and then in rounds of `p` ticks. -/
private def stands (L W a p m : Nat) (l : List Nat) : Bool :=
  quiet L W (fun m l => quiet L W (fun m' l' => m' == m && l'.all l.contains) p m l) a m l

private theorem quiet_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {P : Nat → List Nat → Bool}
    {k t : Nat} {l : List Nat} (q : quiet L W P k (packBits (evol e t) c L) l = true)
    (h : ∀ i, i ≤ c → evol y t i = evol e t i) (mem : packBits (evol y t) (c + 1) W ∈ l) :
    (∀ s, s ≤ k → ∀ i, i ≤ c → evol y (t + s) i = evol e (t + s) i) ∧
      ∃ l, P (packBits (evol e (t + k)) c L) l = true ∧ packBits (evol y (t + k)) (c + 1) W ∈ l := by
  induction k generalizing t l with
  | zero => exact ⟨fun s hs i hi => by rw [show s = 0 by omega]; exact h i hi, l, q, mem⟩
  | succ k ih =>
    rw [quiet, Bool.and_eq_true, List.all_eq_true, ← pack_turn (by omega) (later_period per t)] at q
    have calm := q.1 _ mem
    have front := (calm_iff hL hW (h _ (by omega)) (h c (Int.le_refl _))).mpr calm
    obtain ⟨u, l, v, w⟩ := ih (t := t + 1) q.2 (fun i hi => by
      by_cases eq : i = c
      · rw [eq]; exact front
      · show rule (evol y t (i - 1)) (evol y t i) (evol y t (i + 1)) = rule _ _ _
        rw [h _ (by omega), h i hi, h _ (by omega)])
          (slides_ok (by omega) (h c (Int.le_refl _)) calm mem)
    rw [show t + 1 + k = t + (k + 1) by omega] at v w
    refine ⟨fun s hs i hi => ?_, l, v, w⟩
    cases s with
    | zero => exact h i hi
    | succ s =>
      have := u s (by omega) i hi
      rwa [show t + 1 + s = t + (s + 1) by omega] at this

private theorem stands_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {a p : Nat} (pos : 0 < p)
    (s : stands L W a p (packBits e c L) [packBits y (c + 1) W] = true) (h : ∀ i, i ≤ c → y i = e i) :
    Right y e c 0 := by
  obtain ⟨start, l, q, mem⟩ := quiet_ok (t := 0) hL hW per s h (List.mem_singleton.mpr rfl)
  rw [Nat.zero_add] at q mem
  have round : ∀ k, packBits (evol e (a + k * p)) c L = packBits (evol e a) c L ∧
      packBits (evol y (a + k * p)) (c + 1) W ∈ l ∧
      ∀ i, i ≤ c → evol y (a + k * p) i = evol e (a + k * p) i := by
    intro k
    induction k with
    | zero => simpa using ⟨mem, fun i hi => by simpa using start a (Nat.le_refl _) i hi⟩
    | succ k ih =>
      obtain ⟨u, l', v, w⟩ := quiet_ok hL hW per (ih.1 ▸ q) ih.2.2 ih.2.1
      rw [Nat.add_assoc, ← Nat.succ_mul] at v w
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at v
      refine ⟨v.1.trans ih.1, v.2 _ w, fun i hi => ?_⟩
      have := u p (Nat.le_refl _) i hi
      rwa [Nat.add_assoc, ← Nat.succ_mul] at this
  intro t _ i hi
  by_cases le : t ≤ a
  · simpa using start t le i hi
  · obtain ⟨x, z, w⟩ := round ((t - a) / p)
    have := (quiet_ok hL hW per (x ▸ q) w z).1 ((t - a) % p) (Nat.le_of_lt (Nat.mod_lt _ pos)) i hi
    have d := Nat.div_add_mod (t - a) p
    rw [Nat.mul_comm] at d
    rwa [show a + (t - a) / p * p + (t - a) % p = t by omega] at this

/-- One flipped cell of a row of odd spatial period. Such a row never runs into the checkerboard. -/
private theorem flipped (odd : L % 2 = 1) (m : Nat) : Period (ringCfg L m) L ∧
    (∀ i : Int, xor (ringCfg L m i) (i == 0) = ringCfg L m i ↔ i ≠ 0) ∧
    ∀ T, ∃ i, evol (ringCfg L m) T (i + 1) = evol (ringCfg L m) T i := by
  have per : Period (ringCfg L m) L := fun i => by unfold ringCfg; rw [Int.add_emod_right]
  refine ⟨per, fun i => ?_, fun T => Classical.byContradiction fun none => ?_⟩
  · by_cases h : i = 0
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h, Bool.xor_false]; exact ⟨fun _ => h, fun _ => rfl⟩
  · have := Rule30RingOrbits.alternating_even (x := evol (ringCfg L m) T)
      (fun i => Bool.eq_not_of_ne fun h => none ⟨i, h⟩) (later_period per T)
    omega

/-- After one flipped cell the cells up to column `c` stay as they were. -/
private theorem flip {n m a p : Nat} (hL : 2 ≤ L) (odd : L % 2 = 1) (dvd : L ∣ n) (hW : 0 < W)
    (pos : 0 < p) (hc : c < 0) (s : stands L W a p (packBits (ringCfg L m) c L)
      [packBits (fun i => xor (ringCfg L m i) (i == 0)) (c + 1) W] = true) :
    ∃ y e : Row, (∀ i, e (i + n) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
      (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧ TwoRepeat y := by
  obtain ⟨per, cell, free⟩ := flipped odd m
  have west (i : Int) (hi : i ≤ c) := (cell i).mpr (by omega)
  exact ⟨fun i => xor (ringCfg L m i) (i == 0), ringCfg L m, periodic_mul_dvd _ _ dvd _ per, cell,
    free, (background_iff (by omega) per west).mpr ⟨c, 0, stands_ok hL hW per pos s west⟩⟩

set_option maxRecDepth 100000 in
/-- For every multiple `n` of 7 or of 11 some row of spatial period `n` never runs into the
checkerboard, and yet two columns repeat after one of its cells is flipped. -/
theorem seven_eleven {n : Nat} (hn : 7 ∣ n ∨ 11 ∣ n) :
    ∃ y e : Row, (∀ i, e (i + n) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
      (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧ TwoRepeat y := by
  rcases hn with h | h
  · exact flip (m := 14) (c := -5) (W := 13) (a := 17) (p := 8) (by decide) (by decide) h
      (by decide) (by decide)
      (by decide) (by decide +kernel)
  · exact flip (m := 1492) (c := -2) (W := 20) (a := 22) (p := 17) (by decide) (by decide) h (by decide)
      (by decide) (by decide) (by decide +kernel)

/-- The speed 1/3 in `west_of_difference` and the factor 4/3 in `spreads` are the best. Flip one cell of
the row `11100`, at column 0. At every tick `t` all cells west of column `-5 - t / 3` are right. Those
east of column `t` are right anyway, as nothing moves faster than one cell a tick. -/
theorem slowest : ∃ y e : Row, (∀ i, e (i + 5) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
    (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧
    ∀ (t : Nat) (i : Int), evol y t i ≠ evol e t i → -(t : Int) ≤ 3 * i + 15 := by
  obtain ⟨per, cell, free⟩ := flipped (L := 5) (by decide) 7
  refine ⟨fun i => xor (ringCfg 5 7 i) (i == 0), ringCfg 5 7, per, cell, free, fun t i ne => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => xor (ringCfg 5 7 i) (i == 0) := ⟨_, rfl⟩
  rw [← hy] at ne
  have step {k : Nat} {c : Int} (h : packBits (evol (ringCfg 5 7) (15 * k)) c 5 = 14 ∧
      packBits (evol y (15 * k)) (c + 1) 2 = 2 ∧
      ∀ i, i ≤ c → evol y (15 * k) i = evol (ringCfg 5 7) (15 * k) i) :
      (packBits (evol (ringCfg 5 7) (15 * k + 15)) (c - 5) 5 = 14 ∧
        packBits (evol y (15 * k + 15)) (c - 5 + 1) 2 = 2) ∧
      ∀ s, s ≤ 15 → ∀ i, i ≤ c - 5 → evol y (15 * k + s) i = evol (ringCfg 5 7) (15 * k + s) i := by
    have ring : packBits (evol (ringCfg 5 7) (15 * k)) (c - 5) 5 = 14 := by
      rw [← pack_round (later_period per _) (c - 5) 5,
        show c - 5 + ((5 : Nat) : Int) = c by omega, h.1]
    have same : packBits (evol y (15 * k)) (c - 5 + 1) 5 = 7 := by
      rw [show 7 = rot 5 14 by decide, ← ring, ← pack_rot (by decide) (later_period per _)]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [bit, bit]
      by_cases hj : j < 5
      · rw [h.2.2 _ (by omega)]
      · simp [hj]
    have wide : packBits (evol y (15 * k)) (c - 5 + 1) (5 + 2) = 71 := by
      rw [pack_add, same, show c - 5 + 1 + ((5 : Nat) : Int) = c + 1 by omega, h.2.1]
    obtain ⟨a, l, b, mem⟩ := quiet_ok (W := 5 + 2)
      (P := fun m l => m == 14 && l.all fun v => v % 4 == 2) (k := 15) (l := [71])
      (by decide) (by decide) per (by rw [ring]; decide +kernel)
      (fun i hi => h.2.2 i (by omega)) (List.mem_singleton.mpr wide)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at b
    have last := b.2 _ mem
    rw [show 4 = 2 ^ 2 from rfl, show 5 + 2 = 2 + 5 from rfl, pack_low] at last
    exact ⟨⟨b.1, last⟩, a⟩
  have round (k : Nat) : packBits (evol (ringCfg 5 7) (15 * k)) (-1 - 5 * (k : Int)) 5 = 14 ∧
      packBits (evol y (15 * k)) (-1 - 5 * (k : Int) + 1) 2 = 2 ∧
      ∀ i, i ≤ -1 - 5 * (k : Int) → evol y (15 * k) i = evol (ringCfg 5 7) (15 * k) i := by
    induction k with
    | zero =>
      exact ⟨by decide, by rw [hy]; decide, fun i hi => by rw [hy]; exact (cell i).mpr (by omega)⟩
    | succ k ih =>
      have := step ih
      rw [show -1 - 5 * ((k + 1 : Nat) : Int) = -1 - 5 * (k : Int) - 5 by omega]
      exact ⟨this.1.1, this.1.2, this.2 15 (Nat.le_refl _)⟩
  apply Classical.byContradiction
  intro far
  have := (step (round (t / 15))).2 (t % 15) (by omega) i (by omega)
  rw [Nat.div_add_mod] at this
  exact ne this

end Rule30JenPeriodicRows

end Rule30Submission
