import Ruliology.CellularAutomata.Rule30BulkDensityPrices

/-! `K N ≤ 2 B + Z(0^5) + K + 3 N` for every initial row, by a check of 256 raw patches.
Both coefficients are best possible: `altZ` has `B = K N / 2` and no two whites, the white row has `B = 0`. -/

namespace S71Review
open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_mul_right)
open Rule30ParametricStripCertificates (EncAt encRowAt encAt_encRowAt)
open Rule30PaddedWords (encAt_unique)
open Rule30BulkStationaryDensity (pooled)
open Rule30BulkLowerDensity
open Rule30BulkDensityPrices (countWord)

private theorem encRowAt_mod_eq (x : Int → Bool) (t : Nat) (j : Int) (W V : Nat) (hVW : V ≤ W) :
    encRowAt x t j W % 2 ^ V = encRowAt x t j V := by
  refine encAt_unique (x := x) (t := t) (j := j) (K := V)
    ⟨Nat.mod_lt _ (Nat.two_pow_pos V), fun k hk => ?_⟩ (encAt_encRowAt ..)
  rw [Nat.testBit_mod_two_pow, (encAt_encRowAt x W t j).2 k (by omega)]
  simp [hk]

private theorem patchSum_word (W V pat c : Nat) (hVW : V ≤ W + 1)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => if r % 2 ^ V = pat then c else 0) x p S K N =
      c * countWord V pat x p S K N := by
  simp only [patchSum, countWord, Nat.mul_comm c, ← sumBelow_mul_right]
  refine sumBelow_congr _ fun n _ => sumBelow_congr _ fun i _ => ?_
  rw [encRowAt_mod_eq _ _ _ (W + 1) V hVW]
  split <;> simp

def h5 (r : Nat) : Nat := (0x2222222222212200222222222222220022222222222122002222210022222200 >>> (4 * r)) % 16
def g5 (e : Nat) : Nat := (0x660044006600220066003300440000660044005400220064002200440000006666444454662222666633334444000066664343444400006466222244440000 >>> (4 * e)) % 16

theorem five_cert :
    ∀ r : Fin 64, true = true → ∀ a z : Bool, true = true →
      h5 (stripStep 6 a z r.val) ≤ 2 ∧
      g5 (edgeIndex 5 (r.val / 2) (stripStep 6 a z r.val / 2)) ≤ 6 ∧
      2 + h5 r.val + g5 (edgeIndex 5 (r.val % 32) (stripStep 6 a z r.val % 32)) ≤
      (4 * (r.val % 2) + (if r.val % 32 = 0 then 2 else 0)) + h5 (stripStep 6 a z r.val) +
        g5 (edgeIndex 5 (r.val / 2) (stripStep 6 a z r.val / 2)) := by
  decide +kernel

theorem five_white_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    K * N ≤ 2 * pooled x p S K N + countWord 5 0 x p S K N + K + 3 * N := by
  have hb := patch_sum_bound 5 2 6 (fun _ _ => 2)
    (fun r _ => 4 * (r % 2) + (if r % 32 = 0 then 2 else 0))
    (fun _ => true) h5 (fun r s => g5 (edgeIndex 5 r s))
    five_cert x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_const, patchSum_add, patchSum_scale, patchSum_black,
      patchSum_word 5 5 0 2 (by decide)] at hb
  omega

#print axioms five_white_price
end S71Review
