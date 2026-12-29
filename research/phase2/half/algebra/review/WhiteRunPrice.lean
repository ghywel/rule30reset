import WRA
import Ruliology.CellularAutomata.Rule30BulkLowerDensity

/-! Review of S71 (claudeM5). One price for every length r ≥ 2, from lemmas already in `Rule30WhiteRunAlgebra`:
the multipliers of the six short cases are the certificates of `certificates.py`, and r ≥ 8 is the module's own theorem.
`WRA` is that module with its private lemmas made public (see `check.sh`). -/

namespace WRA
open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30BulkStationaryDensity (pooled score)
open Rule30PairedColumnRuns (PerAll)

theorem price_2 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 57 * (pooled x p S K N : Int) + 24 * (bulkCount (isZeroRun 5) x p S K N : Int) +
      354 * (K : Int) + 952 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, -96, 108, 0, 0, 0, 0, 0, 0, -64] : List Int).getD m 0)
    (fun m => ([0, 0, 0, -96, 108, 0, 0, 0, 0, 0, 0, 0, 0] : List Int).getD m 0) 12 96 2412
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-96) * (bulkCount (isOneRun 4) x p S K N : Int) + (108) * (bulkCount (isOneRun 5) x p S K N : Int) + (-64) * (bulkCount (isOneRun 12) x p S K N : Int) + (-96) * (bulkCount (isOneRun01 3) x p S K N : Int) + (108) * (bulkCount (isOneRun01 4) x p S K N : Int) ≤ 2508 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hn4 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 4) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 7) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 7) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hr1 hr2 hr3 hr4 hp3 hp4
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 72 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 24 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 24 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 192 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 84 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 64 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 96 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.2 (show (0 : Int) ≤ 108 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 96 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 192 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hr3.2 (show (0 : Int) ≤ 24 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 132 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 s12))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  clear hA1 hA2 hI5 hbs hev hinh1001 hinh101 hp3 hp4 hr1 hr2 hr3 hr4
  omega

theorem price_3 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 60 * (pooled x p S K N : Int) + 24 * (bulkCount (isZeroRun 7) x p S K N : Int) +
      579 * (K : Int) + 2283 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp6 := zeroRun_preimage_bulk 6 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, -40, 20, 48, -23, 0, 0, 0, 0, -18] : List Int).getD m 0)
    (fun m => ([0, 0, 0, -40, 20, 48, -23, 0, 0, 0, 0, 0, 0] : List Int).getD m 0) 12 60 1503
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-40) * (bulkCount (isOneRun 4) x p S K N : Int) + (20) * (bulkCount (isOneRun 5) x p S K N : Int) + (48) * (bulkCount (isOneRun 6) x p S K N : Int) + (-23) * (bulkCount (isOneRun 7) x p S K N : Int) + (-18) * (bulkCount (isOneRun 12) x p S K N : Int) + (-40) * (bulkCount (isOneRun01 3) x p S K N : Int) + (20) * (bulkCount (isOneRun01 4) x p S K N : Int) + (48) * (bulkCount (isOneRun01 5) x p S K N : Int) + (-23) * (bulkCount (isOneRun01 6) x p S K N : Int) ≤ 1563 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hz7 := bulk_zeroRun_step 7 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hr6 := bulk_zeroRun1_step 6 x p S K N
  have hn6 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 6) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 8) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 8) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hr1 hr2 hr3 hr4 hr6 hp3 hp4 hp5 hp6
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 17 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 10 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 10 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 54 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 22 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 18 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 40 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.2 (show (0 : Int) ≤ 20 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hp5.2 (show (0 : Int) ≤ 48 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hp6.1 (show (0 : Int) ≤ 23 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 27 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 54 by decide)
  have s13 := Int.mul_le_mul_of_nonneg_left hr3.2 (show (0 : Int) ≤ 10 by decide)
  have s14 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 54 by decide)
  have s15 := Int.mul_le_mul_of_nonneg_left hr6.1 (show (0 : Int) ≤ 1 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 (Int.add_le_add s12 (Int.add_le_add s13 (Int.add_le_add s14 s15)))))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
  clear hA1 hA2 hI5 hbs hev hinh1001 hinh101 hp3 hp4 hp5 hp6 hr1 hr2 hr3 hr4 hr6
  omega

theorem price_4 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 63 * (pooled x p S K N : Int) + 26 * (bulkCount (isZeroRun 9) x p S K N : Int) +
      771 * (K : Int) + 3292 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp6 := zeroRun_preimage_bulk 6 (by decide) x p S K N
  have hp7 := zeroRun_preimage_bulk 7 (by decide) x p S K N
  have hp9 := zeroRun_preimage_bulk 9 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, -120, 60, 99, -54, 48, 0, -4, 0, -46] : List Int).getD m 0)
    (fun m => ([0, 0, 0, -120, 60, 99, -54, 48, 0, -4, 0, 0, 0] : List Int).getD m 0) 12 180 4519
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-120) * (bulkCount (isOneRun 4) x p S K N : Int) + (60) * (bulkCount (isOneRun 5) x p S K N : Int) + (99) * (bulkCount (isOneRun 6) x p S K N : Int) + (-54) * (bulkCount (isOneRun 7) x p S K N : Int) + (48) * (bulkCount (isOneRun 8) x p S K N : Int) + (-4) * (bulkCount (isOneRun 10) x p S K N : Int) + (-46) * (bulkCount (isOneRun 12) x p S K N : Int) + (-120) * (bulkCount (isOneRun01 3) x p S K N : Int) + (60) * (bulkCount (isOneRun01 4) x p S K N : Int) + (99) * (bulkCount (isOneRun01 5) x p S K N : Int) + (-54) * (bulkCount (isOneRun01 6) x p S K N : Int) + (48) * (bulkCount (isOneRun01 7) x p S K N : Int) + (-4) * (bulkCount (isOneRun01 9) x p S K N : Int) ≤ 4699 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hz7 := bulk_zeroRun_step 7 x p S K N
  have hz8 := bulk_zeroRun_step 8 x p S K N
  have hz9 := bulk_zeroRun_step 9 x p S K N
  have hz10 := bulk_zeroRun_step 10 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hr5 := bulk_zeroRun1_step 5 x p S K N
  have hn5 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 5) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 11) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 11) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hr1 hr2 hr3 hr4 hr5 hp3 hp4 hp5 hp6 hp7 hp9
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 39 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 30 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 30 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 138 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 54 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 46 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 120 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.2 (show (0 : Int) ≤ 60 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hp5.2 (show (0 : Int) ≤ 99 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hp6.1 (show (0 : Int) ≤ 54 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hp7.2 (show (0 : Int) ≤ 48 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hp9.1 (show (0 : Int) ≤ 4 by decide)
  have s13 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 69 by decide)
  have s14 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 138 by decide)
  have s15 := Int.mul_le_mul_of_nonneg_left hr3.2 (show (0 : Int) ≤ 30 by decide)
  have s16 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 138 by decide)
  have s17 := Int.mul_le_mul_of_nonneg_left hr5.1 (show (0 : Int) ≤ 3 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 (Int.add_le_add s12 (Int.add_le_add s13 (Int.add_le_add s14 (Int.add_le_add s15 (Int.add_le_add s16 s17)))))))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
  clear hA1 hA2 hI5 hbs hev hinh1001 hinh101 hp3 hp4 hp5 hp6 hp7 hp9 hr1 hr2 hr3 hr4 hr5
  omega

theorem price_5 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 66 * (pooled x p S K N : Int) + 33 * (bulkCount (isZeroRun 11) x p S K N : Int) +
      902 * (K : Int) + 4315 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp6 := zeroRun_preimage_bulk 6 (by decide) x p S K N
  have hp7 := zeroRun_preimage_bulk 7 (by decide) x p S K N
  have hp9 := zeroRun_preimage_bulk 9 (by decide) x p S K N
  have hp11 := zeroRun_preimage_bulk 11 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, -72, 36, 51, -30, 24, 0, 24, 0, -35] : List Int).getD m 0)
    (fun m => ([0, 0, 0, -72, 36, 51, -30, 24, 0, 24, 0, -9, 0] : List Int).getD m 0) 12 108 3114
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-72) * (bulkCount (isOneRun 4) x p S K N : Int) + (36) * (bulkCount (isOneRun 5) x p S K N : Int) + (51) * (bulkCount (isOneRun 6) x p S K N : Int) + (-30) * (bulkCount (isOneRun 7) x p S K N : Int) + (24) * (bulkCount (isOneRun 8) x p S K N : Int) + (24) * (bulkCount (isOneRun 10) x p S K N : Int) + (-35) * (bulkCount (isOneRun 12) x p S K N : Int) + (-72) * (bulkCount (isOneRun01 3) x p S K N : Int) + (36) * (bulkCount (isOneRun01 4) x p S K N : Int) + (51) * (bulkCount (isOneRun01 5) x p S K N : Int) + (-30) * (bulkCount (isOneRun01 6) x p S K N : Int) + (24) * (bulkCount (isOneRun01 7) x p S K N : Int) + (24) * (bulkCount (isOneRun01 9) x p S K N : Int) + (-9) * (bulkCount (isOneRun01 11) x p S K N : Int) ≤ 3222 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hz7 := bulk_zeroRun_step 7 x p S K N
  have hz8 := bulk_zeroRun_step 8 x p S K N
  have hz9 := bulk_zeroRun_step 9 x p S K N
  have hz10 := bulk_zeroRun_step 10 x p S K N
  have hz11 := bulk_zeroRun_step 11 x p S K N
  have hz12 := bulk_zeroRun_step 12 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hr5 := bulk_zeroRun1_step 5 x p S K N
  have hn5 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 5) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 13) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 13) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11 hz12 hr1 hr2 hr3 hr4 hr5 hp3 hp4 hp5 hp6 hp7 hp9 hp11
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 21 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 18 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 18 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 78 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 30 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 26 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 72 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.2 (show (0 : Int) ≤ 36 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hp5.2 (show (0 : Int) ≤ 51 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hp6.1 (show (0 : Int) ≤ 30 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hp7.2 (show (0 : Int) ≤ 24 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hp9.2 (show (0 : Int) ≤ 24 by decide)
  have s13 := Int.mul_le_mul_of_nonneg_left hp11.1 (show (0 : Int) ≤ 9 by decide)
  have s14 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 39 by decide)
  have s15 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 78 by decide)
  have s16 := Int.mul_le_mul_of_nonneg_left hr3.2 (show (0 : Int) ≤ 18 by decide)
  have s17 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 78 by decide)
  have s18 := Int.mul_le_mul_of_nonneg_left hr5.1 (show (0 : Int) ≤ 3 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 (Int.add_le_add s12 (Int.add_le_add s13 (Int.add_le_add s14 (Int.add_le_add s15 (Int.add_le_add s16 (Int.add_le_add s17 s18))))))))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
  clear hA1 hA2 hI5 hbs hev hinh1001 hinh101 hp11 hp3 hp4 hp5 hp6 hp7 hp9 hr1 hr2 hr3 hr4 hr5
  omega

theorem price_6 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 69 * (pooled x p S K N : Int) + 48 * (bulkCount (isZeroRun 13) x p S K N : Int) +
      1047 * (K : Int) + 5359 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hp3 := zeroRun_preimage_bulk 3 (by decide) x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp6 := zeroRun_preimage_bulk 6 (by decide) x p S K N
  have hp7 := zeroRun_preimage_bulk 7 (by decide) x p S K N
  have hp8 := zeroRun_preimage_bulk 8 (by decide) x p S K N
  have hp9 := zeroRun_preimage_bulk 9 (by decide) x p S K N
  have hp10 := zeroRun_preimage_bulk 10 (by decide) x p S K N
  have hp11 := zeroRun_preimage_bulk 11 (by decide) x p S K N
  have hp12 := zeroRun_preimage_bulk 12 (by decide) x p S K N
  have hp13 := zeroRun_preimage_bulk 13 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, -495, 247, 323, -211, 160, -15, 160, -15, -12, -15, -128] : List Int).getD m 0)
    (fun m => ([0, 0, 0, -495, 247, 323, -211, 160, -15, 160, -15, 160, -15, -128, 0] : List Int).getD m 0) 14 804 23729
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-495) * (bulkCount (isOneRun 4) x p S K N : Int) + (247) * (bulkCount (isOneRun 5) x p S K N : Int) + (323) * (bulkCount (isOneRun 6) x p S K N : Int) + (-211) * (bulkCount (isOneRun 7) x p S K N : Int) + (160) * (bulkCount (isOneRun 8) x p S K N : Int) + (-15) * (bulkCount (isOneRun 9) x p S K N : Int) + (160) * (bulkCount (isOneRun 10) x p S K N : Int) + (-15) * (bulkCount (isOneRun 11) x p S K N : Int) + (-12) * (bulkCount (isOneRun 12) x p S K N : Int) + (-15) * (bulkCount (isOneRun 13) x p S K N : Int) + (-128) * (bulkCount (isOneRun 14) x p S K N : Int) + (-495) * (bulkCount (isOneRun01 3) x p S K N : Int) + (247) * (bulkCount (isOneRun01 4) x p S K N : Int) + (323) * (bulkCount (isOneRun01 5) x p S K N : Int) + (-211) * (bulkCount (isOneRun01 6) x p S K N : Int) + (160) * (bulkCount (isOneRun01 7) x p S K N : Int) + (-15) * (bulkCount (isOneRun01 8) x p S K N : Int) + (160) * (bulkCount (isOneRun01 9) x p S K N : Int) + (-15) * (bulkCount (isOneRun01 10) x p S K N : Int) + (160) * (bulkCount (isOneRun01 11) x p S K N : Int) + (-15) * (bulkCount (isOneRun01 12) x p S K N : Int) + (-128) * (bulkCount (isOneRun01 13) x p S K N : Int) ≤ 24533 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hz7 := bulk_zeroRun_step 7 x p S K N
  have hz8 := bulk_zeroRun_step 8 x p S K N
  have hz9 := bulk_zeroRun_step 9 x p S K N
  have hz10 := bulk_zeroRun_step 10 x p S K N
  have hz11 := bulk_zeroRun_step 11 x p S K N
  have hz12 := bulk_zeroRun_step 12 x p S K N
  have hz13 := bulk_zeroRun_step 13 x p S K N
  have hz14 := bulk_zeroRun_step 14 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hr5 := bulk_zeroRun1_step 5 x p S K N
  have hr6 := bulk_zeroRun1_step 6 x p S K N
  have hr7 := bulk_zeroRun1_step 7 x p S K N
  have hr8 := bulk_zeroRun1_step 8 x p S K N
  have hr9 := bulk_zeroRun1_step 9 x p S K N
  have hr10 := bulk_zeroRun1_step 10 x p S K N
  have hr11 := bulk_zeroRun1_step 11 x p S K N
  have hr12 := bulk_zeroRun1_step 12 x p S K N
  have hr13 := bulk_zeroRun1_step 13 x p S K N
  have hr14 := bulk_zeroRun1_step 14 x p S K N
  have hn3 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 3) x p S K N : Int) := Int.natCast_nonneg _
  have hn4 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 4) x p S K N : Int) := Int.natCast_nonneg _
  have hn5 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 5) x p S K N : Int) := Int.natCast_nonneg _
  have hn6 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 6) x p S K N : Int) := Int.natCast_nonneg _
  have hn7 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 7) x p S K N : Int) := Int.natCast_nonneg _
  have hn8 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 8) x p S K N : Int) := Int.natCast_nonneg _
  have hn9 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 9) x p S K N : Int) := Int.natCast_nonneg _
  have hn10 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 10) x p S K N : Int) := Int.natCast_nonneg _
  have hn11 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 11) x p S K N : Int) := Int.natCast_nonneg _
  have hn12 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 12) x p S K N : Int) := Int.natCast_nonneg _
  have hn13 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 13) x p S K N : Int) := Int.natCast_nonneg _
  have hn14 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 14) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 15) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 15) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11 hz12 hz13 hz14 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 134 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 124 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 124 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 516 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 196 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 172 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hp3.1 (show (0 : Int) ≤ 495 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.2 (show (0 : Int) ≤ 247 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hp5.2 (show (0 : Int) ≤ 323 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hp6.1 (show (0 : Int) ≤ 211 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hp7.2 (show (0 : Int) ≤ 160 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hp8.1 (show (0 : Int) ≤ 15 by decide)
  have s13 := Int.mul_le_mul_of_nonneg_left hp9.2 (show (0 : Int) ≤ 160 by decide)
  have s14 := Int.mul_le_mul_of_nonneg_left hp10.1 (show (0 : Int) ≤ 15 by decide)
  have s15 := Int.mul_le_mul_of_nonneg_left hp11.2 (show (0 : Int) ≤ 160 by decide)
  have s16 := Int.mul_le_mul_of_nonneg_left hp12.1 (show (0 : Int) ≤ 15 by decide)
  have s17 := Int.mul_le_mul_of_nonneg_left hp13.1 (show (0 : Int) ≤ 128 by decide)
  have s18 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 258 by decide)
  have s19 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 516 by decide)
  have s20 := Int.mul_le_mul_of_nonneg_left hr3.2 (show (0 : Int) ≤ 123 by decide)
  have s21 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 515 by decide)
  have s22 := Int.mul_le_mul_of_nonneg_left hr5.1 (show (0 : Int) ≤ 35 by decide)
  have s23 := Int.mul_le_mul_of_nonneg_left hr6.1 (show (0 : Int) ≤ 3 by decide)
  have s24 := Int.mul_le_mul_of_nonneg_left hr7.1 (show (0 : Int) ≤ 4 by decide)
  have s25 := Int.mul_le_mul_of_nonneg_left hr8.1 (show (0 : Int) ≤ 5 by decide)
  have s26 := Int.mul_le_mul_of_nonneg_left hr9.1 (show (0 : Int) ≤ 6 by decide)
  have s27 := Int.mul_le_mul_of_nonneg_left hr10.1 (show (0 : Int) ≤ 7 by decide)
  have s28 := Int.mul_le_mul_of_nonneg_left hr11.1 (show (0 : Int) ≤ 8 by decide)
  have s29 := Int.mul_le_mul_of_nonneg_left hr12.1 (show (0 : Int) ≤ 9 by decide)
  have s30 := Int.mul_le_mul_of_nonneg_left hr13.1 (show (0 : Int) ≤ 10 by decide)
  have s31 := Int.mul_le_mul_of_nonneg_left hr14.1 (show (0 : Int) ≤ 26 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 (Int.add_le_add s12 (Int.add_le_add s13 (Int.add_le_add s14 (Int.add_le_add s15 (Int.add_le_add s16 (Int.add_le_add s17 (Int.add_le_add s18 (Int.add_le_add s19 (Int.add_le_add s20 (Int.add_le_add s21 (Int.add_le_add s22 (Int.add_le_add s23 (Int.add_le_add s24 (Int.add_le_add s25 (Int.add_le_add s26 (Int.add_le_add s27 (Int.add_le_add s28 (Int.add_le_add s29 (Int.add_le_add s30 s31)))))))))))))))))))))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
  clear hA1 hA2 hI5 hbs hev hinh1001 hinh101 hp10 hp11 hp12 hp13 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hr1 hr10 hr11 hr12 hr13 hr14 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  omega

theorem price_7 (x : Int → Bool) (p : Int) (S K N : Nat) :
    24 * (K * N : Int) ≤ 72 * (pooled x p S K N : Int) + 46 * (bulkCount (isZeroRun 15) x p S K N : Int) +
      2086 * (K : Int) + 10001 * (N : Int) := by
  have hev := bulk_empty_event_balance x p S K N
  rw [← is1ZeroRun1_1_eq] at hev
  have hinh101 := inh_new_101_bulk x p S K N
  have hA1 := newborn_A1_bulk x p S K N
  have hinh1001 := inh_new_1001_bulk x p S K N
  have hA2 := newborn_A2_bulk x p S K N
  have hI5 := newborn_I5_bulk x p S K N
  have hC1 := newborn_C1_bulk x p S K N
  have hp4 := zeroRun_preimage_bulk 4 (by decide) x p S K N
  have hp5 := zeroRun_preimage_bulk 5 (by decide) x p S K N
  have hp6 := zeroRun_preimage_bulk 6 (by decide) x p S K N
  have hp7 := zeroRun_preimage_bulk 7 (by decide) x p S K N
  have hp8 := zeroRun_preimage_bulk 8 (by decide) x p S K N
  have hp9 := zeroRun_preimage_bulk 9 (by decide) x p S K N
  have hp10 := zeroRun_preimage_bulk 10 (by decide) x p S K N
  have hp11 := zeroRun_preimage_bulk 11 (by decide) x p S K N
  have hp12 := zeroRun_preimage_bulk 12 (by decide) x p S K N
  have hp13 := zeroRun_preimage_bulk 13 (by decide) x p S K N
  have hp14 := zeroRun_preimage_bulk 14 (by decide) x p S K N
  have hp15 := zeroRun_preimage_bulk 15 (by decide) x p S K N
  have hbl := black_run_potential_bulk (fun m => ([0, 0, 0, 0, 0, -143, 143, -24, 12, 12, 12, 12, -20, 12, 12, 18, -46] : List Int).getD m 0)
    (fun m => ([0, 0, 0, 0, -143, 143, -24, 12, 12, 12, 12, 12, 12, 12, 18, -46, 0] : List Int).getD m 0) 16 179 6980
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) x p S K N
  have hbs : (-143) * (bulkCount (isOneRun 5) x p S K N : Int) + (143) * (bulkCount (isOneRun 6) x p S K N : Int) + (-24) * (bulkCount (isOneRun 7) x p S K N : Int) + (12) * (bulkCount (isOneRun 8) x p S K N : Int) + (12) * (bulkCount (isOneRun 9) x p S K N : Int) + (12) * (bulkCount (isOneRun 10) x p S K N : Int) + (12) * (bulkCount (isOneRun 11) x p S K N : Int) + (-20) * (bulkCount (isOneRun 12) x p S K N : Int) + (12) * (bulkCount (isOneRun 13) x p S K N : Int) + (12) * (bulkCount (isOneRun 14) x p S K N : Int) + (18) * (bulkCount (isOneRun 15) x p S K N : Int) + (-46) * (bulkCount (isOneRun 16) x p S K N : Int) + (-143) * (bulkCount (isOneRun01 4) x p S K N : Int) + (143) * (bulkCount (isOneRun01 5) x p S K N : Int) + (-24) * (bulkCount (isOneRun01 6) x p S K N : Int) + (12) * (bulkCount (isOneRun01 7) x p S K N : Int) + (12) * (bulkCount (isOneRun01 8) x p S K N : Int) + (12) * (bulkCount (isOneRun01 9) x p S K N : Int) + (12) * (bulkCount (isOneRun01 10) x p S K N : Int) + (12) * (bulkCount (isOneRun01 11) x p S K N : Int) + (12) * (bulkCount (isOneRun01 12) x p S K N : Int) + (12) * (bulkCount (isOneRun01 13) x p S K N : Int) + (18) * (bulkCount (isOneRun01 14) x p S K N : Int) + (-46) * (bulkCount (isOneRun01 15) x p S K N : Int) ≤ 7159 * (N : Int) := by
    simp [sumInt] at hbl; omega
  have hw := bulk_zeroRun1_eq_white x p S K N
  have hz1 := bulk_zeroRun_step 1 x p S K N
  have hz2 := bulk_zeroRun_step 2 x p S K N
  have hz3 := bulk_zeroRun_step 3 x p S K N
  have hz4 := bulk_zeroRun_step 4 x p S K N
  have hz5 := bulk_zeroRun_step 5 x p S K N
  have hz6 := bulk_zeroRun_step 6 x p S K N
  have hz7 := bulk_zeroRun_step 7 x p S K N
  have hz8 := bulk_zeroRun_step 8 x p S K N
  have hz9 := bulk_zeroRun_step 9 x p S K N
  have hz10 := bulk_zeroRun_step 10 x p S K N
  have hz11 := bulk_zeroRun_step 11 x p S K N
  have hz12 := bulk_zeroRun_step 12 x p S K N
  have hz13 := bulk_zeroRun_step 13 x p S K N
  have hz14 := bulk_zeroRun_step 14 x p S K N
  have hz15 := bulk_zeroRun_step 15 x p S K N
  have hz16 := bulk_zeroRun_step 16 x p S K N
  have hr1 := bulk_zeroRun1_step 1 x p S K N
  have hr2 := bulk_zeroRun1_step 2 x p S K N
  have hr3 := bulk_zeroRun1_step 3 x p S K N
  have hr4 := bulk_zeroRun1_step 4 x p S K N
  have hr5 := bulk_zeroRun1_step 5 x p S K N
  have hr14 := bulk_zeroRun1_step 14 x p S K N
  have hn4 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 4) x p S K N : Int) := Int.natCast_nonneg _
  have hn5 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 5) x p S K N : Int) := Int.natCast_nonneg _
  have hn14 : (0 : Int) ≤ (bulkCount (is1ZeroRun1 14) x p S K N : Int) := Int.natCast_nonneg _
  have hnT : (0 : Int) ≤ (bulkCount (isZeroRun1 17) x p S K N : Int) := Int.natCast_nonneg _
  have hnZ : (0 : Int) ≤ (bulkCount (isZeroRun 17) x p S K N : Int) := Int.natCast_nonneg _
  simp only [Nat.reduceAdd] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11 hz12 hz13 hz14 hz15 hz16 hr1 hr2 hr3 hr4 hr5 hr14 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15
  have s0 := Int.mul_le_mul_of_nonneg_left hbs (show (0 : Int) ≤ 1 by decide)
  have s1 := Int.mul_le_mul_of_nonneg_left hev.1 (show (0 : Int) ≤ 24 by decide)
  have s2 := Int.mul_le_mul_of_nonneg_left hinh101 (show (0 : Int) ≤ 24 by decide)
  have s3 := Int.mul_le_mul_of_nonneg_left hA1 (show (0 : Int) ≤ 24 by decide)
  have s4 := Int.mul_le_mul_of_nonneg_left hinh1001 (show (0 : Int) ≤ 96 by decide)
  have s5 := Int.mul_le_mul_of_nonneg_left hA2 (show (0 : Int) ≤ 36 by decide)
  have s6 := Int.mul_le_mul_of_nonneg_left hI5 (show (0 : Int) ≤ 32 by decide)
  have s7 := Int.mul_le_mul_of_nonneg_left hC1 (show (0 : Int) ≤ 24 by decide)
  have s8 := Int.mul_le_mul_of_nonneg_left hp4.1 (show (0 : Int) ≤ 143 by decide)
  have s9 := Int.mul_le_mul_of_nonneg_left hp5.2 (show (0 : Int) ≤ 143 by decide)
  have s10 := Int.mul_le_mul_of_nonneg_left hp6.1 (show (0 : Int) ≤ 24 by decide)
  have s11 := Int.mul_le_mul_of_nonneg_left hp7.2 (show (0 : Int) ≤ 12 by decide)
  have s12 := Int.mul_le_mul_of_nonneg_left hp8.2 (show (0 : Int) ≤ 12 by decide)
  have s13 := Int.mul_le_mul_of_nonneg_left hp9.2 (show (0 : Int) ≤ 12 by decide)
  have s14 := Int.mul_le_mul_of_nonneg_left hp10.2 (show (0 : Int) ≤ 12 by decide)
  have s15 := Int.mul_le_mul_of_nonneg_left hp11.2 (show (0 : Int) ≤ 12 by decide)
  have s16 := Int.mul_le_mul_of_nonneg_left hp12.2 (show (0 : Int) ≤ 12 by decide)
  have s17 := Int.mul_le_mul_of_nonneg_left hp13.2 (show (0 : Int) ≤ 12 by decide)
  have s18 := Int.mul_le_mul_of_nonneg_left hp14.2 (show (0 : Int) ≤ 18 by decide)
  have s19 := Int.mul_le_mul_of_nonneg_left hp15.1 (show (0 : Int) ≤ 46 by decide)
  have s20 := Int.mul_le_mul_of_nonneg_left hr1.1 (show (0 : Int) ≤ 48 by decide)
  have s21 := Int.mul_le_mul_of_nonneg_left hr2.1 (show (0 : Int) ≤ 96 by decide)
  have s22 := Int.mul_le_mul_of_nonneg_left hr3.1 (show (0 : Int) ≤ 72 by decide)
  have s23 := Int.mul_le_mul_of_nonneg_left hr4.2 (show (0 : Int) ≤ 95 by decide)
  have s24 := Int.mul_le_mul_of_nonneg_left hr5.2 (show (0 : Int) ≤ 95 by decide)
  have s25 := Int.mul_le_mul_of_nonneg_left hr14.1 (show (0 : Int) ≤ 6 by decide)
  have key := (Int.add_le_add s0 (Int.add_le_add s1 (Int.add_le_add s2 (Int.add_le_add s3 (Int.add_le_add s4 (Int.add_le_add s5 (Int.add_le_add s6 (Int.add_le_add s7 (Int.add_le_add s8 (Int.add_le_add s9 (Int.add_le_add s10 (Int.add_le_add s11 (Int.add_le_add s12 (Int.add_le_add s13 (Int.add_le_add s14 (Int.add_le_add s15 (Int.add_le_add s16 (Int.add_le_add s17 (Int.add_le_add s18 (Int.add_le_add s19 (Int.add_le_add s20 (Int.add_le_add s21 (Int.add_le_add s22 (Int.add_le_add s23 (Int.add_le_add s24 s25)))))))))))))))))))))))))
  clear s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25
  clear hA1 hA2 hC1 hI5 hbs hev hinh1001 hinh101 hp10 hp11 hp12 hp13 hp14 hp15 hp4 hp5 hp6 hp7 hp8 hp9 hr1 hr14 hr2 hr3 hr4 hr5
  omega

/-- One price for every length: `8 K N ≤ (r + 17) B + 4 r Z(0^(2r+1)) + O_r(K + N)`, every `r ≥ 2`. -/
theorem white_run_price (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat) :
    8 * (K * N : Int) ≤ ((r : Int) + 17) * (pooled x p S K N : Int) +
      4 * (r : Int) * (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) +
      (83 * (r : Int) + 120) * (K : Int) +
      (48 * (r : Int) * (r : Int) * (r : Int) + 156 * (r : Int) * (r : Int) +
        280 * (r : Int) + 213) * (N : Int) := by
  by_cases h8 : 8 ≤ r
  · have h := unrestricted_white_run_price_eight_17 r h8 x p S K N
    have hZ : 0 ≤ (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) := Int.natCast_nonneg _
    have hK : 0 ≤ (K : Int) := Int.natCast_nonneg _
    have hN : 0 ≤ (N : Int) := Int.natCast_nonneg _
    generalize (bulkCount (isZeroRun (2 * r + 1)) x p S K N : Int) = Z at *
    generalize (pooled x p S K N : Int) = B at *
    generalize (K : Int) = k at *
    generalize (N : Int) = n at *
    generalize (r : Int) = a at *
    grind
  · have cases7 : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases cases7 with h | h | h | h | h | h <;> subst h
    · have h := price_2 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega
    · have h := price_3 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega
    · have h := price_4 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega
    · have h := price_5 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega
    · have h := price_6 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega
    · have h := price_7 x p S K N; simp only [Nat.reduceMul, Nat.reduceAdd]; omega

theorem count_zero (L : Nat) (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : ∀ n < N, ∀ i < K, ∃ j : Nat, j < L ∧ evol x (S + n) (p + (i : Int) + (j : Int)) = true) :
    bulkCount (isZeroRun L) x p S K N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [bulkCount, ih (fun n hn => hno n (by omega)), Nat.zero_add, rowCount]
    have row : ∀ k ≤ K, score (fun j => isZeroRun L (evol x (S + N)) (p + (j : Int))) k = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        have hz : isZeroRun L (evol x (S + N)) (p + (k : Int)) = false := by
          obtain ⟨j, hj, hb⟩ := hno N (by omega) k (by omega)
          cases h : isZeroRun L (evol x (S + N)) (p + (k : Int)) with
          | false => rfl
          | true => rw [(isZeroRun_iff _ _ _).mp h j hj] at hb; cases hb
        simp only [score, ihk (by omega), hz]; rfl
    exact row K (Nat.le_refl K)

/-- West of two adjacent columns of period `P ≥ 3`, the left one black at least once, the black density is at
least `8 / (P + 16)` in the limit. The kit's `paired_columns_bulk_lower` has `3 / (P + 3)`. -/
theorem paired_columns_floor (x : Int → Bool) (P : Nat) (hP : 3 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 2 * (P : Int) - 2 ≤ c) :
    8 * (K * N : Int) ≤ ((P : Int) + 16) * (pooled x p S K N : Int) +
      (83 * ((P : Int) - 1) + 120) * (K : Int) +
      (48 * ((P : Int) - 1) * ((P : Int) - 1) * ((P : Int) - 1) + 156 * ((P : Int) - 1) * ((P : Int) - 1) +
        280 * ((P : Int) - 1) + 213) * (N : Int) := by
  have h := white_run_price (P - 1) (by omega) x p S K N
  rw [count_zero _ x p S K N (fun n _ i hi => by
    obtain ⟨j, hj, hb⟩ := Rule30BulkLowerDensity.paired_columns_no_white_run x P (by omega) c h0 h1 hnz (S + n)
      (p + (i : Int)) (by omega)
    exact ⟨j, by omega, hb⟩)] at h
  rw [show ((P - 1 : Nat) : Int) = (P : Int) - 1 by omega] at h
  rw [show (P : Int) - 1 + 17 = (P : Int) + 16 by omega] at h
  simpa using h

#print axioms white_run_price
#print axioms paired_columns_floor
end WRA
