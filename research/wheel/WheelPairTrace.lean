module

public import WheelPair128
public import Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks

/-!
For the paired isolated-wheel choices, prove the all-horizon language test and
a width cost for repeats. The language proof adapts the two-block proof by
Tigran Nersissian with Claude at 1502ba0, reusing its run, gap and lag lemmas.
-/
@[expose] public section
namespace WheelPair128

open Ruliology.CellularAutomata
open Rule30GE2Returns (trace edgeEq modEq_iff_traceEq)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoExclusions (kickOfLeft)
open Rule30PeriodTwoWidth13 (run run_congr)
open Rule30PeriodTwoGapFamilies (FamilyGapWord GE2FamilyWords reads_append_right)
open Rule30PeriodTwoSwapBlocks (Top lagWitness familyEnds gapWord_append run_add)

def tape (a : Nat → Bool) (t : Nat) : Bool :=
  ((block (a (t / 128)))[t % 128]?).getD false

/-- Any comparison of two block positions gets 78 more ticks for free. -/
theorem common_head : ∀ a b : Bool, ∀ i : Fin 78,
    ((block a)[i.val]?).getD false = ((block b)[i.val]?).getD false := by
  decide +kernel

/-- The first bit affected by the choice is 78, counting the initial cell as bit zero.
Only the finite trace up to that tick matters. -/
theorem choice_bit {U V n : Nat} {a b : Nat → Bool}
    (ha : ∀ t ≤ 128*n + 78, trace U t = tape a t)
    (hb : ∀ t ≤ 128*n + 78, trace V t = tape b t)
    (same : ∀ j < n, a j = b j) :
    U.testBit (128*n + 78) = V.testBit (128*n + 78) ↔ a n = b n := by
  let d := 128*n + 78
  have hm : U % 2^d = V % 2^d := by
    apply (modEq_iff_traceEq U V d).mpr
    intro t ht
    unfold d at ht
    rw [ha t (by omega), hb t (by omega)]
    unfold tape
    by_cases h : t / 128 < n
    · rw [same _ h]
    · exact common_head _ _ ⟨_, by omega⟩
  have h := edgeEq (X := U) (Y := V) d 0 (by
    intro i hi
    have eq := congrArg (fun x : Nat => x.testBit i) hm
    simpa [Nat.testBit_mod_two_pow, show i < d by omega] using eq)
  rw [Nat.zero_add] at h
  change (trace U d = trace V d ↔ U.testBit d = V.testBit d) at h
  have read (c : Nat → Bool) : tape c d = c n := by
    unfold tape
    rw [show d / 128 = n by unfold d; omega, show d % 128 = 78 by unfold d; omega]
    cases c n <;> decide +kernel
  rw [ha d (by unfold d; omega), hb d (by unfold d; omega), read, read] at h
  exact h.symm

/-- An initial stretch agreeing with a shift by p blocks for p+r blocks
forces a black bit at depth at least 128*r+78, counting site -1 as depth 0.
No eastern realisation hypothesis is used. -/
theorem overlap_cost {X w p r : Nat} {a : Nat → Bool}
    (top : Top X w) (ha : ∀ t < 128*(2*p+r) + 78, trace X t = tape a t)
    (hp : 0 < p) (agree : ∀ i < p+r, a i = a (i+p)) :
    128*r + 78 ≤ w := by
  obtain ⟨j, hj, diff⟩ := lagWitness top 0 (128*p) (by omega)
  apply Classical.byContradiction
  intro small
  rw [Nat.zero_add, ha _ (by omega), ha _ (by omega)] at diff
  apply diff
  unfold tape
  rw [show (j + 128*p) / 128 = j / 128 + p by omega,
      show (j + 128*p) % 128 = j % 128 by omega]
  by_cases h : j / 128 < p+r
  · rw [← agree _ h]
  · exact common_head _ _ ⟨_, by omega⟩

theorem unbounded_overlap {a : Nat → Bool}
    (repeats : ∀ r : Nat, ∃ p > 0, ∀ i < p+r, a i = a (i+p))
    {X w : Nat} (top : Top X w) : ¬ ∀ t, trace X t = tape a t := by
  intro ha
  obtain ⟨p, hp, h⟩ := repeats w
  have := overlap_cost top (a := a) (fun t _ => ha t) hp h
  omega

/-! The local checks concatenate because each block ends in state 50. -/

theorem length_block : ∀ x, (block x).length = 128 := changes.1

theorem tape_pair (c : Nat → Bool) (q i : Nat) (hi : i < 256) :
    tape c (128 * q + i) = bit (c q) (c (q + 1)) i := by
  unfold tape bit List.getD
  by_cases h : i < 128
  · rw [show (128 * q + i) / 128 = q by omega, show (128 * q + i) % 128 = i by omega,
      List.getElem?_append_left (by rw [length_block]; exact h)]
  · rw [show (128 * q + i) / 128 = q + 1 by omega, show (128 * q + i) % 128 = i - 128 by omega,
      List.getElem?_append_right (by rw [length_block]; omega), length_block]

/-- The kick sequence of a swap trace, read on two blocks. -/
theorem kick_pair (c : Nat → Bool) (q i : Nat) (hi : i < 128) :
    kickOfLeft (tape c) (64 * q + i) = !bit (c q) (c (q + 1)) (2 * i) := by
  unfold kickOfLeft
  rw [show 2 * (64 * q + i) = 128 * q + 2 * i by omega, tape_pair c q (2 * i) (by omega)]

theorem kick_shift (c : Nat → Bool) (n i : Nat) (hi : i ≤ 128) :
    (fun s => s % 2 == 0 && !tape c s) (128 * n + i) = kick (c n) (c (n + 1)) i := by
  simp only [kick]
  rw [tape_pair c n i (by omega), show (128 * n + i) % 2 = i % 2 by omega]

theorem run_boundary (c : Nat → Bool) : ∀ n,
    run 1 (fun s => s % 2 == 0 && !tape c s) 10 (128 * n) = some (if n = 0 then 10 else 50)
  | 0 => rfl
  | n + 1 => by
    rw [show 128 * (n + 1) = 128 * n + 128 by omega, run_add, run_boundary c n]
    simp only [Option.bind_some]
    rw [run_congr 1 _ (kick (c n) (c (n + 1))) _ 128 (fun i hi => kick_shift c n i hi)]
    obtain ⟨-, -, -, -, -, h10, -, h50⟩ := pairs (c n) (c (n + 1))
    by_cases h : n = 0
    · subst h; simpa using h10
    · simp [h, h50]

theorem tape_E2Run (c : Nat → Bool) (j : Nat) :
    (run 1 (fun s => s % 2 == 0 && !tape c s) 10 j).isSome = true := by
  rw [show j = 128 * (j / 128) + j % 128 by omega, run_add, run_boundary]
  simp only [Option.bind_some]
  rw [run_congr 1 _ (kick (c (j / 128)) (c (j / 128 + 1))) _ (j % 128)
    (fun i hi => kick_shift c (j / 128) i (by omega))]
  obtain ⟨-, -, -, -, h10, -, h50, -⟩ := pairs (c (j / 128)) (c (j / 128 + 1))
  split
  · exact List.all_eq_true.mp h10 _ (List.mem_range.mpr (by omega))
  · exact List.all_eq_true.mp h50 _ (List.mem_range.mpr (by omega))

theorem tape_avoids (c : Nat → Bool) (j : Nat) {w : List Bool} (hw : w ∈ avoided) :
    ¬ Reads (kickOfLeft (tape c)) j w := by
  intro hr
  obtain ⟨-, -, -, hav, -⟩ := pairs (c (j / 64)) (c (j / 64 + 1))
  have h := List.all_eq_true.mp hav w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hall (j % 64) (List.mem_range.mpr (by omega)))
  have hil := List.mem_range.mp hi
  have hk := hr i hil
  rw [show j + i = 64 * (j / 64) + (j % 64 + i) by omega, kick_pair c _ _ (by omega)] at hk
  rw [hk] at hne
  simp at hne

theorem not_reads_family_tape (c : Nat → Bool) (j : Nat) {w : List Bool}
    (hw : FamilyGapWord w) : ¬ Reads (kickOfLeft (tape c)) j w := by
  have key : ∀ p d, d ∈ familyEnds → ¬ Reads (kickOfLeft (tape c)) j (gapWord (p ++ d)) := by
    intro p d hd hr
    rw [gapWord_append] at hr
    exact tape_avoids c _ (List.mem_append_right _ (List.mem_map_of_mem hd))
      (reads_append_right hr)
  rcases hw with ⟨xs, d, -, hd, rfl⟩ | ⟨k, d, hd, rfl⟩
  · exact key _ d (by rcases hd with rfl | rfl <;> decide)
  · exact key _ d (by rcases hd with rfl | rfl | rfl | rfl <;> decide)

/-- **Every swap trace lies in the family language at every horizon.** -/
theorem tape_GE2FamilyWords (c : Nat → Bool) (m : Nat) : GE2FamilyWords (tape c) m := by
  refine ⟨⟨⟨⟨fun _ => ?_, fun j _ => ?_, fun j _ => ?_⟩, fun j _ => tape_E2Run c j⟩,
    fun w hw j _ => tape_avoids c j (List.mem_append_left _ hw)⟩,
    fun w hw j _ => not_reads_family_tape c j hw⟩
  · have := (pairs (c 0) (c 1)).1
    rw [← tape_pair c 0 0 (by decide)] at this
    simpa using this
  · obtain ⟨-, hodd, -⟩ := pairs (c ((2 * j + 1) / 128)) (c ((2 * j + 1) / 128 + 1))
    have h := List.all_eq_true.mp hodd ((2 * j + 1) % 128) (List.mem_range.mpr (by omega))
    rw [← tape_pair c _ _ (by omega), show 128 * ((2 * j + 1) / 128) + (2 * j + 1) % 128 = 2 * j + 1
      by omega] at h
    have h2 : ((2 * j + 1) % 128 % 2 == 0) = false := by simp
    simpa [h2] using h
  · obtain ⟨-, -, hpair, -⟩ := pairs (c (j / 64)) (c (j / 64 + 1))
    have h := List.all_eq_true.mp hpair (j % 64) (List.mem_range.mpr (by omega))
    rw [← tape_pair c _ _ (by omega), ← tape_pair c _ _ (by omega),
      show 128 * (j / 64) + 2 * (j % 64) = 2 * j by omega,
      show 128 * (j / 64) + (2 * (j % 64) + 2) = 2 * j + 2 by omega] at h
    exact h

end WheelPair128
