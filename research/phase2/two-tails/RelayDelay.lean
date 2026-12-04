import EtherGateShield
import Ruliology.CellularAutomata.Rule30DrivenPrefix
import Ruliology.CellularAutomata.Rule30WhiteEnd

/-! Nineteen closed gate readings from twenty cells of the ether. Bit zero
    represents site 1. Between four-tick blocks the checker admits all
    sixteen fillings of the next four sites, independently at each block. -/
namespace RelayDelay

open Ruliology.CellularAutomata Rule30Ether Rule30Jen Rule30DrivenPrefix Rule30WhiteEnd
open EtherGateShield

private def width := 20
private def block (a : Nat) := step false (step true (step false (step true a)))
private def edge (s u : Nat) := block (s + 2^width * u) % 2^width
private def shut (s : Nat) : Bool := s.testBit 6 || s.testBit 7

private def window (f : Nat → Bool) (k : Nat) := enc (fun j => f (j+1)) k

private theorem bit_prefix (f : Nat → Bool) {k j : Nat} (hj : j < k) :
    (window f k).testBit j = f (j+1) := by simp [window, enc_testBit, hj]

private theorem step_matches (x : Nat → Bool) (t k a : Nat)
    (h : ∀ j, j < k+1 → a.testBit j = drv clock x t (j+1)) :
    ∀ j, j < k → (step (clock t) a).testBit j = drv clock x (t+1) (j+1) := by
  intro j hj
  rw [step_bit]
  cases j with
  | zero => simp [drv, rule,h 0 (by omega),h 1 (by omega),drv_col0]
  | succ j => simp [drv,rule,h j (by omega),h (j+1) (by omega), h (j+2) (by omega)]

private def physical (x : Nat → Bool) (m : Nat) := window (drv clock x (4*m)) width

private theorem physical_step (x : Nat → Bool) (m : Nat) :
    ∃ u < 16, physical x (m+1) = edge (physical x m) u := by
  let a := window (drv clock x (4*m)) 24
  have ha : ∀ j, j < 24 → a.testBit j = drv clock x (4*m) (j+1) :=
    fun _ hj => bit_prefix _ hj
  have small : a < 16777216 := enc_lt _ 24
  have lo : a % 2^width = physical x m := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow, physical, window, enc_testBit, a]
    by_cases hj : j < width
    · simp [hj, show j < 24 by unfold width at hj; omega]
    · simp [hj]
  refine ⟨a / 1048576, by omega, ?_⟩
  have whole : physical x m + 2^width * (a/1048576) = a := by
    rw [← lo]; exact Nat.mod_add_div _ _
  rw [edge, whole]
  have h1 := step_matches x (4*m) 23 _ ha
  have h2 := step_matches x (4*m+1) 22 _ h1
  have h3 := step_matches x (4*m+2) 21 _ h2
  have h4 := step_matches x (4*m+3) 20 _ h3
  have clocks : clock (4*m) = true ∧ clock (4*m+1) = false ∧
      clock (4*m+2) = true ∧ clock (4*m+3) = false := by
    simp only [clock_alternates]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [clocks.1,clocks.2.1,clocks.2.2.1,clocks.2.2.2] at h4
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < width
  · simp only [hj,decide_true,Bool.true_and,physical,bit_prefix _ hj]
    rw [show 4*(m+1) = 4*m+3+1 by omega]
    exact (h4 j hj).symm
  · simp [hj,physical,window,enc_testBit]

private theorem initial (x : Nat → Bool)
    (h : ∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p) : physical x 0 = 800880 := by
  have eq : physical x 0 = window (ref 0) width := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [physical,window,enc_testBit]
    by_cases hj : j < width
    · simp [hj,drv,h (j+1) (by omega) (by unfold width at hj; omega)]
    · simp [hj]
  rw [eq]
  decide

-- A five-bit label is one plus the first reachable block, or zero for an
-- unlisted state. All listed states end in the same six low bits. The next
-- eight bits select one of 33 nonempty buckets, and the high six bits select
-- a label in that bucket. To regenerate, start with label 1 at 800880,
-- visit states in increasing label order, and give each previously unseen
-- successor one larger label, stopping at 19. The numbers are hints: the kernel checks every
-- possible successor of every listed state with label less than nineteen.
private def bucketMap : Nat := 0x2100000080001f00000000000000000000079d00000070001b6800006400000000000000006000000000170000000000160000000000000000000000005400000005000000000000134800000000000000000000004400000000000000004000003c000000000e00000000000000000000000d00000030000b0000002800000000000000002400000000000000000000080000001c00000000001800001400000000000000000000040000000000000000000000000c0000000080000000040
private def words : Array Nat := #[
  0x0,
  0x3c007800f780007800000000780007800078000780007800f03c00000000000f780007800078000,
  0x9800004c0000000000009800004c0000000000009800004c0000000000009800004c00,
  0x9023202e32001728ad608816002c12001728816090232881720000002d608816002d720017288160,
  0x9ce6004e7104c00046609c66004c1104c000466004e600466098000000009c66004c1104c0004400,
  0x4c0f03e000000f03e0004c0f0020f0000f002000000f03c000000f002000000f0020f0000f00200,
  0x140029500001004010001400281000010028100014002940000100281004140028100000002810,
  0x4800000009480090000048000000000000900009000000000048009000004800900000000090000,
  0x900009000000000000009000000000900000000090000000009800000000980009000090000,
  0x88000044008801204400000000440000012044000000004400880120000004800000000001204400,
  0x260002600000000000000000026000000000000026000260000000000000000002600000000000,
  0x8ce32982329ca529ce328ce33982528ca52982209ce32982328ca53002608ce52982528ca529ce20,
  0x23e4933e49001e933c0023c0f00249001e923c0023e4933e490000f0000033c0f00249001e920000,
  0x46200001004410000000022000000044100001004400000000023000000002200000004400,
  0xe0000e000000000e0000e00000000000000e0000e0000e00000000000000e00000038000000e,
  0x80000000008000000000800000000080000000000000000000800000000000000000008000000000,
  0x1e0000000000000000001e0000000000000000001e00000000000000000000000000,
  0x8c4128cc139481394c12044128cc13944139001388000880129c80094c13044008cc139441390013,
  0x200000000000000000000000000000000000000020000000000000000000000002000000000000,
  0x4812000000000000000048120000000000000000480000000000120000000012000000000000000,
  0x260000000026000000002600000000260000000000000000002600000000260000000026000000,
  0x6b5ed681ed6bc0f9bded7bded680116bc0f6bded6bded6bded7800f680117b5ed680117bc006bded,
  0x1800000060180600000018000180601800000060000000000018090000001800018060180,
  0x741c0039c07380e039ce739c0038008380e039d2039c0039c07000e0380e73a00038008380e039ce,
  0x80240800000024090000802400024000240902408024080000002400000098240002400024090240,
  0x4c0000000000130000004c0000000000000000004c0000000000130000004c0000000,
  0x340d0340000000000000340d00000000100340003400034000000d000000340d000000000d03400,
  0x2600000000000000000026000000002600000000000000000026000000002600000000260,
  0x14070000098c00400010140798000994004000798007000020140040000014009800098c0040007,
  0x880000000088011000118800004400880110000000011000008800000011000000440088011,
  0x1304c130001304c000000004c000000004c1300013000130000004c130000004c000000004c13,
  0x220001c000000001c000220001c0001c00000000000001c000000001c000220001c0,
  0x12000120000000000000000001200000000000001200012000000000000000000120000000000,
  0x300003000000000000003000030000300000000000000300000000000000300003000]
private def bucket (l : Nat) := words[(bucketMap >>> (6*l)) % 64]?.getD 0
private def label (s : Nat) :=
  if s % 64 = 48 then (bucket (s / 64 % 256) >>> (5*(s/16384))) % 32 else 0
private def stateAt (l h : Nat) := (h*256+l)*64+48
private def validateState (s : Nat) :=
  let r := label s
  r == 0 || (shut s && (decide (19 ≤ r) || (List.range 16).all fun u =>
    let next := label (edge s u)
    decide (0 < next ∧ next ≤ r+1)))
private def checkBucket (l : Nat) :=
  bucket l == 0 || (List.range 64).all fun h => validateState (stateAt l h)
private def batch (b : Nat) := (List.range 32).all fun i => checkBucket (32*b+i)

-- Independent kernel reductions keep the peak memory bounded.
private theorem checked0 : batch 0 = true := by decide +kernel
private theorem checked1 : batch 1 = true := by decide +kernel
private theorem checked2 : batch 2 = true := by decide +kernel
private theorem checked3 : batch 3 = true := by decide +kernel
private theorem checked4 : batch 4 = true := by decide +kernel
private theorem checked5 : batch 5 = true := by decide +kernel
private theorem checked6 : batch 6 = true := by decide +kernel
private theorem checked7 : batch 7 = true := by decide +kernel
attribute [irreducible] batch

private theorem all_checked (l : Nat) (hl : l < 256) : checkBucket l = true := by
  have h : batch (l/32) = true := by
    rcases (show l/32=0 ∨ l/32=1 ∨ l/32=2 ∨ l/32=3 ∨ l/32=4 ∨ l/32=5 ∨ l/32=6 ∨ l/32=7 by omega) with
      e|e|e|e|e|e|e|e
    · rw [e]; exact checked0
    · rw [e]; exact checked1
    · rw [e]; exact checked2
    · rw [e]; exact checked3
    · rw [e]; exact checked4
    · rw [e]; exact checked5
    · rw [e]; exact checked6
    · rw [e]; exact checked7
  unfold batch at h
  have c := List.all_eq_true.mp h (l%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [show 32*(l/32)+l%32=l by omega] at c

attribute [irreducible] bucketMap words bucket label

private theorem valid {s : Nat} (small : s < 1048576) (live : 0 < label s) :
    shut s = true ∧ (label s < 19 → ∀ u < 16, 0 < label (edge s u) ∧
      label (edge s u) ≤ label s + 1) := by
  have low : s%64 = 48 := by
    apply Classical.byContradiction; intro h
    simp [label,h] at live
  have nonempty : bucket (s/64%256) ≠ 0 := by
    intro h
    simp [label,low,h] at live
  have hl := all_checked (s/64%256) (Nat.mod_lt _ (by decide))
  unfold checkBucket at hl
  simp only [beq_eq_false_iff_ne.mpr nonempty,Bool.false_or] at hl
  have hh := List.all_eq_true.mp hl (s/16384) (List.mem_range.mpr (by omega))
  have he : stateAt (s/64%256) (s/16384) = s := by unfold stateAt; omega
  rw [he] at hh
  simp only [validateState,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt live), Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true] at hh
  refine ⟨hh.1, ?_⟩
  intro short u hu
  have all := hh.2.resolve_left (by simpa using short)
  exact of_decide_eq_true (List.all_eq_true.mp all u (List.mem_range.mpr hu))

private theorem start_label : label 800880 = 1 := by decide +kernel

attribute [irreducible] physical

private theorem trajectory (x : Nat → Bool) (start : physical x 0 = 800880) :
    ∀ m, m < 19 → 0 < label (physical x m) ∧ label (physical x m) ≤ m+1 := by
  intro m
  induction m with
  | zero => intro _; rw [start,start_label]; decide
  | succ m ih =>
    intro hm
    have ⟨live,early⟩ := ih (by omega)
    have small : physical x m < 1048576 := by unfold physical window; exact enc_lt _ 20
    obtain ⟨u,hu,he⟩ := physical_step x m
    rw [he]
    have ⟨hl,hr⟩ := (valid (s := physical x m) small live).2 (by omega) u hu
    exact ⟨hl, by omega⟩

/-- Twenty matching cells already exclude a gate opening at all nineteen
    block times 0 through 18, for every completion of the spatial tail. -/
theorem twenty_sites_closed (x : Nat → Bool)
    (h : ∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p) :
    ∀ m, m < 19 → ¬ Opens (drv clock x (4*m)) := by
  intro m hm ⟨h7,h8⟩
  have live := (trajectory x (initial x h) m hm).1
  have small : physical x m < 1048576 := by unfold physical window; exact enc_lt _ 20
  have c := (valid (s := physical x m) small live).1
  simp only [shut,physical,bit_prefix _ (show 6 < width by decide),
    bit_prefix _ (show 7 < width by decide)] at c
  simp [h7,h8] at c

theorem two_relay_closed (x : Nat → Bool)
    (h : ∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p)
    (_h21 : x 21 = false) (_h22 : x 22 = false) :
    ∀ m, m < 19 → ¬ Opens (drv clock x (4*m)) := twenty_sites_closed x h

end RelayDelay
