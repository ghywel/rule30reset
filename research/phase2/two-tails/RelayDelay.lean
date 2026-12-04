import EtherGateShield
import Ruliology.CellularAutomata.Rule30DrivenPrefix
import Ruliology.CellularAutomata.Rule30WhiteEnd
import Std.Data.TreeSet

/-! Nineteen closed gate readings from twenty cells of the ether. Bit zero
    represents site 1. Between four-tick blocks the checker admits all
    sixteen fillings of the next four sites, independently at each block. -/
namespace RelayDelay

open Ruliology.CellularAutomata Rule30Ether Rule30Jen Rule30DrivenPrefix Rule30WhiteEnd
open EtherGateShield

private def width := 20
private def block (a : Nat) := step false (step true (step false (step true a)))
private def edge (s u : Nat) := block (s + 2^width * u) % 2^width
private def advance (xs : List Nat) : List Nat :=
  (Std.TreeSet.ofList (xs.flatMap fun s => (List.range 16).map (edge s))).toList
private def shut (s : Nat) : Bool := s.testBit 6 || s.testBit 7
private def safe : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, xs => xs.all shut && safe n (advance xs)

private theorem mem_advance {s u : Nat} {xs : List Nat} (hs : s ∈ xs) (hu : u < 16) :
    edge s u ∈ advance xs := by
  simp only [advance, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩⟩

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

private theorem sound (x : Nat → Bool) (d b : Nat) (xs : List Nat)
    (hs : safe d xs = true) (hmem : physical x b ∈ xs) :
    ∀ i < d, shut (physical x (b+i)) = true := by
  induction d generalizing xs b with
  | zero => simp
  | succ d ih =>
    simp only [safe,Bool.and_eq_true] at hs
    intro i hi
    cases i with
    | zero => simpa using List.all_eq_true.mp hs.1 _ hmem
    | succ i =>
      obtain ⟨u, hu, h⟩ := physical_step x b
      have hm : physical x (b+1) ∈ advance xs := h ▸ mem_advance hmem hu
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih (b+1) (advance xs) hs.2 hm i (by omega)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem strip_safe : safe 19 [800880] = true := by decide +kernel

/-- Twenty matching cells already exclude a gate opening at all nineteen
    block times 0 through 18, for every completion of the spatial tail. -/
theorem twenty_sites_closed (x : Nat → Bool)
    (h : ∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p) :
    ∀ m, m < 19 → ¬ Opens (drv clock x (4*m)) := by
  intro m hm ⟨h7,h8⟩
  have hmem : physical x 0 ∈ [800880] := by simp [initial x h]
  have c := sound x 19 0 _ strip_safe hmem m hm
  simp only [Nat.zero_add,shut,physical,bit_prefix _ (show 6 < width by decide),
    bit_prefix _ (show 7 < width by decide)] at c
  simp [h7,h8] at c

theorem two_relay_closed (x : Nat → Bool)
    (h : ∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p)
    (_h21 : x 21 = false) (_h22 : x 22 = false) :
    ∀ m, m < 19 → ¬ Opens (drv clock x (4*m)) := twenty_sites_closed x h

end RelayDelay
