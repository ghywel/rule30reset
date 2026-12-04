import EtherGateShield
import Ruliology.CellularAutomata.Rule30DrivenPrefix

/-! Finite physical witnesses for the first-opening times in K122.
    Initial site 1 is bit zero of the hexadecimal numeral. At site 0 the
    driver is black first and alternates. Gates are read at ticks 4m. -/
namespace EtherGateWitness

open Ruliology.CellularAutomata Rule30Ether Rule30DrivenPrefix EtherGateShield

def east (a j : Nat) := a.testBit (j-1)

def firstAt (a site n : Nat) : Prop :=
  let F := drv clock (east a)
  (∀ m, m < n → (F (4*m) (site+7) || F (4*m) (site+8)) = true) ∧
    F (4*n) (site+7) = false ∧ F (4*n) (site+8) = false

private def state (a : Nat) : Nat → Nat
  | 0 => a
  | m+1 =>
    let s := state a m
    step false (step true (step false (step true s)))

private theorem state_eq (a m : Nat) : state a m = packed clock a (4*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 4*(m+1) = 4*m+1+1+1+1 by omega]
    simp only [state, ih, packed, clock_alternates]
    simp [Nat.add_mod,Nat.mul_mod]

private theorem bit (a m i : Nat) :
    (state a m).testBit i = drv clock (east a) (4*m) (i+1) := by
  rw [state_eq]
  exact packed_sound clock (east a) a (fun _ => rfl) (4*m) i

private def gateShut (a site m : Nat) :=
  (state a m).testBit (site+6) || (state a m).testBit (site+7)

private def check (a site n : Nat) :=
  (List.range n).all (gateShut a site) && !(gateShut a site n)

private theorem sound {a site n : Nat} (h : check a site n = true) : firstAt a site n := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
  have seen m : gateShut a site m =
      (drv clock (east a) (4*m) (site+7) || drv clock (east a) (4*m) (site+8)) := by
    simp [gateShut,bit]
  constructor
  · intro m hm
    rw [← seen]
    exact List.all_eq_true.mp h.1 m (List.mem_range.mpr hm)
  · rw [seen] at h
    exact Bool.or_eq_false_iff.mp h.2

/-- The matching sites on the initial east are numbered 1 through k. -/
def etherPrefix (a k : Nat) := ∀ j : Fin k, east a (j.val+1) = ref 0 (j.val+1)

theorem initial_words :
    etherPrefix 0xffff839870 13 ∧
    etherPrefix 0xbda12c2d864e5be0c3870 20 ∧
    etherPrefix 0xa4da12c2d61900f77c3870 21 := by
  unfold etherPrefix
  decide

/-- The one-ring relay takes eight blocks between its two gates. -/
theorem one_ring : firstAt 0xffff839870 7 0 ∧ firstAt 0xffff839870 0 8 := by
  constructor <;> apply sound <;> decide

/-- The two-ring relay opens the three gates east to west at blocks 0, 8 and 19. -/
theorem two_rings :
    firstAt 0xbda12c2d864e5be0c3870 14 0 ∧ firstAt 0xbda12c2d864e5be0c3870 7 8 ∧
    firstAt 0xbda12c2d864e5be0c3870 0 19 := by
  refine ⟨sound ?_, sound ?_, sound ?_⟩ <;> decide

/-- The unconstrained three-ring completion takes one more block at each gate. -/
theorem three_rings :
    firstAt 0xa4da12c2d61900f77c3870 14 1 ∧ firstAt 0xa4da12c2d61900f77c3870 7 9 ∧
    firstAt 0xa4da12c2d61900f77c3870 0 20 := by
  refine ⟨sound ?_, sound ?_, sound ?_⟩ <;> decide

end EtherGateWitness
