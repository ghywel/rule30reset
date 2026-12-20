module
public import Seven
public import Ruliology.CellularAutomata.Rule30BlackRuns

/-! A finite centre word forcing the eastern marker even during a centre double. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastWord
open Rule30Jen Rule30GapFive Rule30BlackRuns

def tr (t : Nat) (p : Int) : Nat → List Bool
  | 0 => []
  | n+1 => cell t p :: tr (t+1) p n

/-- Return the cell at +1 AFTER each of the specified driver ticks. -/
def play : List Bool → List Bool → List Bool
  | [], _ => []
  | d :: ds, xs =>
    let ys := stepRow d xs
    ys.headD false :: play ds ys

theorem play_trace (t n : Nat) :
    play (tr t 0 n) (rowAt t 1 (n+1)) = tr (t+1) 1 n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have eq : stepRow (cell t 0) (rowAt t 1 (n+1+1)) = rowAt (t+1) 1 (n+1) :=
      stepRow_rowAt t (n+1) 1
    simp only [tr, play, eq, ih]
    rfl

def suffix : List Bool :=
  [false,false,true,true,false,false,true,false,true,false,false,false,true,false,true,false,true]

def Driver (a : Nat) : Prop :=
  (∀ i, i < 36 → cell (a+i) 0 = true) ∧ tr (a+36) 0 17 = suffix

set_option maxHeartbeats 1000000 in
theorem shielded (t : Nat) (s : tr t 0 17 = suffix)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ 4 →
      cell t (0 + 2 * (i : Int) - 1) = false ∧ cell t (0 + 2 * (i : Int)) = true) :
    tr (t+2) 1 16 = marker := by
  have e := congrArg List.tail (play_trace t 17)
  rw [s] at e
  have r : rowAt t 1 18 = cell t 1 :: cell t 2 :: cell t 3 :: cell t 4 ::
      cell t 5 :: cell t 6 :: cell t 7 :: cell t 8 :: rowAt t 9 10 := rfl
  have at1 : cell t 1 = false ∧ cell t 2 = true := h 1 (by decide) (by decide)
  have at2 : cell t 3 = false ∧ cell t 4 = true := h 2 (by decide) (by decide)
  have at3 : cell t 5 = false ∧ cell t 6 = true := h 3 (by decide) (by decide)
  have at4 : cell t 7 = false ∧ cell t 8 = true := h 4 (by decide) (by decide)
  rw [r,at1.1,at1.2,at2.1,at2.2,at3.1,at3.2,at4.1,at4.2] at e
  exact e.symm

theorem forced {a : Nat} (h : Driver a) :
    Reads (a+38) ∧ cell (a+38) 0=true ∧ cell (a+39) 0=true := by
  have y := shielded (a+36) h.2 (black_shield 0 4 a h.1)
  have s := h.2
  simp only [tr,suffix,List.cons.injEq] at s
  exact ⟨y,s.2.2.1,s.2.2.2.1⟩

end Ruliology.CellularAutomata.Rule30EastWord
