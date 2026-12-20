module
public import Branches

/-!
# Reading a white interval from the two central sites

A string of r zero symbols in the (C,Y) alphabet specifies exactly
the interval [1-r,r]. On the next tick the two sites read the two
outer cells of the original row separately.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Interval
open Rule30Jen

def White (s r : Nat) := ∀ j : Int, 1-(r:Int) ≤ j → j ≤ r → cell s j = false

def Zeros (s r : Nat) := ∀ i < r, Y (s+i) = false

private theorem both (s : Nat) : Y s = false ↔ C s = false ∧ cell s 1 = false := by
  change (C s || cell s 1) = false ↔ _
  simp

private theorem step (s r : Nat) : Zeros s (r+1) ↔ Y s = false ∧ Zeros (s+1) r := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i l
    rw [show s+1+i=s+(i+1) by omega]
    exact h _ (by omega)
  · rintro ⟨g,h⟩ i l
    cases i with
    | zero => exact g
    | succ j =>
      rw [show s+(j+1)=s+1+j by omega]
      exact h j (by omega)

theorem shrink {s r : Nat} (h : White s (r+1)) : White (s+1) r := by
  intro j a b
  rw [cell,h (j-1) (by omega) (by omega),h j (by omega) (by omega),
    h (j+1) (by omega) (by omega)]
  rfl

theorem expand {s r : Nat} (g : Y s = false) (h : White (s+1) r) :
    White s (r+1) := by
  obtain ⟨a,b⟩ := (both s).mp g
  have grow (n : Nat) (l : n ≤ r) : White s (n+1) := by
    induction n with
    | zero =>
      intro j f k
      have e : j = 0 ∨ j = 1 := by omega
      rcases e with rfl|rfl
      · exact a
      · exact b
    | succ n ih =>
      have small := ih (by omega)
      intro j f k
      by_cases west : j = -(n:Int)-1
      · have y := h (j+1) (by omega) (by omega)
        rw [cell, show j+1-1=j by omega,small (j+1) (by omega) (by omega),
          small (j+1+1) (by omega) (by omega)] at y
        simpa [rule] using y
      by_cases east : j = (n:Int)+2
      · have y := h (j-1) (by omega) (by omega)
        rw [cell, show j-1+1=j by omega,small (j-1-1) (by omega) (by omega),
          small (j-1) (by omega) (by omega)] at y
        simpa [rule] using y
      exact small j (by omega) (by omega)
  exact grow r (Nat.le_refl _)

theorem interval (s r : Nat) : Zeros s r ↔ White s r := by
  induction r generalizing s with
  | zero => exact ⟨fun _ _ a b => by omega,fun _ _ a => by omega⟩
  | succ r ih =>
    rw [step,ih]
    exact ⟨fun g => expand g.1 g.2, fun h => ⟨(both s).mpr
      ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩,shrink h⟩⟩

theorem outer {s r : Nat} (h : White s r) :
    C (s+r) = cell s (-(r:Int)) ∧ cell (s+r) 1 = cell s ((r:Int)+1) := by
  induction r generalizing s with
  | zero => simp [C]
  | succ r ih =>
    rw [show s+(r+1)=s+1+r by omega]
    obtain ⟨l,e⟩ := ih (shrink h)
    rw [l,e,cell,cell]
    rw [h (-(r:Int)) (by omega) (by omega), h (-(r:Int)+1) (by omega) (by omega),
        h ((r:Int)+1-1) (by omega) (by omega), h ((r:Int)+1) (by omega) (by omega),
        show -((↑(r+1 : Nat)):Int) = -(r:Int)-1 by omega]
    simp [rule]

end Ruliology.CellularAutomata.Rule30Branches.Interval
