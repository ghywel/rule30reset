import TracePairs

/-! The time-n interior is independent of all observed pair histories up
to n-1 *and* of the one-step eastern forecast target at n, on a fair row.
This finite-fibre statement supplies the physical channel’s counted input. -/
namespace PairRateChannel
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window)
open TracePairs (Row Read Fits finite_fibre)

def terminalRead (p : Int) (n j : Nat) : Read := TracePairs.cell (p-1-j) n

theorem terminal_fibre_cone (p : Int) (n k : Nat) (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (terminalRead p n) k base word x ∧
      (∀ (t : Nat) (q : Int), p-n ≤ q-t → evol x t q = evol base t q) ∧
      ∀ y, Fits (terminalRead p n) k base word y → y=x := by
  obtain ⟨x,h,uniq⟩ := finite_fibre (terminalRead p n) k (by
    intro i j hij hj
    change p-1-j-n < p-1-i-n; omega) base word
  have safe (q : Int) (hq : p-n ≤ q) : x q = base q := by
    apply h.1
    intro j _
    change q ≠ p-1-j-n
    omega
  refine ⟨x,h,?_,uniq⟩
  intro t j hj
  exact evol_window (fun q hq _ => safe q (by omega))

theorem terminal_fibre (p : Int) (n k : Nat) (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (terminalRead p n) k base word x ∧
      (∀ t ≤ n, evol x t p = evol base t p) ∧
      (∀ t < n, evol x t (p-1) = evol base t (p-1)) ∧
      ∀ y, Fits (terminalRead p n) k base word y → y=x := by
  obtain ⟨x,h,cone,uniq⟩ := terminal_fibre_cone p n k base word
  exact ⟨x,h,fun t ht => cone t p (by omega), fun t ht => cone t (p-1) (by omega),uniq⟩

/-- Two consecutive final west samples, the free orbit coordinates used in
the physical multiplicity counter. -/
def countEnd (p : Int) (n j : Nat) : Read := TracePairs.cell (p-1) (n+j)

/-- Fix every initial bit except the two free pivots in a length-(n+2) pair.
Each assignment of the two final west samples then has exactly one preimage,
preserving the other west samples, all earlier east samples, and the XOR of
the final east sample with the penultimate west one. -/
theorem canonical_count_fibre (p : Int) (n : Nat) (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (countEnd p n) 2 base word x ∧
      (∀ t < n, evol x t (p-1) = evol base t (p-1)) ∧
      (∀ t ≤ n, evol x t p = evol base t p) ∧
      xor (evol x (n+1) p) (evol x n (p-1)) = xor (evol base (n+1) p) (evol base n (p-1)) ∧
      ∀ y, Fits (countEnd p n) 2 base word y → y=x := by
  obtain ⟨x,h,uniq⟩ := finite_fibre (countEnd p n) 2 (by
    intro i j hij _
    change p-1-(n+j:Nat) < p-1-(n+i:Nat)
    omega) base word
  have safe (t : Nat) (q : Int) (hq : p-n ≤ q-t) : evol x t q = evol base t q := by
    apply evol_window
    intro z hz _
    apply h.1
    intro j _
    change z ≠ p-1-(n+j:Nat)
    omega
  have cancel (l c r : Bool) : xor (Ruliology.CellularAutomata.Rule30Jen.rule l c r) l = (c || r) := by
    cases l <;> cases c <;> cases r <;> rfl
  refine ⟨x,h,fun t ht => safe t (p-1) (by omega),fun t ht => safe t p (by omega),?_,uniq⟩
  simp only [evol,cancel,safe n p (by omega),safe n (p+1) (by omega)]

end PairRateChannel
