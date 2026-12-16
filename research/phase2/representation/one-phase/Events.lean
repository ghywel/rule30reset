import Ruliology.CellularAutomata.Rule30MaskedJen

/-! Three instantaneous messages suffice to accumulate a deeper digit.
    Bits of a row are numbered in increasing depth from a moving right edge.
    The witnesses concern arbitrary input rows, not a lower bound for the seed. -/
namespace Events
open Ruliology.CellularAutomata.Rule30Jen (rule)

def symbol (x y z w : Bool) : Nat :=
  (x && y).toNat + (y && (z || w)).toNat

def takeBit (s : Nat) (mem : Bool) : Bool := if s == 0 then mem else true
def remember (s : Nat) (mem : Bool) : Bool := if s == 0 then mem else s == 1

/-- The input is read at the current tick. The pending bit only matters for silence. -/
theorem step : ∀ x y z w v u mem : Bool, takeBit (symbol x y z w) mem = (x || y) →
    takeBit (symbol (rule x y z) (rule y z w) (rule z w v) (rule w v u))
      (remember (symbol x y z w) mem) = (rule x y z || rule y z w) := by decide +kernel

def update (a : Nat → Bool) (i : Nat) := rule (a i) (a (i+1)) (a (i+2))
def message (a : Nat → Bool) := symbol (a 1) (a 2) (a 3) (a 4)
def total : Nat → (Nat → Nat) → Bool → Bool → Bool
  | 0, _, h, _ => h
  | n+1, stream, h, mem =>
    total n (fun i => stream (i+1)) (xor h (takeBit (stream 0) mem)) (remember (stream 0) mem)

def advance : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, a => a
  | n+1, a => advance n (update a)

def stream (a : Nat → Bool) (t : Nat) := message (advance t a)

/-- Decoding works at every horizon. The initial bit of memory is the first OR. -/
theorem exact_scan (n : Nat) (a : Nat → Bool) (mem : Bool)
    (h : takeBit (message a) mem = (a 1 || a 2)) :
    total n (stream a) (a 0) mem = advance n a 0 := by
  induction n generalizing a mem with
  | zero => rfl
  | succ n ih =>
    simp only [total,stream,advance,h]
    exact ih (update a) _ (step (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) mem h)

theorem start (n : Nat) (a : Nat → Bool) :
    total n (stream a) (a 0) (a 1 || a 2) = advance n a 0 := by
  apply exact_scan
  exact (by decide : ∀ x y z w : Bool, takeBit (symbol x y z w) (x || y) = (x || y)) _ _ _ _

/-- Depths n,n-1,n-2 start at zero. The next five bits are packed little-endian. -/
def toy (m i : Nat) := decide (3 ≤ i) && m.testBit (i-3)
def answer (m : Nat) := advance 3 (toy m) 0
def pair (m t : Nat) :=
  let a := advance t (toy m)
  (a 1 && a 2, a 2 && (a 3 || a 4))

/-- Even a time-dependent binary encoding of each *current* pair, with an
    arbitrary decoder of the three messages, fails for one of five rows. -/
theorem no_bit (enc : Nat → (Bool × Bool) → Bool) (dec : Bool → Bool → Bool → Bool) :
    ¬ ∀ m ∈ [0,1,31,7,8], dec (enc 0 (pair m 0)) (enc 1 (pair m 1)) (enc 2 (pair m 2)) = answer m := by
  intro h
  have a : dec (enc 0 (false,false)) (enc 1 (false,false)) (enc 2 (false,false)) = false := h 0 (by decide)
  have b : dec (enc 0 (false,false)) (enc 1 (true,true))   (enc 2 (false,false)) = true := h 1 (by decide)
  have c : dec (enc 0 (false,false)) (enc 1 (true,false))  (enc 2 (false,false)) = false := h 31 (by decide)
  have d : dec (enc 0 (false,false)) (enc 1 (true,false))  (enc 2 (false,true)) = false := h 7 (by decide)
  have e : dec (enc 0 (false,false)) (enc 1 (false,false)) (enc 2 (false,true)) = true := h 8 (by decide)
  cases u : enc 1 (false,false) <;> cases v : enc 1 (true,true) <;> cases w : enc 1 (true,false) <;> grind

end Events
