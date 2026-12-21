module
public import Parity

/-!
# A list of eastern empty dates replaces a column

s is a white date in the observed column. e k is the empty flag
into date s+k+1 on its east. The old eastern colour is never an input.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Decode
open Rule30Jen

abbrev Trace := Nat → Bool

/-- Returns E at s+k+1. -/
def east (c e : Trace) : Nat → Bool
  | 0 => !e 0
  | k+1 => !(e (k+1) || (c (k+1) && east c e k))

/-- At depth m and date s+k+1 return sites j−m and j−m+1.
Only c through k+1+m and e through k+m can be read. -/
def read (c e : Trace) : Nat → Nat → Bool × Bool
  | 0, k => (c (k+1),east c e k)
  | m+1, k =>
    let z := read c e m k
    (xor (read c e m (k+1)).1 (z.1 || z.2), z.1)

def emptyWest (c e : Trace) (k : Nat) :=
  !((read c e 1 k).1 || (read c e 1 (k+1)).1)

variable {x : History} {s : Nat} {j : Int}

def colours (x : History) (s : Nat) (j : Int) : Trace := fun i => x (s+i) j
def flags (x : History) (s : Nat) (j : Int) : Trace := fun i => emptyAt x (s+i) (j+1)

theorem east_ok (law : Law x) (reset : x s j = false) (k : Nat) :
    east (colours x s j) (flags x s j) k = x (s+k+1) (j+1) := by
  have step (t : Nat) : x (t+1) (j+1) =
      !(emptyAt x t (j+1) || (x t j && x t (j+1))) := by
    rw [emptyAt,law t (j+1),Int.add_sub_cancel]
    exact (show ∀ a b c : Bool, rule a b c = !(!(b || rule a b c) || (a && b)) by decide) _ _ _
  induction k with
  | zero => simpa [east,flags,reset] using (step s).symm
  | succ k ih =>
    rw [east,ih,step (s+k.succ)]
    rfl

theorem recover (law : Law x) (reset : x s j = false) (m k : Nat) :
    read (colours x s j) (flags x s j) m k =
      (x (s+k+1) (j-m), x (s+k+1) (j-m+1)) := by
  induction m generalizing k with
  | zero => simp [read,colours,←Nat.add_assoc,east_ok law reset]
  | succ m ih =>
    rw [read,ih,ih]
    simp only [←Nat.add_assoc,law (s+k+1) (j-m),show j-↑(m+1:Nat)=j-m-1 by omega,
      Int.sub_add_cancel,Prod.mk.injEq,and_true]
    exact (show ∀ a b c : Bool, xor (rule a b c) (b||c)=a by decide) _ _ _

/-- For a complete centre word take s two dates before its first birth.
The flag e 0 is the one extra eastern report into the separating white. -/
theorem interruptions (law : Law x) (reset : x s j = false) (k : Nat) :
    emptyWest (colours x s j) (flags x s j) k = emptyAt x (s+k+1) (j-1) := by
  rw [emptyWest,recover law reset,recover law reset,emptyAt,←Nat.add_assoc]
  rfl

end Ruliology.CellularAutomata.Rule30EventWords.Decode
