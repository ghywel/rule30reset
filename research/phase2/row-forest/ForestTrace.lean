import ForestPacketBridge
import Physical32

/-! Finite certificate for the two sweeps which meet at depth 62,579.
The clock rows come from the singleton at an absolute multiple of 32.
The monitor checks membership in a certified physical clock region on every read. -/
namespace M269.Trace

open Ruliology.CellularAutomata Rule30UniversalLeftSide M269.Physical32
open RowForest.Clock RowForest.PacketBridge

def width := 88756
def epoch := 118528

private def table : Array Nat := Array.ofFn (fun i : Fin 32 => rowAt width epochRow i.val)
def model (w t : Nat) : Bool :=
  let row := table[t % 32]?.getD 0
  let block := (row >>> (w / 256 * 256)) % 2^256
  block.testBit (w % 256)

theorem sample {w : Nat} (hw : w < width) (t : Nat) :
    singletonWheel w (epoch+t%32) = model w t := by
  simp only [model, table, Array.getElem?_ofFn, dite_eq_left (Nat.mod_lt t (by decide : 0 < 32)), Option.getD_some]
  simp only [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt w (by decide : 0 < 256)),
    Bool.true_and, Nat.testBit_shiftRight, show w / 256 * 256 + w % 256 = w by omega]
  exact sample_row hw (t%32)

structure Cursor where
  depth : Nat
  delay : Nat
  valid : Bool
deriving DecidableEq

def step (zone : Nat → Nat → Bool) (r : Nat) (s : Cursor) : Cursor :=
  let w := s.depth+s.delay
  let t := r+s.delay
  ⟨s.depth+1, s.delay + (if model w t then 0 else 1), s.valid && zone w t⟩

def run (f : Cursor → Cursor) (s : Cursor) : Nat → Cursor
  | 0 => s
  | n+1 => f (run f s n)

theorem run_add (f : Cursor → Cursor) (s : Cursor) (a b : Nat) :
    run f s (a+b) = run f (run f s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

/-- Evaluate the same steps with logarithmic recursion depth in the kernel. -/
def halves (f : Cursor → Cursor) : Nat → Nat → Cursor → Cursor
  | 0, _, s => s
  | k+1, n, s =>
    let z := halves f k (n/2) (halves f k (n/2) s)
    if n%2=1 then f z else z

theorem halves_eq (f : Cursor → Cursor) (k n : Nat) (s : Cursor) (bound : n<2^k) :
    halves f k n s = run f s n := by
  induction k generalizing n s with
  | zero =>
    have : n=0 := by simpa using bound
    subst n; rfl
  | succ k ih =>
    have small : n/2 < 2^k := by rw [Nat.pow_succ] at bound; omega
    simp only [halves,ih _ _ small,←run_add]
    split
    · next h =>
        calc
          _ = run f s (n/2+n/2+1) := rfl
          _ = _ := congrArg (run f s) (by omega)
    · next h => congr 1; omega

def trace (zone : Nat → Nat → Bool) (r d : Nat) : Cursor :=
  halves (step zone r) (d.log2+1) d ⟨0,0,true⟩

theorem extend_trace {zone : Nat → Nat → Bool} {r d n : Nat} {a b : Cursor}
    (before : trace zone r d = a)
    (part : halves (step zone r) (n.log2+1) n a = b) :
    trace zone r (d+n) = b := by
  simp only [trace, halves_eq _ _ _ _ Nat.lt_log2_self] at *
  rw [run_add, before, part]

theorem trace_sound (zone : Nat → Nat → Bool) (r d : Nat) :
    (trace zone r d).depth = d ∧ (trace zone r d).delay = waits model r d ∧
    ((trace zone r d).valid = true → ∀ i < d,
      zone (i+waits model r i) (r+waits model r i) = true) := by
  simp only [trace, halves_eq _ _ _ _ Nat.lt_log2_self]
  induction d with
  | zero => simp [run,waits]
  | succ d ih =>
    obtain ⟨dep,del,ok⟩ := ih
    simp only [run,step,dep,del,waits,Bool.and_eq_true, true_and]
    rintro ⟨prev,last⟩ i hi
    by_cases eq : i=d
    · simpa [eq] using last
    · exact ok prev i (by omega)

end M269.Trace
