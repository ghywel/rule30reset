import Ruliology.CellularAutomata.Rule30Ether

/-! The sharp finite bound for a kick once in four samples beside an alternating
column. An eastern row can read the rhythm for at most 28, 29, 30 or 31 samples
when the first kick is at sample 0, 1, 2 or 3 respectively. The previously
known eventual exclusion is Rule30UniformEntry.no_pure_four. The finite test
uses binary prefix trees, with bit zero of an eastern row at physical site one.
A white observation reads that first bit. Pulling a tree back by Rule 30 uses
two neighbouring input bits as memory. Identical constant branches collapse. -/
namespace FourKick

open Ruliology.CellularAutomata
open Rule30Ether Rule30Jen

private inductive Tree where
  | leaf (value : Bool)
  | node (lo hi : Tree)
  deriving DecidableEq

private def fork : Tree → Tree → Tree
  | .leaf false, .leaf false => .leaf false
  | .leaf true, .leaf true => .leaf true
  | lo, hi => .node lo hi

private def tail (x : Nat → Bool) : Nat → Bool := fun i => x (i+1)

private def read : Tree → (Nat → Bool) → Bool
  | .leaf b, _ => b
  | .node l r, x => if x 0 then read r (tail x) else read l (tail x)

private theorem read_fork (l r : Tree) (x : Nat → Bool) :
    read (fork l r) x = if x 0 then read r (tail x) else read l (tail x) := by
  cases l with
  | leaf b =>
    cases r with
    | leaf c => cases b <;> cases c <;> cases h : x 0 <;> simp [fork, read, h]
    | node u v => cases b <;> rfl
  | node u v => rfl

/-- Read the target tree after one tick, when the western and current input
bits are already known and the as-yet unread row starts at the next bit. -/
private def descend : Tree → Bool → Bool → Tree
  | .leaf k, _, _ => .leaf k
  | .node l r, a, b =>
    fork (if rule a b false then descend r b false else descend l b false)
         (if rule a b true then descend r b true else descend l b true)

private def pre (a : Bool) (t : Tree) := fork (descend t a false) (descend t a true)

private def step (a : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => rule a (x 0) (x 1)
  | i+1 => rule (x i) (x (i+1)) (x (i+2))

private theorem tail_step (a : Bool) (x : Nat → Bool) :
    tail (step a x) = step (x 0) (tail x) := by
  funext i
  cases i <;> rfl

private theorem descend_sound (t : Tree) (a : Bool) (x : Nat → Bool) :
    read (descend t a (x 0)) (tail x) = read t (step a x) := by
  induction t generalizing a x with
  | leaf v => rfl
  | node l r hl hr =>
    rw [descend, read_fork, read]
    rw [tail_step]
    change (if x 1 then _ else _) = (if rule a (x 0) (x 1) then _ else _)
    cases h : x 1 <;> cases k : rule a (x 0) (x 1) <;>
      simp only [h] at k <;>
      simp only [k, Bool.false_eq_true, ite_false, ite_true] <;>
      first | simpa only [tail, h] using hl (x 0) (tail x)
            | simpa only [tail, h] using hr (x 0) (tail x)

private theorem pre_sound (t : Tree) (a : Bool) (x : Nat → Bool) :
    read (pre a t) x = read t (step a x) := by
  rw [pre, read_fork, ← descend_sound t a x]
  cases x 0 <;> rfl

private def observe (b : Bool) (t : Tree) : Tree :=
  let (l,r) := match t with
    | .leaf v => (Tree.leaf v, Tree.leaf v)
    | .node l r => (l,r)
  if b then fork (.leaf false) r else fork l (.leaf false)

private theorem observe_iff (t : Tree) (b : Bool) (x : Nat → Bool) :
    read (observe b t) x = true ↔ x 0 = b ∧ read t x = true := by
  cases t <;> cases b <;> cases h : x 0 <;> simp [observe, read_fork, read, h]

/- From a black tick, the first reading is at the following white tick. -/
private def prepend (b : Bool) (s : Tree) : Tree := pre true (observe b (pre false s))

private def target (offset : Nat) : Nat → Tree
  | 0 => .leaf true
  | n+1 => prepend (decide ((n+offset) % 4 = 0)) (target offset n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem impossibility : target 0 29 = .leaf false := by decide +kernel

private def east (F : Nat → Nat → Bool) (T : Nat) : Nat → Bool := fun i => F T (i+1)

private theorem step_east {F : Nat → Nat → Bool} (hr : IsR30 F) (T : Nat) :
    step (F T 0) (east F T) = east F (T+1) := by
  funext i
  cases i with
  | zero => exact (hr T 0).symm
  | succ i => exact (hr T (i+1)).symm

/-- The drive alternates from the black tick at T, over the stated window. -/
def Clock (F : Nat → Nat → Bool) (T n : Nat) : Prop :=
  ∀ s < n, F (T+2*s) 0 = true ∧ F (T+2*s+1) 0 = false

/-- The first kick occurs at white sample j, then once per four samples. -/
def Rhythm (F : Nat → Nat → Bool) (T j n : Nat) : Prop :=
  ∀ s < n, F (T+2*s+1) 1 = decide (s%4 = j)

private theorem target_iff {F : Nat → Nat → Bool} (hr : IsR30 F)
    (offset n T : Nat) (clock : Clock F T n) :
    read (target offset n) (east F T) = true ↔
    ∀ s < n, F (T+2*s+1) 1 = decide ((n-1-s+offset)%4 = 0) := by
  induction n generalizing T with
  | zero => simp [target, read]
  | succ n ih =>
    obtain ⟨black,white⟩ := clock 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at black white
    have later : Clock F (T+2) n := by
      intro s hs
      simpa only [show T+2+2*s=T+2*(s+1) by omega] using clock (s+1) (by omega)
    have black_step : step true (east F T) = east F (T+1) := black ▸ step_east hr T
    have white_step : step false (east F (T+1)) = east F (T+2) := white ▸ step_east hr (T+1)
    rw [target, prepend, pre_sound, black_step, observe_iff, pre_sound, white_step, ih _ later]
    constructor
    · rintro ⟨first, rest⟩ s hs
      cases s with
      | zero => simpa [east] using first
      | succ s =>
        simpa only [show T+2+2*s=T+2*(s+1) by omega,
          show n-1-s=n+1-1-(s+1) by omega] using rest s (by omega)
    · intro h
      constructor
      · simpa [east] using h 0 (by omega)
      · intro s hs
        simpa only [show T+2+2*s=T+2*(s+1) by omega,
          show n-1-s=n+1-1-(s+1) by omega] using h (s+1) (by omega)

/-- All four sharp upper bounds. A kick-first attempt has at most 28 samples;
    j whites before the first kick increase that bound by j. -/
theorem four_kick_limit {F : Nat → Nat → Bool} (hr : IsR30 F) (T j : Nat) (hj : j < 4)
    (clock : Clock F T (29+j)) : ¬ Rhythm F T j (29+j) := by
  intro h
  let B := T+2*j
  have clk : Clock F B 29 := by
    intro s hs
    simpa only [B, show T+2*j+2*s=T+2*(j+s) by omega] using clock (j+s) (by omega)
  have impossible := (target_iff hr 0 29 B clk).2 (by
    intro s hs
    have e : ((j+s)%4 = j) ↔ ((29-1-s+0)%4=0) := by omega
    simpa only [B, show T+2*j+2*s=T+2*(j+s) by omega, e] using h (j+s) (by omega))
  rw [impossibility] at impossible
  contradiction

/-- Every window of 32 white samples breaks each proposed phase, at any
    black restart, even when the drive is prescribed only for that window. -/
theorem mismatch_in_every_32 {F : Nat → Nat → Bool} (hr : IsR30 F) (T j : Nat)
    (hj : j < 4) (clock : Clock F T 32) :
    ∃ s < 32, F (T+2*s+1) 1 ≠ decide (s%4=j) := by
  apply Classical.byContradiction
  intro none
  apply four_kick_limit hr T j hj (fun s hs => clock s (by omega))
  intro s hs
  exact Classical.byContradiction fun mismatch => none ⟨s, by omega, mismatch⟩

/-- The witness in the registered phase-zero SAT replay, little-endian by site.
    Its three even restarts attain the other phase bounds. -/
private def witness : Nat := 0b11111111111111111111111100111111111111110000000000111101011101

private def diagram := drv (fun t => decide (t%2=0)) (fun p => witness.testBit (p-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness_read : read (target 1 31) (east diagram 0) = true := by decide +kernel

/-- At each phase j, 28+j consecutive samples are attained on a real right
    half. Together with four_kick_limit this determines the maximum exactly. -/
theorem four_kick_attained (j : Nat) (hj : j<4) :
    ∃ F T, IsR30 F ∧ Clock F T (28+j) ∧ Rhythm F T j (28+j) := by
  have clock : ∀ n, Clock diagram 0 n := by
    intro n s hs
    simp only [diagram, drv_col0, Nat.zero_add]
    constructor <;> simp <;> omega
  have hd : IsR30 diagram := drv_isR30 _ _
  have bits := (target_iff hd 1 31 0 (clock _)).1 witness_read
  refine ⟨diagram,2*(3-j),drv_isR30 _ _,?_,?_⟩
  · intro s hs
    simpa only [Nat.zero_add, show 2*(3-j)+2*s=2*(3-j+s) by omega] using
      clock 31 (3-j+s) (by omega)
  · intro s hs
    have e : ((31-1-(3-j+s)+1)%4=0) ↔ (s%4=j) := by omega
    simpa only [Nat.zero_add, show 2*(3-j)+2*s=2*(3-j+s) by omega, e] using
      bits (3-j+s) (by omega)

end FourKick
