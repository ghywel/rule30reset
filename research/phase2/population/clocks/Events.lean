module
public import Twins

/-!
# A radius-one automaton on Rule 30 events

An unchanged site has one label regardless of its colour. The other
labels record a birth with its black neighbour to the east or west,
or a death. The event update uses these labels alone. Even their Boolean
flip flags determine the original row given a white eastern exterior.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Events
open Rule30Jen Rule30Realization Rule30Census

inductive Event where
  | still | east | west | death
  deriving DecidableEq

abbrev Signals := Int → Event

def label : Bool → Bool → Bool → Event
  | false, false, true => .east
  | true, false, false => .west
  | true, true, _ => .death
  | _, _, _ => .still

def encode (x : Row) (j : Int) := label (x (j-1)) (x j) (x (j+1))

def moved : Event → Bool
  | .still => false
  | _ => true

def mask (x : Row) (j : Int) : Bool := moved (encode x j)

theorem flip (x : Row) (j : Int) : mask x j = xor (x j) (child x j) := by
  unfold mask encode child
  cases x (j-1) <;> cases x j <;> cases x (j+1) <;> rfl

theorem rule210 (x : Row) (j : Int) :
    mask x j = xor (x (j-1)) (!x j && x (j+1)) := by
  unfold mask encode
  cases x (j-1) <;> cases x j <;> cases x (j+1) <;> rfl

/-- Illegal input triples are left undefined. -/
def update : Event → Event → Event → Option Event
  | .still, .still, .still => some .still
  | .still, .still, .death => some .still
  | .still, .still, .east => some .east
  | .still, .still, .west => some .still
  | .still, .death, .still => some .west
  | .still, .death, .death => some .west
  | .still, .death, .west => some .still
  | .still, .east, .still => some .still
  | .still, .west, .still => some .death
  | .still, .west, .east => some .death
  | .death, .still, .still => some .east
  | .death, .death, .still => some .still
  | .death, .death, .death => some .still
  | .death, .death, .west => some .east
  | .death, .west, .still => some .still
  | .death, .west, .east => some .still
  | .east, .still, .still => some .death
  | .east, .still, .death => some .death
  | .east, .still, .west => some .death
  | .west, .still, .still => some .west
  | .west, .still, .east => some .still
  | .west, .east, .still => some .death
  | _, _, _ => none

def patterns : List (Event × Event × Event) :=
  let bits := [false,true]
  let words := bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.flatMap fun d => bits.map fun e => (label a b c,label b c d,label c d e)
  words.eraseDups

theorem legal_count : patterns.length = 22 := by decide

set_option maxHeartbeats 1000000 in
theorem legal_iff (a b c : Event) : (a,b,c) ∈ patterns ↔ update a b c ≠ none := by
  cases a <;> cases b <;> cases c <;> decide

/-- An arbitrary five-cell parent both validates the input triple and
forces the correct event in the next row. -/
theorem local_correct (a b c d e : Bool) :
    update (label a b c) (label b c d) (label c d e) =
    some (label (rule a b c) (rule b c d) (rule c d e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem intertwine (x : Row) (j : Int) :
    update (encode x (j-1)) (encode x j) (encode x (j+1)) =
    some (encode (child x) j) := by
  unfold encode child
  rw [show j-1+1=j by omega,show j+1-1=j by omega]
  exact local_correct _ _ _ _ _

/-- The default value is never reached on events encoded from a row. -/
def tick (f : Signals) (j : Int) : Event :=
  (update (f (j-1)) (f j) (f (j+1))).getD .still

theorem tick_correct (x : Row) : tick (encode x) = encode (child x) := by
  funext j
  rw [tick,intertwine]
  rfl

def run (f : Signals) : Nat → Signals
  | 0 => f
  | k+1 => tick (run f k)

theorem run_correct (r : Row) (t : Nat) : run (encode r) t = encode (evol r t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,tick_correct]
    rfl

def founder (j : Int) : Event :=
  if j = -1 then .east else if j = 1 then .west else .still

theorem initial : encode seed = founder := by
  funext j
  unfold encode founder seed
  by_cases a : j = -1
  · subst j
    rfl
  by_cases b : j = 1
  · subst j
    rfl
  simp only [a,b,show j-1 ≠ 0 by omega,show j+1 ≠ 0 by omega,
    decide_false,ite_false]
  cases decide (j = 0) <;> rfl

theorem seed_correct (t : Nat) : run founder t = encode (cell t) := by
  rw [← initial,run_correct,show evol seed t = cell t from funext (evol_seed t)]

theorem seed_flip (t : Nat) (j : Int) :
    moved (run founder t j) = xor (cell t j) (cell (t+1) j) := by
  rw [seed_correct]
  exact flip (cell t) j

/-- The colour two places east is needed only if the corresponding
flag is zero. -/
theorem inverse (x : Row) (j : Int) :
    x j = xor (mask x (j+1)) (!mask x (j+2) && x (j+2)) := by
  rw [rule210,rule210,show j+1-1=j by omega,show j+1+1=j+2 by omega,
    show j+2-1=j+1 by omega]
  cases x j <;> cases x (j+1) <;> cases x (j+2) <;> cases x (j+2+1) <;> rfl

/-- Read the even and odd lanes separately. Supply the colour at j+2k
to start the scan. -/
def recover (f : Row) (j : Int) : Nat → Bool → Bool
  | 0, z => z
  | k+1, z => xor (f (j+1)) (!f (j+2) && recover f (j+2) k z)

theorem recover_correct (x : Row) (j : Int) (k : Nat) :
    recover (mask x) j k (x (j+2*(k : Int))) = x j := by
  induction k generalizing j with
  | zero => simp [recover]
  | succ k ih =>
    rw [recover,show j+2*↑(k+1)=j+2+2*↑k by omega,ih]
    exact (inverse x j).symm

variable {x y : Row}

theorem ambiguity (same : mask x = mask y) (j : Int) :
    x j ≠ y j ↔ mask x (j+2) = false ∧ x (j+2) ≠ y (j+2) := by
  rw [inverse x j,inverse y j,← same]
  cases mask x (j+1) <;> cases mask x (j+2) <;>
    cases x (j+2) <;> cases y (j+2) <;> decide

/-- Any ambiguity propagates east on one parity forever. A single
later flip on that parity determines the bit. -/
theorem eastward (same : mask x = mask y) {j : Int} (h : x j ≠ y j) (k : Nat) :
    x (j+2*(k : Int)) ≠ y (j+2*(k : Int)) ∧ mask x (j+2*(k : Int)+2) = false := by
  have diff (n : Nat) : x (j+2*(n : Int)) ≠ y (j+2*(n : Int)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show j+2*↑(n+1)=j+2*↑n+2 by omega]
      exact ((ambiguity same _).mp ih).2
  exact ⟨diff k,((ambiguity same _).mp (diff k)).1⟩

theorem determined (same : mask x = mask y) (j : Int) (k : Nat)
    (hit : mask x (j+2*(k : Int)+2) = true) : x j = y j := by
  apply Classical.byContradiction
  intro h
  exact Bool.false_ne_true ((eastward same h k).2.symm.trans hit)

/-- Agreement sufficiently far east can replace the white boundary. -/
theorem unique_tail (same : mask x = mask y) {b : Int} (out : ∀ i, b ≤ i → x i = y i) :
    x = y := by
  funext j
  let k := (b-j).toNat
  have bound : b ≤ j+2*(k : Int) := by unfold k; omega
  rw [← recover_correct x j k,← recover_correct y j k,same,out _ bound]

theorem unique_mask (same : mask x = mask y) {b c : Int}
    (p : ∀ i, b ≤ i → x i = false) (q : ∀ i, c ≤ i → y i = false) : x = y := by
  apply unique_tail same (b := max b c)
  intro i h
  rw [p i (by omega),q i (by omega)]

end Ruliology.CellularAutomata.Rule30Events
