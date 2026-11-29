import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen

/-! Exact finite-observation ambiguity for the preceding boundary bit.
The observed word runs west to east, starting at site +1 of the new row. -/
namespace Rule30InversePrefix

open Ruliology.CellularAutomata.Rule30Jen

abbrev Row := Nat → Bool
abbrev Mask := Fin 16

def value (m : Mask) (a b : Bool) : Bool := m.val.testBit (2*a.toNat + b.toNat)

/-- Append a cell to the observed word. The far two predecessor cells can
still be chosen freely. The mask gives the original bit for each choice. -/
def advance (m : Mask) (y : Bool) : Mask :=
  let bit (a b : Bool) := (value m (xor y (a || b)) a).toNat
  ⟨(bit false false + 2*bit false true + 4*bit true false + 8*bit true true)%16,
    Nat.mod_lt _ (by decide)⟩

theorem advance_spec : ∀ m y a b,
    value (advance m y) a b = value m (xor y (a || b)) a := by decide +kernel

def observe : List Bool → Row → Prop
  | [], _ => True
  | y::ys, x => rule (x 0) (x 1) (x 2) = y ∧ observe ys (fun n => x (n+1))

def finish (m : Mask) (word : List Bool) := word.foldl advance m

theorem possible (m : Mask) (word : List Bool) (b : Bool) :
    (∃ x : Row, observe word x ∧ value m (x 0) (x 1) = b) ↔
    ∃ a c : Bool, value (finish m word) a c = b := by
  induction word generalizing m with
  | nil =>
    constructor
    · rintro ⟨x,_,h⟩
      exact ⟨x 0,x 1,h⟩
    · rintro ⟨a,c,h⟩
      exact ⟨fun n => if n=0 then a else c,trivial,by simpa [finish] using h⟩
  | cons y ys ih =>
    change _ ↔ ∃ a c, value (finish (advance m y) ys) a c = b
    rw [← ih]
    have inv : ∀ a d e y : Bool, rule a d e=y ↔ a=xor y (d || e) := by decide
    constructor
    · rintro ⟨x,⟨localBit,rest⟩,out⟩
      refine ⟨fun n => x (n+1),rest,?_⟩
      rw [advance_spec]
      exact (congrArg (fun a => value m a (x 1)) ((inv ..).mp localBit).symm).trans out
    · rintro ⟨x,rest,out⟩
      let row : Row := fun n => match n with
        | 0 => xor y (x 0 || x 1)
        | k+1 => x k
      refine ⟨row,⟨(inv ..).mpr rfl,rest⟩,?_⟩
      simpa only [advance_spec] using out

def ambiguous (m : Mask) : Bool := decide (m.val ≠ 0 ∧ m.val ≠ 15)

private theorem variation : ∀ m : Mask, ambiguous m = true ↔
    ∀ b : Bool, ∃ a c : Bool, value m a c = b := by decide +kernel

/-- Both original wall colours have full infinite witnesses exactly when
the optimal decoder still has a nonconstant mask. -/
theorem ambiguity_iff (word : List Bool) :
    ambiguous (finish 12 word) = true ↔ ∀ b : Bool, ∃ x : Row, observe word x ∧ x 0=b := by
  have initial : ∀ a c : Bool, value 12 a c=a := by decide
  rw [variation]
  simp only [← possible,initial]

def count (m : Mask) : Nat → Nat
  | 0 => (ambiguous m).toNat
  | n+1 => count (advance m false) n + count (advance m true) n

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem counts_words (m : Mask) (n : Nat) : count m n =
    ((words n).map (fun w => (ambiguous (finish m w)).toNat)).sum := by
  induction n generalizing m with
  | zero => simp [words, count, finish]
  | succ n ih =>
    simp [count,words,List.map_append,List.map_map,ih,finish,Function.comp_def]

def live (m : Mask) := m.val=0 ∨ m.val=1 ∨ m.val=2 ∨ m.val=3 ∨
  m.val=12 ∨ m.val=13 ∨ m.val=14 ∨ m.val=15
instance (m : Mask) : Decidable (live m) := by unfold live; infer_instance

private theorem closed : ∀ m : Mask, live m → ∀ b, live (advance m b) := by decide +kernel

private theorem finish_live (word : List Bool) (m : Mask) (h : live m) :
    live (finish m word) := by
  induction word generalizing m with
  | nil => exact h
  | cons y ys ih => exact ih _ (closed m h y)

/-- On an observed half with a white tail, one additional white cell after
the finite word decides whether the preceding bit is ever recoverable.
The two constant predecessor tails witness both possible bits when it is not. -/
theorem white_tail (word : List Bool) :
    ambiguous (finish 12 (word ++ [false])) = true ↔
    value (finish 12 word) false false ≠ value (finish 12 word) true true := by
  have tab : ∀ m : Mask, live m → (ambiguous (advance m false) = true ↔
      value m false false ≠ value m true true) := by decide +kernel
  simpa [finish,List.foldl_append] using tab _ (finish_live word 12 (by decide))

private theorem base : ∀ m : Mask, live m → count m 3 = count m 2 + 2*count m 0 := by
  decide +kernel

private theorem recurrence (n : Nat) (m : Mask) (h : live m) :
    count m (n+3) = count m (n+2) + 2*count m n := by
  induction n generalizing m with
  | zero => exact base m h
  | succ n ih =>
    have a := ih _ (closed m h false)
    have b := ih _ (closed m h true)
    change count (advance m false) (n+3) + count (advance m true) (n+3) =
      (count (advance m false) (n+2) + count (advance m true) (n+2)) +
      2*(count (advance m false) n + count (advance m true) n)
    omega

theorem boundary_counts (n : Nat) : count 12 (n+3) = count 12 (n+2) + 2*count 12 n :=
  recurrence n 12 (by decide)

theorem initial_counts : count 12 0=1 ∧ count 12 1=2 ∧ count 12 2=4 := by decide

/-- Remaining expected reading times at the live masks, in integer units. -/
def weight (m : Mask) : Nat :=
  match m.val with
  | 3 | 12 => 8
  | 1 | 14 => 7
  | 2 | 13 => 5
  | _ => 0

private theorem weight_step : ∀ m : Mask, live m →
    2 * weight m = 2 * (ambiguous m).toNat + weight (advance m false) +
      weight (advance m true) := by decide +kernel

def remaining (m : Mask) : Nat → Nat
  | 0 => weight m
  | n+1 => remaining (advance m false) n + remaining (advance m true) n

theorem telescope (m : Mask) (h : live m) (n : Nat) :
    2 * remaining m n = 2 * count m n + remaining m (n+1) := by
  induction n generalizing m with
  | zero => simpa [remaining,count,Nat.add_assoc] using weight_step m h
  | succ n ih =>
    have a := ih _ (closed m h false)
    have b := ih _ (closed m h true)
    change 2*(remaining (advance m false) n + remaining (advance m true) n) =
      2*(count (advance m false) n + count (advance m true) n) +
      (remaining (advance m false) (n+1) + remaining (advance m true) (n+1))
    omega

theorem remaining_le (m : Mask) (h : live m) (n : Nat) : remaining m n ≤ 8*count m n := by
  induction n generalizing m with
  | zero =>
    have tab : ∀ q : Mask, live q → weight q ≤ 8*(ambiguous q).toNat := by decide
    exact tab m h
  | succ n ih =>
    have a := ih _ (closed m h false)
    have b := ih _ (closed m h true)
    simp only [remaining,count]; omega

theorem three_more (n : Nat) (m : Mask) (h : live m) :
    count m (n+3) ≤ 6*count m n := by
  induction n generalizing m with
  | zero =>
    have tab : ∀ q : Mask, live q → count q 3 ≤ 6*count q 0 := by decide
    exact tab m h
  | succ n ih =>
    have a := ih _ (closed m h false)
    have b := ih _ (closed m h true)
    change count (advance m false) (n+3) + count (advance m true) (n+3) ≤
      6*(count (advance m false) n + count (advance m true) n)
    omega

end Rule30InversePrefix
