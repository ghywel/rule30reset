module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
A centre occurrence of 11011100110 allows exactly five ten-cell
western prefixes, listed nearest first. In every one the tenth bit
is the OR of the ten. Only three eastern readings can affect these
prefixes. The sixth and seventh are ordered and the second and sixth
cannot be black together. All offsets are zero based.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BirthTen
open Rule30Jen Rule30Realization

abbrev Film := Nat → Int → Bool

def Legal (x : Film) : Prop :=
  ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))

def launch : Nat → Bool
  | 0 | 1 | 3 | 4 | 5 | 8 | 9 => true
  | _ => false

def Start (x : Film) (s : Nat) : Prop := ∀ i, i ≤ 10 → x (s+i) 0 = launch i

def readTen (f : Nat → Bool) : List Bool :=
  [f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10]

def west (x : Film) (s : Nat) := readTen (fun i => x s (- (i : Int)))

def options : List (List Bool) :=
  [[false,false,false,false,false,false,false,false,false,false],
   [false,false,false,false,false,false,false,true,false,true],
   [false,false,false,false,false,false,true,false,true,true],
   [false,false,true,false,true,false,true,false,false,true],
   [false,false,true,false,true,false,true,true,false,true]]

/-- An eastern black at offset six persists to seven, and requires white at two. -/
theorem gates {x : Film} {s : Nat} (law : Legal x) (start : Start x s)
    (b : x (s+6) 1 = true) : x (s+2) 1 = false ∧ x (s+7) 1 = true := by
  have u (j : Nat) : x (s+j+1) 1 = rule (x (s+j) 0) (x (s+j) 1) (x (s+j) 2) := law _ _
  have v : x (s+5) 2 = rule (x (s+4) 1) (x (s+4) 2) (x (s+4) 3) := law _ _
  have a := u 2
  have d := u 3
  have e := u 4
  have f := u 5
  have g := u 6
  rw [start 2 (by decide)] at a
  rw [start 3 (by decide)] at d
  rw [start 4 (by decide)] at e
  rw [start 5 (by decide), v, e, b] at f
  rw [start 6 (by decide), b] at g
  have w4 : x (s+4) 1 = true := by
    revert f
    cases x (s+4) 1 <;> cases x (s+4) 2 <;> cases x (s+4) 3 <;> decide
  rw [a,w4] at d
  constructor
  · revert d
    cases x (s+2) 1 <;> cases x (s+2) 2 <;> cases x (s+3) 2 <;> decide
  · rw [g]
    cases x (s+6) 2 <;> decide

private def gate (x : Film) (s i : Nat) := x (s+i) 0 || x (s+i) 1

private def mask (a b c : Bool) : Nat → Bool
  | 2 => a
  | 6 => b
  | 7 => c
  | _ => true

private theorem known {x : Film} {s : Nat} (h : Start x s) (i : Nat) (hi : i < 10) :
    gate x s i = mask (x (s+2) 1) (x (s+6) 1) (x (s+7) 1) i := by
  unfold gate
  rw [h i (by omega)]
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private def recWest (m : Nat → Bool) : Nat → Nat → Bool
  | 0,t => launch t
  | 1,t => launch (t+1) ^^ m t
  | d+2,t => recWest m (d+1) (t+1) ^^ (recWest m (d+1) t || recWest m d t)

private theorem left {x : Film} (law : Legal x) (t : Nat) (j : Int) :
    x t (j-1) = (x (t+1) j ^^ (x t j || x t (j+1))) := by
  rw [law]
  cases x t (j-1) <;> cases x t j <;> cases x t (j+1) <;> decide

private theorem rebuild {x : Film} {s : Nat} (law : Legal x) (h : Start x s)
    {m : Nat → Bool} (hm : ∀ i, i < 10 → gate x s i = m i) :
    ∀ d t : Nat, t+d ≤ 10 → x (s+t) (-(d:Int)) = recWest m d t
  | 0,t,ht => h t ht
  | 1,t,ht => by
    change x (s+t) (0-1) = _
    rw [left law]
    change (x (s+(t+1)) 0 ^^ gate x s t) = _
    rw [h (t+1) ht, hm t ht, recWest]
  | d+2,t,ht => by
    rw [show -((↑(d+2)):Int) = -((↑(d+1)):Int)-1 by omega, left law,
        show -((↑(d+1)):Int)+1 = -(d:Int) by omega]
    change (x (s+(t+1)) _ ^^ _) = _
    rw [rebuild law h hm (d+1) (t+1) (by omega), rebuild law h hm (d+1) t (by omega),
        rebuild law h hm d t (by omega), recWest]

/-- The third and ninth western sites read two future eastern samples.
The eighth adds the parity of all three. -/
def code (a b c : Bool) : List Bool :=
  [false,false,a,false,a,false,a ^^ b,a ^^ b ^^ c,b,a || b || c]

private theorem computeCode (a b c : Bool) (bc : b = true → a = false ∧ c = true) :
    readTen (fun j => recWest (mask a b c) j 0) = code a b c := by
  revert bc
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The complete western prefix as a function of three eastern samples. -/
theorem project {x : Film} {s : Nat} (law : Legal x) (h : Start x s) :
    west x s = code (x (s+2) 1) (x (s+6) 1) (x (s+7) 1) := by
  have eq (d : Nat) (hd : d ≤ 10) := rebuild law h (known h) d 0 (by omega)
  dsimp only [west, readTen]
  simp only [Nat.add_zero] at eq
  rw [eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide),
      eq 5 (by decide), eq 6 (by decide), eq 7 (by decide), eq 8 (by decide),
      eq 9 (by decide), eq 10 (by decide)]
  exact computeCode _ _ _ (gates law h)

private theorem choice (a b c : Bool) (bc : b = true → a = false ∧ c = true) :
    code a b c ∈ options := by
  revert bc
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The five-word necessary condition, for arbitrary initial rows. -/
theorem five {x : Film} {s : Nat} (law : Legal x) (h : Start x s) :
    west x s ∈ options := by
  rw [project law h]
  exact choice _ _ _ (gates law h)

private theorem positions (f : Nat → Bool) (h : readTen f ∈ options) :
    f 10 = false ↔ ∀ i, 1 ≤ i → i ≤ 10 → f i = false := by
  constructor
  · intro z i lo hi
    have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
    simp [readTen,options] at h
    grind
  · exact fun g => g 10 (by decide) (by decide)

/-- One site detects the presence of *any* black among the ten. -/
theorem tenth {x : Film} {s : Nat} (law : Legal x) (h : Start x s) :
    x s (-10) = false ↔ ∀ i : Nat, 1 ≤ i → i ≤ 10 → x s (- (i : Int)) = false :=
  positions (fun i => x s (- (i : Int))) (five law h)

theorem birth : Start cell 0 := by
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- A centre clock from zero forces the five alternatives and the tenth-site test
at every multiple of its period. -/
theorem anniversary {p : Nat} (clock : ∀ t, cell (t+p) 0 = cell t 0) (k : Nat) :
    west cell (k*p) ∈ options ∧
    (cell (k*p) (-10) = false ↔ ∀ i : Nat, 1 ≤ i → i ≤ 10 → cell (k*p) (- (i : Int)) = false) := by
  have h : Start cell (k*p) := by
    intro j hj
    rw [Nat.add_comm]
    exact (periodic_mul (f := fun t => cell t 0) (T := 0)
      (fun t _ => clock t) k j (Nat.zero_le j)).trans (by simpa only [Nat.zero_add] using birth j hj)
  have law : Legal cell := by intro t j; rfl
  exact ⟨five law h, tenth law h⟩

private def fromSites (l : List Int) : Film := evol (fun i => decide (i ∈ l))

private def spells (l : List Int) : Bool :=
  (List.range 11).all (fun j => fromSites l j 0 == launch j)

private def samples : List (List Int) :=
  [[0], [0,-8,-10,4], [0,-7,-9,-10,3], [0,-3,-5,-7,-10,1,2], [0,-3,-5,-7,-8,-10,1,2,3]]

private theorem samples_ok :
    samples.all spells = true ∧ samples.map (fun l => west (fromSites l) 0) = options := by
  decide +kernel

/-- All five are realized by finite starts. This makes no claim of recurrence
on the singleton. -/
theorem sharp (w : List Bool) (member : w ∈ options) :
    ∃ l : List Int, Start (evol (fun i => decide (i ∈ l))) 0 ∧
      west (evol (fun i => decide (i ∈ l))) 0 = w := by
  rw [← samples_ok.2] at member
  obtain ⟨l,hl,r⟩ := List.mem_map.mp member
  refine ⟨l,?_,r⟩
  have e : spells l = true := List.all_eq_true.mp samples_ok.1 l hl
  intro i hi
  rw [Nat.zero_add]
  exact eq_of_beq (List.all_eq_true.mp e i (List.mem_range.mpr (by omega)))

end Ruliology.CellularAutomata.Rule30BirthTen
