module

public import Deadline
public import EdgeCode

/-!
# The exact minimum as a terminating function of the radius

The reference algorithm only visits eastern prefixes under one constant
drive. It never enumerates the free center suffixes or western histories.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30EasternRuns (Patch)
open Rule30BlackRuns (runBlack)
open Rule30FiniteBlackRuns (rowAt length_rowAt runBlack_rowAt)
open Rule30PulseRelay.EchoGeometry (WBAt)

def every : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => every n (fun xs => f (false::xs)) && every n (fun xs => f (true::xs))

private theorem every_iff (n : Nat) (f : List Bool → Bool) :
    every n f = true ↔ ∀ xs : List Bool, xs.length = n → f xs = true := by
  induction n generalizing f with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih,ih]
    constructor
    · rintro ⟨l,r⟩ xs h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        cases x
        · exact l xs (by simpa using h)
        · exact r xs (by simpa using h)
    · intro h
      exact ⟨fun xs a => h _ (by simp [a]), fun xs a => h _ (by simp [a])⟩

private theorem copy (xs : List Bool) (x : Row) (p : Int)
    (h : ∀ i : Nat, i < xs.length → x (p+i) = xs[i]?.getD false) :
    rowAt x 0 p xs.length = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    have b : x p = a := by simpa using h 0 (by simp)
    rw [List.length_cons,rowAt,evol,b,ih]
    intro i hi
    have u := h (i+1) (by simpa)
    rw [show p+1+i=p+↑(i+1) by omega]
    simpa using u

def pairs : Nat → List Bool → Bool
  | 0, _ => true
  | k+1, a::b::xs => (!a && b) && pairs k xs
  | _+1, _ => false

private theorem pairs_iff (k : Nat) (x : Row) (n : Nat) (p : Int) :
    pairs k (rowAt x n (p+1) (2*k)) = true ↔ WBAt x n p k := by
  induction k generalizing p with
  | zero => exact ⟨fun _ i lo hi => by omega,fun _ => rfl⟩
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,rowAt,rowAt,
      show p+1+1 = p+2 by omega,pairs,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩ i lo hi
      by_cases e : i = 1
      · rw [show p+2*i-1=p+1 by omega,show p+2*i=p+2 by omega]
        exact ⟨a,b⟩
      have u := h (i-1) (by omega) (by omega)
      rwa [show p+2+2*((i-1:Nat):Int)=p+2*i by omega] at u
    · intro h
      have a := h 1 (by omega) (by omega)
      rw [show p+2*↑(1:Nat)-1=p+1 by omega,show p+2*↑(1:Nat)=p+2 by omega] at a
      refine ⟨a,?_⟩
      intro i lo hi
      have u := h (i+1) (by omega) (by omega)
      rwa [show p+2*↑(i+1:Nat)=p+2+2*i by omega] at u

/-- Checking 2k+n eastern cells covers every infinite east. -/
def wallCheck (k n : Nat) : Bool := every (2*k+n) (fun xs => pairs k (runBlack n xs))

theorem wallCheck_iff (k n : Nat) : wallCheck k n = true ↔ Wall k n := by
  have calcWall (x : Row) (h : Black x n) :
      pairs k (runBlack n (rowAt x 0 1 (2*k+n))) = true ↔ WBAt x n 0 k := by
    have a := runBlack_rowAt x 0 n (2*k) 0 (by simpa [Black] using h)
    rw [Nat.zero_add,Int.zero_add] at a
    rw [a]
    exact pairs_iff k x n 0
  rw [wallCheck,every_iff]
  constructor
  · intro h x hx
    exact (calcWall x hx).mp (h _ (length_rowAt _ _ _ _))
  · intro h xs len
    let right : Row := fun p => xs[(p-1).toNat]?.getD false
    let x := conf right (fun _ => true)
    have hx : Black x n := fun i _ => (realize right _).2 i
    have a := (calcWall x hx).mpr (h x hx)
    have eq : rowAt x 0 1 xs.length = xs := by
      apply copy
      intro i _
      unfold x
      rw [(realize right _).1 _ (by omega)]
      unfold right
      rw [show (1+(i:Int)-1).toNat=i by omega]
    rw [len] at eq
    rwa [eq] at a

def least (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then least f n else n+1

private theorem least_iff (k n : Nat) (h : Wall k n) (t : Nat) :
    least (wallCheck k) n ≤ t ↔ Wall k t := by
  induction n with
  | zero =>
    exact ⟨fun a => wall_later h a,fun _ => Nat.zero_le t⟩
  | succ n ih =>
    rw [least]
    split
    · next a => exact ih ((wallCheck_iff _ _).mp a)
    · next a =>
      constructor
      · exact wall_later h
      · intro u
        by_cases e : t ≤ n
        · exact False.elim (a ((wallCheck_iff _ _).mpr (wall_later u e)))
        omega

/-- The exact number of black ticks to fix k simultaneous pairs. -/
def H (k : Nat) : Nat := least (wallCheck k) (9*k)

theorem H_le_iff (k n : Nat) : H k ≤ n ↔ Wall k n := least_iff k (9*k) (nine k) n

/-- One additional pair adds one deadline. -/
def cost : Nat → Nat
  | 0 => 0
  | 1 => 8
  | r+2 => max (cost (r+1)) (H (r+2) - 2*(r+1))

def shortest (j : Nat) := cost ((j+1)/2)

theorem cost_iff (m K : Nat) :
    cost m ≤ K ↔ (0 < m → 8 ≤ K) ∧ ∀ r : Nat, 1 ≤ r → r < m → Wall (r+1) (K+2*r) := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    cases m with
    | zero =>
      rw [cost]
      exact ⟨fun h => ⟨fun _ => h,fun r a b => by omega⟩,fun h => h.1 (by omega)⟩
    | succ m =>
      rw [cost,Nat.max_le,ih, Nat.sub_le_iff_le_add,H_le_iff]
      constructor
      · rintro ⟨⟨b,h⟩,y⟩
        refine ⟨fun _ => b (by omega),?_⟩
        intro r a u
        by_cases e : r=m+1
        · subst r; exact y
        exact h r a (by omega)
      · rintro ⟨b,h⟩
        exact ⟨⟨fun _ => b (by omega),fun r a u => h r a (by omega)⟩,h _ (by omega) (by omega)⟩

theorem shortest_iff (K j : Nat) : shortest j ≤ K ↔ Deadlines K j := by
  unfold shortest Deadlines
  rw [cost_iff,show (0 < (j+1)/2) = (0 < j) by apply propext; omega]
  exact and_congr_right fun _ => forall_congr' fun r => forall_congr' fun _ => by
    rw [show (r < (j+1)/2) = (2*r < j) by apply propext; omega]

/-- Sharp even if only the eastern half of the patch is requested. -/
theorem sharp_east (K j : Nat) : Determines K j ↔ shortest j ≤ K :=
  (determines_iff K j).trans (shortest_iff K j).symm

theorem sharp (K j : Nat) : ReadsPatch K j ↔ shortest j ≤ K :=
  (reads_iff K j).trans (shortest_iff K j).symm

theorem paired_radii (r : Nat) : shortest (2*r+1) = shortest (2*r+2) := by
  unfold shortest
  rw [show (2*r+1+1)/2 = (2*r+2+1)/2 by omega]

/-- Each target has a single code working for every sufficient prefix length. -/
theorem uniform (target : Row) (j : Nat) :
    ∃ v : Nat → Bool, ∀ K, shortest j ≤ K → ∀ x : Row, Black x K →
      ((∀ i, i < 2*j+1 → evol x (K+i) 0 = v i) ↔ Patch x (K+j) j target) := by
  obtain ⟨v,h⟩ := code_edge target j
  exact ⟨v,fun K le x hx => h K x (sufficient ((shortest_iff K j).mp le) x hx)⟩

end Ruliology.CellularAutomata.Rule30SharpPrefix
