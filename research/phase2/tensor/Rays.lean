module

public import Entry

/-!
# Copies along both sides of a white triangle

Suppose the centre stays white from s+1 to t = s+r+1, with r positive.
If its western neighbour is white at t−1, then at each earlier date
t−j in that interval the sites from −j through j are white. The sites
immediately outside copy the two neighbours at t. One extra site on
the west at date s copies the western value up to the centre at s.
Thus 2r+3 sites have the same value up to known centre bits.

The case r = 1 includes the five sites of Rule30Entry.entry and
Rule30Entry.fifthEast. The argument only uses the local update.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Rays
open Rule30Jen

/-- A white interval of radius k, including its centre. -/
def Blank (t k : Nat) : Prop :=
  ∀ i : Int, -(k : Int) ≤ i → i ≤ (k : Int) → cell t i = false

private theorem back (t : Nat) (i : Int) (h : cell (t+1) i = false) :
    cell t (i-1) = (cell t i || cell t (i+1)) := by
  simpa [h] using cell_left t i

-- Two adjacent white outputs require two equal inputs to their west.
private theorem pair (t : Nat) (i : Int)
    (h : cell (t+1) i = false) (g : cell (t+1) (i+1) = false) :
    cell t (i-1) = cell t i := by
  have b := back t _ g
  rw [show i+1-1=i by omega] at b
  rw [back t _ h,b]
  cases cell t (i+1) <;> cases cell t (i+1+1) <;> rfl

private theorem constantWest {t k : Nat} (blank : Blank (t+1) k)
    (start : k = 0 → cell t (-1) = cell t 0) (n : Nat) (hn : n ≤ k) :
    cell t (-(n : Int)-1) = cell t 0 := by
  induction n with
  | zero =>
    by_cases z : k = 0
    · exact start z
    exact pair t 0 (blank _ (by omega) (by omega)) (blank _ (by omega) (by omega))
  | succ n ih =>
    rw [pair t (-(↑(n+1 : Nat) : Int)) (blank _ (by omega) (by omega))
      (blank _ (by omega) (by omega)), show -(↑(n+1 : Nat) : Int) = -(n:Int)-1 by omega]
    exact ih (by omega)

/-- An earlier white centre expands the interval in both directions.
Only the first step, from radius zero, needs the neighbour test. -/
theorem expand {t k : Nat} (blank : Blank (t+1) k) (white : cell t 0 = false)
    (start : k = 0 → cell t (-1) = cell t 0) : Blank t (k+1) := by
  have west (n : Nat) (hn : n ≤ k) : cell t (-(n : Int)-1) = false :=
    (constantWest blank start n hn).trans white
  have east (n : Nat) (hn : n ≤ k) : cell t (n : Int) = false ∧
      cell t ((n : Int)+1) = false := by
    induction n with
    | zero =>
      have e := back t 0 (blank _ (by omega) (by omega))
      rw [show cell t (0-1) = false from west 0 (by omega)] at e
      exact (Bool.or_eq_false_iff.mp e.symm)
    | succ n ih =>
      have e := back t (↑(n+1 : Nat)) (blank _ (by omega) (by omega))
      rw [show (↑(n+1 : Nat) : Int)-1 = (n : Int) by omega, (ih (by omega)).1] at e
      exact (Bool.or_eq_false_iff.mp e.symm)
  intro i hi le
  by_cases neg : i < 0
  · rw [show i = -((-i-1).toNat : Int)-1 by omega]
    exact west _ (by omega)
  by_cases z : i = 0
  · exact z ▸ white
  rw [show i = ((i-1).toNat : Int)+1 by omega]
  exact (east _ (by omega)).2

private theorem sides {t k : Nat} (blank : Blank t (k+1)) :
    cell t (-(k:Int)-2) = cell (t+1) (-(k:Int)-1) ∧
    cell t ((k:Int)+2) = cell (t+1) ((k:Int)+1) := by
  constructor
  · rw [cell, blank (-(k:Int)-1) (by omega) (by omega),
      blank (-(k:Int)-1+1) (by omega) (by omega),
      show -(k:Int)-1-1 = -(k:Int)-2 by omega]
    simp [rule]
  · rw [cell, blank ((k:Int)+1-1) (by omega) (by omega),
      blank ((k:Int)+1) (by omega) (by omega),
      show (k:Int)+1+1 = (k:Int)+2 by omega]
    simp [rule]

/-- The two cells just outside the earlier white interval arrive at
sites −1 and +1 after k steps. -/
theorem layer (u k : Nat) (white : ∀ v, u ≤ v → v ≤ u+k → cell v 0 = false)
    (ready : cell (u+k-1) (-1) = cell (u+k-1) 0) :
    Blank u k ∧ cell u (-(k:Int)-1) = cell (u+k) (-1) ∧
    cell u ((k:Int)+1) = cell (u+k) 1 := by
  induction k generalizing u with
  | zero =>
    refine ⟨?_,rfl,rfl⟩
    intro i lo hi
    rw [show i=0 by omega]
    exact white _ (by omega) (by omega)
  | succ k ih =>
    have inner := ih (u+1) (fun v hv h => white _ (by omega) (by omega))
      (by rw [show u+1+k=u+k.succ by omega]; exact ready)
    have z := expand inner.1 (white _ (by omega) (by omega))
      (fun hk => by rw [show u+k.succ-1=u by omega] at ready; exact ready)
    obtain ⟨w,e⟩ := sides z
    rw [show u+1+k=u+k.succ by omega] at inner
    rw [show -(↑(k+1 : Nat) : Int)-1 = -(k:Int)-2 by omega,
      show (↑(k+1 : Nat) : Int)+1 = (k:Int)+2 by omega]
    exact ⟨z,w.trans inner.2.1,e.trans inner.2.2⟩

/-- One step beyond both sides of the triangle, the western copy survives
with sign equal to the centre of that earlier row. -/
theorem extraWest {s r : Nat} (hr : 0 < r) (blank : Blank (s+1) r) :
    cell s (-(r:Int)-2) = (cell s 0 ^^ cell (s+1) (-(r:Int)-1)) := by
  have same := constantWest blank (fun _ => by omega) r (Nat.le_refl _)
  have b := back s (-(r:Int)) (blank _ (by omega) (by omega))
  have absorb : (cell s (-(r:Int)-1) || cell s (-(r:Int))) = cell s 0 := by
    rw [← same,b]
    cases cell s (-(r:Int)) <;> cases cell s (-(r:Int)+1) <;> rfl
  have e := cell_left s (-(r:Int)-1)
  rw [show -(r:Int)-1-1 = -(r:Int)-2 by omega, show -(r:Int)-1+1 = -(r:Int) by omega,
    absorb] at e
  rw [e, Bool.xor_comm]

/-- At each offset j the two sides give one copy apiece. The sign on
the east is the centre at s+r+2 and on the extra western site it is
the centre at s. -/
theorem rays (s r : Nat) (hr : 0 < r)
    (white : ∀ v, s < v → v ≤ s+r+1 → cell v 0 = false)
    (ready : cell (s+r) (-1) = cell (s+r) 0) :
    (∀ j : Nat, j ≤ r → Blank (s+r+1-j) j ∧
      cell (s+r+1-j) (-(j:Int)-1) = cell (s+r+1) (-1) ∧
      cell (s+r+1-j) ((j:Int)+1) = (cell (s+r+2) 0 ^^ cell (s+r+1) (-1))) ∧
    cell s (-(r:Int)-2) = (cell s 0 ^^ cell (s+r+1) (-1)) := by
  have e : cell (s+r+1) 1 = (cell (s+r+2) 0 ^^ cell (s+r+1) (-1)) := by
    have q := Rule30Entry.entry (s+r-1)
    rw [show s+r-1+1=s+r by omega,show s+r-1+2=s+r+1 by omega,
      show s+r-1+3=s+r+2 by omega] at q
    exact (q (white _ (by omega) (by omega)) ready).1
  have all (j : Nat) (hj : j ≤ r) := layer (s+r+1-j) j
    (fun v lo hi => white _ (by omega) (by omega))
    (by rw [show s+r+1-j+j-1=s+r by omega]; exact ready)
  constructor
  · intro j hj
    have q := all j hj
    rw [show s+r+1-j+j=s+r+1 by omega,e] at q
    exact q
  · have q := all r (Nat.le_refl _)
    rw [show s+r+1-r=s+1 by omega,show s+1+r=s+r+1 by omega] at q
    rw [extraWest hr q.1,q.2.1]

end Ruliology.CellularAutomata.Rule30Rays
