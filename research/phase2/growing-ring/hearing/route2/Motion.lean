module

public import Rhythm

/-! Exact motion from the first tick of agreement. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Front

def First (x : Space) (z : Int) (t : Nat) (d : Int) :=
  (∀ i, i < d → x t i = tile z t i) ∧ x t d ≠ tile z t d

def Motion (x : Space) (z d δ : Int) :=
  ∀ t : Nat, First x z t (d+6*t + if t%2 = 0 then 0 else δ)

def Copies (x : Space) (z : Int) :=
  (∀ t i, x t i = tile z t i) ∨ ∃ d δ, (δ = 0 ∨ δ = 3 ∨ δ = -3) ∧ Motion x z d δ

namespace Front
variable {x : Space} {z r : Int}

theorem unique {k j : Kind} {y : Line} (a : Band y r k) (b : Band y r j) : k = j := by
  have le {s u : Kind} (l : Band y r s) (m : Band y r u) : offset u ≤ offset s := by
    by_cases h : s = .clear
    · subst s; cases u <;> decide
    · exact Nat.le_of_not_lt (fun lt => (profile l).2 h ((profile m).1 _ (by omega)))
  have eq := Nat.le_antisymm (le b a) (le a b)
  cases k <;> cases j <;> simp [offset] at eq ⊢

def mode (k : Kind) (t : Nat) := if t%2=0 then k else flip k

theorem next_mode (k : Kind) (t : Nat) : mode k (t+1) = flip (mode k t) := by
  have d : flip (flip k) = k := by cases k <;> rfl
  unfold mode
  split <;> split <;> first | omega | rfl | exact d.symm

theorem along {k : Kind} (hx : Full x)
    (west : ∀ t : Nat, ∀ i, i < r+6*t → x t i = Q (14+(r+6*t)-i))
    (a : Band (x 0) r k) (t : Nat) : Band (x t) (r+6*t) (mode k t) := by
  induction t with
  | zero => simpa [mode] using a
  | succ t ih =>
    obtain ⟨j,b⟩ := classify hx west (t+1)
    rw [show r+6*((t+1:Nat):Int) = r+6*t+6 by omega] at b ⊢
    have e := unique ih (back (hx t) b)
    rw [next_mode,e,show flip (flip j) = j by cases j <;> rfl]
    exact b

theorem track {k : Kind} (ph : (r+14)%28 = z%28) {t : Nat}
    (a : Band (x t) (r+6*t) k) (ne : k ≠ .clear) :
    First x z t (r+6*t+offset k) := by
  obtain ⟨l,v⟩ := profile a
  exact ⟨fun i hi => (l i hi).trans (phase (by omega)),
    fun e => v ne (e.trans (phase (by omega)))⟩

def delta : Kind → Int
  | .near => 3
  | .far => -3
  | _ => 0

theorem travel {k : Kind} (ph : (r+14)%28 = z%28)
    (a : ∀ t : Nat, Band (x t) (r+6*t) (mode k t)) (ne : k ≠ .clear) :
    Motion x z (r+offset k) (delta k) := by
  intro t
  have hit := track (x := x) ph (a t) (by
    unfold mode; split
    · exact ne
    · cases k <;> trivial)
  rw [show r+offset k+6*t+(if t%2=0 then 0 else delta k) = r+6*t+offset (mode k t) by
    unfold mode; split <;> cases k <;> simp [delta,flip,offset] <;> omega]
  exact hit

/-- If the first block is entirely correct, shift the cut by 28. Otherwise
    the first disagreement is already governed by one of the two motions. -/
private theorem blocks (hx : Full x) {d : Int} (bad : x 0 d ≠ tile z 0 d)
    (ph : (r+14)%28 = z%28)
    (west : ∀ t : Nat, ∀ i, i < r+6*t → x t i = Q (14+(r+6*t)-i))
    (n : Nat) (bound : d < r+n) : Copies x z := by
  induction n generalizing r with
  | zero =>
    exact False.elim (bad ((west 0 d (by omega)).trans (phase (by omega))))
  | succ n ih =>
    obtain ⟨k,h⟩ := classify hx west 0
    have all := along hx west (k := k) (by simpa using h)
    by_cases clear : k = .clear
    · subst k
      apply ih (r := r+28) (by omega) _ (by omega)
      intro t i hi
      have good := (profile (all t)).1
      have p : offset (mode .clear t) = 28 := by unfold mode; split <;> rfl
      rw [p] at good
      exact (good i (by omega)).trans (phase (by omega))
    · exact Or.inr ⟨_,_,by cases k <;> simp [delta],travel ph all clear⟩

/-- It suffices to match the template west of any line of speed six. -/
theorem of_west (hx : Full x) {c : Int}
    (u : ∀ t : Nat, ∀ i, i ≤ c+6*t → x t i = tile z t i) : Copies x z := by
  by_cases h : ∃ d, x 0 d ≠ tile z 0 d
  · obtain ⟨d,hd⟩ := h
    let r := c-((c+14-z)%28)
    refine blocks (r := r) hx hd (by unfold r; omega) ?_ (d-r+1).toNat (by omega)
    intro t i hi
    exact (u t i (by unfold r at *; omega)).trans (phase (by unfold r; omega))
  · left
    intro t
    induction t with
    | zero => exact fun i => Classical.byContradiction (fun ne => h ⟨i,ne⟩)
    | succ t ih => intro i; rw [hx,ih,ih,ih,tile_ok]

end Front

/-- On the whole line a short repeating pair beside a black diagonal forces
    a single 14-tick solution. Either the entire row agrees or the first
    difference advances 6 every tick, or 3 and 9 alternately, in either order. -/
theorem exact_motion {x : Space} {S T p : Nat} {a c : Int}
    (hx : Full x) (hp : 0 < p) (l : p < 36)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c) (f : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) :
    (p=14 ∨ p=28) ∧ ∃ z, Through (fun t => x (S+t)) z c 0 ∧ Copies (fun t => x (S+t)) z := by
  obtain ⟨h,z,u,v⟩ := full_rigidity hx hp l e f black
  exact ⟨h,z+6*S,fun i hi t _ => (u i hi _ (by omega)).trans (phase (by omega)),
    of_west (c := c-9) (fun t i => hx (S+t) i)
      (fun t i hi => (v t i hi _ (by omega)).trans (phase (by omega)))⟩

end Ruliology.CellularAutomata.Rule30ShortPair
