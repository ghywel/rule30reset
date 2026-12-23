module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen

/-! Reading the transition error in two bases. All words run east to west.
    At slot j the three bits are x[j], y[j], h[j]. For a finite expanding
    transition append two white bits to the parent to reach the child width. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoBases
open Rule30Jen
abbrev Slot := Bool × Bool × Bool
def bit (a : Bool) : Int := if a then 1 else 0

def tagged (b : Bool) : List Slot → Prop
  | [] => True
  | (c,y,h)::xs => (h = true → b = false ∧ y = false) ∧ tagged c xs

def correct (a b : Bool) : List Slot → Prop
  | [] => True
  | (c,y,h)::xs => (y = rule c b a ∧ h = (a && !b && c)) ∧ correct b c xs

def coeff (a b v c y h : Bool) : Int :=
  bit c - bit b - bit y + 2*bit b*bit y + bit a*bit v - 2*bit h

def residual (a b v : Bool) : List Slot → List Int
  | [] => []
  | (c,y,h)::xs => coeff a b v c y h :: residual b c y xs

def readAt (z : Int) : List Int → Int
  | [] => 0
  | a::xs => a + z * readAt z xs

def small (w : List Int) : Prop := ∀ a ∈ w, -2 ≤ a ∧ a ≤ 2

theorem both (w : List Int) (lim : small w)
    (p : readAt 2 w = 0) (m : readAt (-2) w = 0) : ∀ a ∈ w, a = 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have bound := lim a (by simp)
    have zero : a = 0 := by
      cases w with
      | nil => simpa [readAt] using p
      | cons b t =>
        cases t with
        | nil => simp only [readAt] at p m; omega
        | cons c r =>
          simp only [readAt] at p m
          have k : a = 4 * (readAt (-2) r - readAt 2 r - c) := by omega
          omega
    simp only [readAt] at p m
    have tail := ih (fun i hi => lim i (by simp [hi])) (by omega) (by omega)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | rest
    · exact zero
    · exact tail i rest

theorem bound_one (a b v c y h : Bool) (ok : h = true → b = false ∧ y = false) :
    -2 ≤ coeff a b v c y h ∧ coeff a b v c y h ≤ 2 := by
  cases a <;> cases b <;> cases v <;> cases c <;> cases y <;> cases h <;>
    simp_all [coeff,bit]

theorem bounds (a b v : Bool) (xs : List Slot) (ok : tagged b xs) :
    small (residual a b v xs) := by
  induction xs generalizing a b v with
  | nil => simp [residual,small]
  | cons s xs ih =>
    obtain ⟨c,y,h⟩ := s
    rw [tagged] at ok
    intro i hi
    rw [residual, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact bound_one _ _ _ _ _ _ ok.1
    · exact ih b c y ok.2 i hi

theorem site (g a b c y h : Bool) :
    coeff a b (rule b a g) c y h = 0 ↔ y = rule c b a ∧ h = (a && !b && c) := by
  revert g a b c y h
  decide +kernel

theorem decode (g a b : Bool) (xs : List Slot) :
    (∀ i ∈ residual a b (rule b a g) xs, i = 0) ↔ correct a b xs := by
  induction xs generalizing g a b with
  | nil => simp [correct,residual]
  | cons s xs ih =>
    obtain ⟨c,y,h⟩ := s
    rw [correct, residual, List.forall_mem_cons, site]
    constructor
    · rintro ⟨⟨rfl,rfl⟩, tail⟩
      exact ⟨⟨rfl,rfl⟩,(ih a b c).mp tail⟩
    · rintro ⟨⟨rfl,rfl⟩, tail⟩
      exact ⟨⟨rfl,rfl⟩,(ih a b c).mpr tail⟩

theorem authenticate (xs : List Slot) (ok : tagged false xs) :
    let w := residual false false false xs
    (readAt 2 w = 0 ∧ readAt (-2) w = 0) ↔ correct false false xs := by
  dsimp only
  rw [← decode false]
  constructor
  · exact fun ⟨p,m⟩ => both _ (bounds false false false xs ok) p m
  · have all (z : Int) (w : List Int) (h : ∀ a ∈ w, a = 0) : readAt z w = 0 := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.forall_mem_cons] at h
        simp [readAt, h.1, ih h.2]
    exact fun h => ⟨all _ _ h,all _ _ h⟩

end Ruliology.CellularAutomata.Rule30TwoBases
