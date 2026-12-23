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

/-- The parent is zero at the final two places. -/
def padded (a b : Bool) : List Slot → Prop
  | [] => a = false ∧ b = false
  | (c,_,_)::xs => padded b c xs

def val (z : Int) (f : Slot → Bool) : List Slot → Int
  | [] => 0
  | s::xs => bit (f s) + z * val z f xs

def X (z : Int) := val z (fun s => s.1)
def Y (z : Int) := val z (fun s => s.2.1)
def H (z : Int) := val z (fun s => s.2.2)

/-- P − U at the current and later sites. -/
def marked (z : Int) (b : Bool) : List Slot → Int
  | [] => 0
  | (c,y,h)::xs => bit (b || y || h) + z * marked z c xs

def error (z : Int) (b : Bool) (xs : List Slot) : Int :=
  (1+z) * Y z xs + (1+z+z*z) * X z xs - (2+z) * marked z b xs + z * H z xs

theorem join (b y h : Bool) (ok : h = true → b = false ∧ y = false) :
    bit (b || y || h) = bit b + bit y + bit h - bit b * bit y := by
  cases b <;> cases y <;> cases h <;> simp_all [bit]

theorem expand (z : Int) (xs : List Slot) (a b v : Bool)
    (ok : tagged b xs) (p : padded a b xs) :
    readAt z (residual a b v xs) = error z b xs + (1+z)*bit b + bit a*bit v := by
  induction xs generalizing a b v with
  | nil =>
    rcases p with ⟨rfl,rfl⟩
    simp [residual,readAt,error,X,Y,H,val,marked,bit]
  | cons s xs ih =>
    obtain ⟨c,y,h⟩ := s
    rw [tagged] at ok
    rw [padded] at p
    rw [residual,readAt,ih b c y ok.2 p]
    simp only [coeff,error,X,Y,H,val,marked,join b y h ok.1]
    grind

theorem polynomial (xs : List Slot) (ok : tagged false xs) (p : padded false false xs)
    (z : Int) : readAt z (residual false false false xs) = error z false xs := by
  simpa [bit] using expand z xs false false false ok p

theorem binary_iff (xs : List Slot) (ok : tagged false xs) (p : padded false false xs) :
    (3*Y 2 xs + 7*X 2 xs - 4*marked 2 false xs + 2*H 2 xs = 0 ∧
     Y (-2) xs = 3*X (-2) xs - 2*H (-2) xs) ↔ correct false false xs := by
  have eq := authenticate xs ok
  dsimp only at eq
  rw [polynomial xs ok p, polynomial xs ok p] at eq
  simp only [error] at eq
  rw [← eq]
  omega

theorem honest (xs : List Slot) (ok : tagged false xs) (p : padded false false xs)
    (right : correct false false xs) (z : Int) : error z false xs = 0 := by
  rw [← polynomial xs ok p]
  have all (w : List Int) (h : ∀ a ∈ w, a = 0) : readAt z w = 0 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.forall_mem_cons] at h
      simp [readAt,h.1,ih h.2]
  exact all _ ((decode false false false xs).mpr right)

theorem ternary_iff (xs : List Slot) (ok : tagged false xs) (p : padded false false xs)
    (z : Int) (choice : z = 3 ∨ z = -3) :
    error z false xs = 0 ↔ correct false false xs := by
  refine ⟨?_,fun r => honest xs ok p r z⟩
  rw [← polynomial xs ok p, ← decode false]
  have lim (w : List Int) (smallw : small w) (e : readAt z w = 0) :
      ∀ i ∈ w, i = 0 := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ab := smallw a (by simp)
      rw [readAt] at e
      have pair : a = 0 ∧ readAt z w = 0 := by rcases choice with rfl|rfl <;> omega
      rw [List.forall_mem_cons]
      exact ⟨pair.1,ih (fun i hi => smallw i (by simp [hi])) pair.2⟩
  exact lim _ (bounds false false false xs ok)

end Ruliology.CellularAutomata.Rule30TwoBases
