module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
/-! Rule 30 viewed from a white western diagonal. No periodicity or clock
choice is assumed. Distances from the diagonal increase to the west. -/
@[expose] public section
namespace Rule30.Paired
set_option autoImplicit false

abbrev Grid := Nat → Nat → Bool

def Law (x : Grid) : Prop :=
  ∀ t j, x (t+1) j = xor (x t (j+2)) (x t (j+1) || x t j)

def White (x : Grid) : Prop := ∀ t, x t 0 = false

def Child (x : Grid) (c : Nat → Bool) : Prop :=
  ∀ t, c (t+1) = xor (x t 1) (x t 0 || c t)

def Near (x y : Grid) (t d : Nat) : Prop :=
  (∀ j, j < d → x t j = y t j) ∧ x t d ≠ y t d

variable {x y : Grid} {c d : Nat → Bool}

theorem twins (l : Law x) (w : White x) (t : Nat) : x t 2 = x t 1 := by
  have h := l t 0
  rw [w,w,Bool.or_false] at h
  cases a : x t 2 <;> cases b : x t 1 <;> simp [a,b] at h <;> rfl

theorem closer (l : Law x) (r : Law y) (t j : Nat)
    (h : Near x y t (j+2)) : Near x y (t+1) j := by
  constructor
  · intro i hi
    rw [l,r,h.1 i (by omega),h.1 (i+1) (by omega),h.1 (i+2) (by omega)]
  · rw [l,r,h.1 j (by omega),h.1 (j+1) (by omega)]
    intro eq
    apply h.2
    cases bit : (y t (j+1) || y t j) <;> simp [bit] at eq <;> exact eq

theorem approach (l : Law x) (r : Law y) (t j n : Nat)
    (h : Near x y t (2*n+j)) : Near x y (t+n) j := by
  induction n generalizing t with
  | zero => simpa using h
  | succ n ih =>
    rw [show 2*(n+1)+j=2*n+j+2 by omega] at h
    rw [show t+(n+1)=t+1+n by omega]
    exact ih _ (closer l r _ _ h)

theorem no_even (l : Law x) (r : Law y) (w : White x) (v : White y)
    (t n : Nat) (h : Near x y t (2*n)) : False := by
  have a := approach l r t 0 n h
  exact a.2 ((w _).trans (v _).symm)

theorem arrival (l : Law x) (r : Law y) (t n : Nat)
    (h : Near x y t (2*n+1)) :
    (∀ i, i < n → x (t+i) 1 = y (t+i) 1) ∧ x (t+n) 1 ≠ y (t+n) 1 := by
  refine ⟨?_, (approach l r t 1 n h).2⟩
  intro i hi
  have q : Near x y t (2*i+(2*(n-i)+1)) := by
    rw [show 2*i+(2*(n-i)+1)=2*n+1 by omega]
    exact h
  exact (approach l r t _ i q).1 1 (by omega)

/-- Parity of the paired differences, including the current tick. -/
def parity (x y : Grid) (t : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity x y t n) (xor (x (t+n) 1) (y (t+n) 1))

theorem transfer (w : White x) (v : White y) (a : Child x c) (b : Child y d)
    (t n : Nat) :
    xor (c (t+n)) (d (t+n)) = xor (xor (c t) (d t)) (parity x y t n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [Nat.add_succ,a,b,w,v,parity,← Bool.xor_assoc (xor (c t) (d t)) (parity x y t n),← ih]
    cases x (t+n) 1 <;> cases y (t+n) 1 <;>
      cases c (t+n) <;> cases d (t+n) <;> rfl

theorem constant_after (w : White x) (v : White y) (a : Child x c) (b : Child y d)
    (t n : Nat) (same : ∀ i, x (t+n+i) 1 = y (t+n+i) 1) (i : Nat) :
    xor (c (t+n+i)) (d (t+n+i)) = xor (xor (c t) (d t)) (parity x y t n) := by
  induction i with
  | zero => exact transfer w v a b t n
  | succ i ih =>
    rw [Nat.add_succ,a,b,w,v,same,← ih]
    cases y (t+n+i) 1 <;> cases c (t+n+i) <;> cases d (t+n+i) <;> rfl

/-- Two rows agree on the first n input bits iff they agree
at all n odd sites through distance 2n−1. -/
theorem samples (l : Law x) (r : Law y) (w : White x) (v : White y)
    (t n : Nat) :
    (∀ j, j < n → x t (2*j+1) = y t (2*j+1)) ↔
    (∀ i, i < n → x (t+i) 1 = y (t+i) 1) := by
  have minimal (h : ∃ j, x t j ≠ y t j) :
      ∃ k, Near x y t (2*k+1) := by
    have aux (p : Nat) (hp : x t p ≠ y t p) : ∃ m, Near x y t m := by
      induction p using Nat.strongRecOn with
      | ind p ih =>
        by_cases gg : ∀ j, j < p → x t j = y t j
        · exact ⟨p,gg,hp⟩
        · simp only [Classical.not_forall] at gg
          obtain ⟨j,hj,hne⟩ := gg
          exact ih j hj hne
    obtain ⟨p,hp⟩ := h
    obtain ⟨m,hm⟩ := aux p hp
    by_cases he : m = 2*(m/2)
    · rw [he] at hm
      exact False.elim (no_even l r w v _ _ hm)
    refine ⟨m/2, ?_⟩
    rwa [show 2*(m/2)+1=m by omega]
  by_cases h : ∃ j, x t j ≠ y t j
  · obtain ⟨k,hk⟩ := minimal h
    have z := arrival l r t k hk
    constructor
    · intro g i hi
      exact z.1 i (by
        by_cases ha : k < n
        · exact False.elim (hk.2 (g k ha))
        omega)
    · intro g j hj
      exact hk.1 _ (by
        by_cases ha : k < n
        · exact False.elim (z.2 (g k ha))
        omega)
  · have eq (j : Nat) : x t j = y t j :=
      Classical.byContradiction (fun q => h ⟨j,q⟩)
    have prop (i : Nat) (j : Nat) : x (t+i) j = y (t+i) j := by
      induction i generalizing j with
      | zero => exact eq j
      | succ i ih => rw [Nat.add_succ,l,r,ih,ih,ih]
    exact ⟨fun _ i _ => prop _ _, fun _ j _ => eq _⟩


/-- At the final pulse of a discrepancy, at least one difference
lies five sites back. This also reads the parity of four ticks. -/
theorem three (l : Law x) (w : White x) (t : Nat) :
    x t 3 = xor (x t 1) (x (t+1) 1) := by
  rw [l t 1,twins l w t]
  cases x t 1 <;> cases x t 3 <;> rfl

theorem five (l : Law x) (w : White x) (t : Nat) :
    x t 5 = xor (x t 1) (x (t+2) 1) := by
  have a := l t 2
  have b := l t 3
  rw [twins l w _, twins l w _, three l w] at a
  rw [three l w, three l w] at b
  rw [show t+2=t+1+1 by omega]
  revert a b
  generalize x t 1 = u
  generalize x (t+1) 1 = v
  generalize x (t+1+1) 1 = z
  generalize x t 4 = e
  generalize x t 5 = f
  cases u <;> cases v <;> cases z <;> cases e <;> cases f <;> decide

theorem four_tick (l : Law x) (w : White x) (t : Nat) :
    xor (x t 5) (x (t+1) 5) =
    xor (xor (x t 1) (x (t+1) 1)) (xor (x (t+2) 1) (x (t+3) 1)) := by
  rw [five l w, five l w]
  cases x t 1 <;> cases x (t+1) 1 <;> cases x (t+2) 1 <;> cases x (t+3) 1 <;> rfl

theorem final_five (l : Law x) (r : Law y) (w : White x) (v : White y)
    (t : Nat) (h : x t 1 ≠ y t 1) (later : x (t+2) 1 = y (t+2) 1) :
    x t 5 ≠ y t 5 := by
  rw [five l w, five r v, later]
  cases y (t+2) 1 <;> simp [h]

open Ruliology.CellularAutomata.Rule30Realization

/-- Actual Rule 30 in the frame moving west one cell per tick. -/
theorem physical (u : Int → Bool) (f : Int) :
    Law (fun t j => evol u t (f-t-j)) ∧
    Child (fun t j => evol u t (f-t-j)) (fun t => evol u t (f-t+1)) := by
  constructor
  · intro t j
    change evol u (t+1) (f-↑(t+1)-↑j) = _
    rw [evol]
    unfold Ruliology.CellularAutomata.Rule30Jen.rule
    congr 2 <;> first | omega | (congr 1 <;> omega)
  · intro t
    change evol u (t+1) (f-↑(t+1)+1) = _
    rw [evol]
    unfold Ruliology.CellularAutomata.Rule30Jen.rule
    congr 2 <;> first | omega | (congr 1 <;> omega)

end Rule30.Paired
