import Runs
import Recurrent

/-!
# Exactly which western departures can the centre distinguish?

The observed centre drives the east. Keep every eastern input consistent
with the preceding masked readings. The next mask is forced iff no change
of eastern input can hide the next western digit for one more reading.
This is a local statement with *arbitrary* completions on the two sides.
-/
namespace SplitForecast.Visibility
open Recurrent

def west (x : Film) (j : Nat) : Bool := x 0 (-(j:Int)-1)
def gate (x : Film) (t : Nat) : Bool := x t 0 || x t 1
def Agree (x y : Film) (d : Nat) := ∀ t ≤ d, x t 0 = y t 0

/-- A candidate east driven by the pin. No western or pin update required. -/
def Fits (x y : Film) (d : Nat) : Prop :=
  Agree x y d ∧
  (∀ t < d, ∀ i : Int, 0 < i →
    y (t+1) i = (y t (i-1) ^^ (y t i || y t (i+1)))) ∧
  ∀ t < d, gate x t = gate y t

def Forced (x : Film) (d : Nat) := ∀ y, Fits x y d → gate x d = gate y d

/-- The observation is made at offset d and its consequence read at d+1. -/
def Visible (x : Film) (d : Nat) :=
  ∀ z, Rule z → Prefix (west x) (west z) d → Agree x z (d+1) → west x d = west z d

variable {x y z : Film} {d : Nat}

private theorem change (a b p q : Bool) (u : a ≠ b) (v : p ≠ q) :
    (a ^^ p) = (b ^^ q) := by revert u v; cases a <;> cases b <;> cases p <;> cases q <;> decide

private theorem cancel (a b p : Bool) : ((a ^^ p) = (b ^^ p)) ↔ a = b := by
  cases p <;> simp

theorem black (h : x d 0 = true) : Forced x d := by
  intro y hy
  simp [gate, ← hy.1 d (by omega),h]

/-- A second simple case. On the previous white tick the gate was already open. -/
theorem latch (hc : x d 0 = false) (hg : gate x d = true) (hx : Rule x) :
    Forced x (d+1) := by
  intro y hy
  have c := hy.1 d (by omega)
  have g := hy.2.2 d (by omega)
  simp [gate, hc, ← c] at hg g
  rw [gate,gate,hx d 1,hy.2.1 d (by omega) 1 (by decide)]
  simp [show (1:Int)-1 = 0 by decide, ← c, hc, hg, ← g]

/-- The triangular light cone and the left XOR, in the coordinates of the
western readout. Compare Kurtuluş's Rule30SamePhaseFork.front_moves. -/
theorem front (hx : Rule x) (hz : Rule z) (p : Prefix (west x) (west z) d) (c : Agree x z d) :
    ∀ t ≤ d, (∀ i : Int, -(d:Int)+t ≤ i → i ≤ 0 → x t i = z t i) ∧
      (x t (-(d:Int)+t-1) = z t (-(d:Int)+t-1) ↔ west x d = west z d) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_,by simp [west]⟩
    intro i lo hi
    by_cases h : i = 0
    · exact h ▸ c 0 (by omega)
    have a := p (-i-1).toNat (by omega)
    unfold west at a
    rwa [show -((↑(-i-1).toNat):Int)-1 = i by omega] at a
  | succ t ih =>
    intro ht
    obtain ⟨s,a⟩ := ih (by omega)
    constructor
    · intro i lo hi
      by_cases h : i = 0
      · subst i; exact c _ ht
      rw [hx,hz,s (i-1) (by omega) (by omega),s i (by omega) hi,s (i+1) (by omega) (by omega)]
    · rw [show -(d:Int)+↑(t+1)-1 = -(d:Int)+t by omega,hx,hz,
          s (-(d:Int)+t) (by omega) (by omega),s (-(d:Int)+t+1) (by omega) (by omega),
          cancel,a]

theorem fits_of_prefix (hx : Rule x) (hz : Rule z) (p : Prefix (west x) (west z) d)
    (c : Agree x z d) : Fits x z d := by
  refine ⟨c,fun t _ i _ => hz t i,?_⟩
  intro t ht
  have a := (front hx hz p c t (by omega)).1 (-1) (by omega) (by omega)
  have b := c (t+1) ht
  rw [hx,hz,show (0:Int)-1 = -1 by decide,a] at b
  change (z t (-1) ^^ gate x t) = (z t (-1) ^^ gate z t) at b
  cases v : z t (-1) <;> simpa [v] using b

theorem visible_of_forced (hx : Rule x) (f : Forced x d) : Visible x d := by
  intro z hz p c
  have c' : Agree x z d := fun t ht => c t (by omega)
  have g := f z (fits_of_prefix hx hz p c')
  have a := (front hx hz p c' d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at a
  have b := c (d+1) (by omega)
  rw [hx,hz,show (0:Int)-1 = -1 by decide] at b
  change (x d (-1) ^^ gate x d) = (z d (-1) ^^ gate z d) at b
  rwa [g,cancel,a] at b

private def evolve (r : Int → Bool) : Film
  | 0 => r
  | t+1 => fun i => evolve r t (i-1) ^^ (evolve r t i || evolve r t (i+1))

/-- A different admissible gate hides the changed western digit. Use the
candidate east with the original west except for this one bit. -/
theorem hidden (hx : Rule x) (hy : Fits x y d) (ne : gate x d ≠ gate y d) :
    ∃ z, Rule z ∧ Departure (west x) (west z) d ∧ Agree x z (d+1) ∧
      ∀ i : Int, i < 0 → i ≠ -(d:Int)-1 → z 0 i = x 0 i := by
  let start := fun i : Int =>
    if 0 < i then y 0 i else if i = -(d:Int)-1 then !x 0 i else x 0 i
  let z := evolve start
  have hz : Rule z := by intro t i; rfl
  have p : Departure (west x) (west z) d := by
    constructor
    · intro j hj
      simp [west,z,evolve,start,show ¬ 1 < -(j:Int) by omega,
          show -(j:Int)-1 ≠ -(d:Int)-1 by omega]
    · simp [west,z,evolve,start,show ¬ 1 < -(d:Int) by omega]
  have both : ∀ t ≤ d, (∀ i : Int, -(d:Int)+t ≤ i → i ≤ 0 → x t i = z t i) ∧
      (∀ i : Int, 0 ≤ i → z t i = y t i) := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · intro i lo hi
        simp [z,evolve,start,show ¬ 0 < i by omega,show i ≠ -(d:Int)-1 by omega]
      · intro i hi
        by_cases a : i = 0
        · subst i
          simpa [z,evolve,start,show (0:Int) ≠ -(d:Int)-1 by omega] using hy.1 0 (by omega)
        simp [z,evolve,start,show 0 < i by omega]
    | succ t ih =>
      intro ht
      obtain ⟨ww,ee⟩ := ih (by omega)
      have a : x (t+1) 0 = z (t+1) 0 := by
        rw [hx,hz,ww (0-1) (by omega) (by omega),ee 0 (by omega),ee (0+1) (by omega)]
        exact congrArg (fun b => z t (0-1) ^^ b) (hy.2.2 t ht)
      constructor
      · intro i lo hi
        by_cases b : i = 0
        · subst i; exact a
        rw [hx,hz,ww (i-1) (by omega) (by omega),ww i (by omega) hi,ww (i+1) (by omega) (by omega)]
      · intro i lo
        by_cases b : i = 0
        · subst i; exact a.symm.trans (hy.1 _ ht)
        rw [hz,hy.2.1 t ht i (by omega),ee (i-1) (by omega),ee i lo,ee (i+1) (by omega)]
  have c : Agree x z d := fun t ht => (both t ht).1 0 (by omega) (by omega)
  have flip := (front hx hz p.1 c d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at flip
  refine ⟨z,hz,p,?_,?_⟩
  · intro u hu
    by_cases b : u ≤ d
    · exact c u b
    have e := (both d (by omega)).2
    rw [show u = d+1 by omega,hx,hz,show (0:Int)-1 = -1 by decide,
        e 0 (by omega), e (0+1) (by omega)]
    exact change _ _ _ _ (mt flip.mp p.2) ne
  · intro i hi h
    simp [z,evolve,start,show ¬ 0 < i by omega,h]

theorem visible_iff (hx : Rule x) : Visible x d ↔ Forced x d := by
  refine ⟨?_,visible_of_forced hx⟩
  intro v y h
  by_cases a : gate x d = gate y d
  · exact a
  obtain ⟨z,hz,p,c,_⟩ := hidden hx h a
  exact (p.2 (v z hz p.1 c)).elim

end SplitForecast.Visibility
