module

public import Hearing

/-! Two neighbouring columns that repeat, for any row and any right side. If a cell and its right neighbour both
    repeat, the pattern on their left repeats along its diagonals too. A white outside cannot do that, which is
    Jen's theorem for neighbours. Neither can an outside that is constant or alternates along the black edge. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Hearing
open Rule30Jen Rule30Realization

/-- Rule 30 at every cell left of column `c`. Nothing is asked of the first row or of the right side. -/
def LeftOf (c : Int) (x : Nat → Int → Bool) : Prop :=
  ∀ t i, i < c → x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1))

variable {c a : Int} {x : Nat → Int → Bool}

private theorem two {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ j, motive j → motive (j+1) → motive (j+2)) (j : Nat) : motive j := by
  suffices h : motive j ∧ motive (j+1) from h.1
  induction j with
  | zero => exact ⟨zero,one⟩
  | succ j ih => exact ⟨ih.2, more j ih.1 ih.2⟩

private theorem left_cell (hx : LeftOf c x) (t : Nat) (i : Int) (hi : i < c) :
    x t (i-1) = xor (x (t+1) i) (x t i || x t (i+1)) := by rw [hx t i hi, rule]; simp

/-- Everything on the left repeats at once. -/
theorem left_repeats (hx : LeftOf c x) {p T : Nat} (e : ∀ t, T ≤ t → x (t+p) c = x t c)
    (e' : ∀ t, T ≤ t → x (t+p) (c-1) = x t (c-1)) (k : Nat) : ∀ t, T ≤ t → x (t+p) (c-k) = x t (c-k) := by
  induction k using two with
  | zero => simpa using e
  | one => simpa using e'
  | more k ih ih' =>
    intro t ht
    rw [show c-((k+2:Nat):Int) = c-((k+1:Nat):Int)-1 by omega, left_cell hx _ _ (by omega), left_cell hx _ _ (by omega),
      show c-((k+1:Nat):Int)+1 = c-(k:Int) by omega, show t+p+1 = t+1+p by omega, ih' (t+1) (by omega), ih' t ht, ih t ht]

/-- Beyond a diagonal that stays black, every diagonal is a lane of the next one. -/
theorem lanes_out (hx : LeftOf c x) {T : Nat} (hT : a ≤ c+T) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) (k : Nat) :
    ∀ t : Nat, T ≤ t → x t (a-t-k) = ln (fun t => x t (a-t-1)) k t := by
  induction k using two with
  | zero => intro t ht; simpa [ln] using black t ht
  | one => intro t _; rfl
  | more k ih ih' =>
    intro t ht
    rw [show a-(t:Int)-((k+2:Nat):Int) = a-(t:Int)-((k+1:Nat):Int)-1 by omega, left_cell hx _ _ (by omega), ln_step,
      ← ih' t ht, ← ih t ht, ← ih (t+1) (by omega), show a-((t+1:Nat):Int)-(k:Int) = a-(t:Int)-((k+1:Nat):Int) by omega,
      show a-(t:Int)-((k+1:Nat):Int)+1 = a-(t:Int)-(k:Int) by omega, Bool.or_comm]

/-- If both neighbours repeat every `p` ticks, the lanes close after `p`, `2p`, `3p`, ... lanes. -/
theorem closes_out (hx : LeftOf c x) {p S T : Nat} (e : ∀ t, S ≤ t → x (t+p) c = x t c)
    (e' : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1)) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) (i t : Nat)
    (ht : max (max S T) (a-c).toNat ≤ t) : ln (fun t => x t (a-t-1)) (i*p) t = true ∧
      ln (fun t => x t (a-t-1)) (i*p+1) t = x (t+i*p) (a-(t+i*p:Nat)-1) := by
  have r (k : Nat) := lanes_out hx (T := max (max S T) (a-c).toNat) (by omega) (fun t ht => black t (by omega)) k t ht
  have q (k : Nat) := left_repeats hx (T := S) (p := i*p) (fun t ht => mul_period (f := fun t => x t c) e i t ht)
    (fun t ht => mul_period (f := fun t => x t (c-1)) e' i t ht) k t (by omega)
  rw [← r, ← r]
  constructor
  · have := q (c-(a-t-(i*p:Nat))).toNat
    rw [show c-((c-(a-t-(i*p:Nat))).toNat:Int) = a-t-(i*p:Nat) by omega] at this
    rw [← this, show a-(t:Int)-((i*p:Nat):Int) = a-((t+i*p:Nat):Int) by omega]
    exact black _ (by omega)
  · have := q (c-(a-t-(i*p+1:Nat))).toNat
    rw [show c-((c-(a-t-(i*p+1:Nat))).toNat:Int) = a-t-(i*p+1:Nat) by omega] at this
    rw [← this, show a-(t:Int)-((i*p+1:Nat):Int) = a-((t+i*p:Nat):Int)-1 by omega]

/-- **What two repeating neighbours ask of the outside.** If a left-moving diagonal stays black, the next one out is
    eventually periodic, and its period is neither one nor two. -/
theorem outside (hx : LeftOf c x) (p0 : EventuallyPeriodic fun t => x t c)
    (p1 : EventuallyPeriodic fun t => x t (c-1)) {T : Nat} (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) :
    EventuallyPeriodic (fun t => x t (a-t-1)) ∧
    ¬ ∃ S : Nat, ∀ t : Nat, S ≤ t → x (t+2) (a-(t+2:Nat)-1) = x t (a-t-1) := by
  obtain ⟨S, p, hp, e, e'⟩ := common_period p0 p1
  have cl := closes_out hx e e' black
  refine ⟨periodic_of_closed hp fun t ht => (cl 2 t ht).2, fun ⟨V, b⟩ => ?_⟩
  have q := (cl 5 (max (max (max S T) (a-c).toNat) V) (by omega)).1
  rw [show 5*p = (5*p-5)+5 by omega, two_open (d := fun t => x t (a-t-1)) b _ _ (Nat.le_max_right _ V)] at q
  exact absurd q (by decide)

/-- Jen's theorem for two neighbours, read this way: outside the edge of a pyramid the next diagonal is white. -/
theorem white_outside (hx : LeftOf c x) {T : Nat} (black : ∀ t : Nat, T ≤ t → x t (a-t) = true)
    (white : ∀ t : Nat, T ≤ t → x t (a-t-1) = false) :
    ¬ ((EventuallyPeriodic fun t => x t c) ∧ EventuallyPeriodic fun t => x t (c-1)) :=
  fun ⟨p0, p1⟩ => (outside hx p0 p1 black).2 ⟨T, fun t ht => by rw [white _ (by omega), white _ ht]⟩

end Ruliology.CellularAutomata.Rule30Hearing
