module

public import GrowingRing

/-! Opposite checkerboard phases, and the clock that measures time since unlocking. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PhaseJoin

open Rule30GrowingRing Rule30Jen Rule30Realization Rule30CheckerboardLock
variable {f : Nat → Plane} {n : Nat}

/-- An infinite row with the left checkerboard, the starting word and the
    unique alternating continuation of its final cell. -/
def join (n : Nat) (f : Nat → Plane) (i : Int) : Bool :=
  if i < 0 then cb i
  else if i < (n:Int)-1 then f 0 i
  else xor (f 0 (n-1)) (cb (i-((n:Int)-1)))

def Alternates (x : Plane) (z : Int) : Prop :=
  ∀ i : Int, z ≤ i → x (i+1) = !x i

theorem join_tail (h : East n f) : Alternates (join n f) (n-1) := by
  intro i l
  have := h.pos
  simp only [join, ite_eq_right (show ¬i<0 by omega),ite_eq_right (show ¬i+1<0 by omega),
    ite_eq_right (show ¬i<(n:Int)-1 by omega),ite_eq_right (show ¬i+1<(n:Int)-1 by omega),
    show i+1-((n:Int)-1)=i-((n:Int)-1)+1 by omega,cb_add_one]
  cases f 0 (n-1) <;> cases cb (i-((n:Int)-1)) <;> rfl

theorem tail_persists {x : Plane} {z : Int} (a : Alternates x z) (t : Nat) :
    ∀ i, z+(t:Int) ≤ i → evol x t i = x i := by
  induction t with
  | zero => intro i _; rfl
  | succ t ih =>
    intro i l
    have e := a (i-1) (by omega)
    rw [show i-1+1=i by omega] at e
    rw [evol,ih _ (by omega),ih _ (by omega),ih _ (by omega),a _ (by omega),e]
    cases x (i-1) <;> rfl

theorem moving_tail {x : Plane} {z : Int} (a : Alternates x z) (t : Nat) :
    Alternates (evol x t) (z+t) := by
  intro i l
  rw [tail_persists a _ _ (by omega),tail_persists a _ _ l,a _ (by omega)]

theorem join_cut (h : East n f) (t : Nat) (i : Int) (l : -1 ≤ i) (r : i < (n:Int)+t) :
    f t i = evol (join n f) t i := by
  have a := h.pos
  induction t generalizing i with
  | zero =>
    by_cases b : i < 0
    · rw [show i = -1 by omega,h.left]; rfl
    by_cases c : i < (n:Int)-1
    · simp [evol,join,b,c]
    rw [show i=(n:Int)-1 by omega]
    simp [evol,join,show ¬(n:Int)-1<0 by omega, cb]
  | succ t ih =>
    by_cases b : i < 0
    · rw [show i= -1 by omega,h.left,cb_left (fun j hj => by simp [join,hj]) _ _ (by decide)]
      rfl
    have alt := moving_tail (join_tail h) t
    by_cases c : i = (n:Int)+t
    · subst i
      rw [h.last,evol,ih _ (by omega) (by omega),alt _ (by omega)]
      cases evol (join n f) t (n+(t:Int)) <;> simp [rule]
    rw [h.step _ _ (by omega) (by omega),evol,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]
    by_cases d : i+1 = (n:Int)+t
    · rw [alt _ (by omega),d,h.right]
      cases evol (join n f) t i <;> simp [rule]
    rw [ih _ (by omega) (by omega)]

/-- The phase change is a single equal pair at −1,0. -/
def seam (i : Int) : Bool := if i < 0 then cb i else !(cb i)

theorem single_join (_h : East 1 f) (a : f 0 0 = true) : join 1 f = seam := by
  funext i
  by_cases e : i < 0 <;> simp [join, seam,a,e]

theorem single_cut (h : East 1 f) (a : f 0 0 = true)
    (t : Nat) (i : Int) (l : 0 ≤ i) (r : i ≤ (t:Int)) :
    f t i = evol seam t i := by
  rw [← single_join h a]
  exact join_cut h t i (by omega) (by omega)

/-- Checkerboard subtraction turns Rule 30 into alternating local rules.
    This holds on every infinite initial row. -/
def changed (x : Plane) (i : Int) : Bool := xor (x i) (cb i)
def staggered (x : Plane) (i : Int) : Bool :=
  xor (x (i-1)) (if cb i then x i && !(x (i+1)) else g210 (x i) (x (i+1)))

theorem change_tick (x : Plane) (t : Nat) :
    changed (evol x (t+1)) = staggered (changed (evol x t)) := by
  funext i
  simp only [changed,staggered,evol,cb_add_one,cb_sub_one]
  cases cb i <;> cases evol x t (i-1) <;> cases evol x t i <;>
    cases evol x t (i+1) <;> rfl

def stepInput (i : Int) : Bool := decide (0 ≤ i)
def runPair : Nat → Plane
  | 0 => stepInput
  | t+1 => staggered (runPair t)

theorem step_conjugacy (t : Nat) : runPair t = changed (evol seam t) := by
  induction t with
  | zero =>
    funext i
    by_cases b : i<0
    · simp [runPair,stepInput,seam,changed,evol,b,show ¬0≤i by omega]
    simp [runPair,stepInput,seam,changed,evol,b,show 0≤i by omega]
  | succ t ih => rw [runPair,ih,change_tick]

theorem step_reads_ring (h : East 1 f) (a : f 0 0 = true)
    (t : Nat) (i : Int) (l : 0 ≤ i) (r : i ≤ (t:Int)) :
    runPair t i = xor (f t i) (cb i) := by
  rw [step_conjugacy,single_cut h a _ _ l r]
  rfl

theorem past_one_unlocked (L : Int) : ¬ Lock (past 1) L := by
  intro h
  have ⟨before,atFront⟩ := lock_front h
  have clean := pre_clean_left _ _ 0 ((past_step 0).pre _) (fun i hi => by simp [past,initial,hi])
  have l : L ≥ -4 := by
    apply Classical.byContradiction
    intro e
    rw [clean L (by omega)] at atFront
    revert atFront
    cases cb L <;> decide
  have r : L ≤ -4 := by
    apply Classical.byContradiction
    intro e
    have c := before (-4) (by omega)
    exact (by decide +kernel : past 1 (-4) ≠ cb (-4)) c
  rw [show L= -4 by omega] at h
  obtain ⟨a,_,_,e⟩ := h
  have z := e 5 (by omega)
  cases a <;> revert z <;> decide +kernel

/-- On the right-white extension, the earliest backward hit of the lock
    from the row at tick t is exactly t+2. -/
theorem first_lock (t : Nat) :
    Lock (past 2) (-8) ∧ evol (past 2) (t+2) = evol initial t ∧
    (∀ j : Nat, j < t+2 → ∀ L : Int, ¬Lock (evol (past 1) j) L) := by
  refine ⟨past_lock _ (by decide),?_,?_⟩
  · rw [Nat.add_comm t 2,past_forward]
  intro j _ L h
  exact past_one_unlocked _ (lock_run _ j L h)

end Ruliology.CellularAutomata.Rule30PhaseJoin
