import Ruliology.CellularAutomata.Rule30Realization

/-! Simultaneous flips, with the kit's actual Rule 30 evolution.
All rows are on ℤ. The boundary arguments require no cyclic approximation. -/
namespace FlipComposition
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Row := Int → Bool
def plus (x d : Row) : Row := fun j => xor (x j) (d j)
def step (x : Row) : Row := fun j => rule (x (j-1)) (x j) (x (j+1))
def flip (x : Row) (a : Int) : Row := fun j => xor (x j) (decide (j=a))
def linear (x d : Row) (j : Int) :=
  xor (d (j-1)) (xor (d j && !(x (j+1))) (d (j+1) && !(x j)))
def adjacent (d : Row) (j : Int) := d j && d (j+1)
def response (x d : Row) := plus (step (plus x d)) (step x)

theorem one_tick (x d : Row) :
    response x d = plus (linear x d) (adjacent d) := by
  funext j
  simp only [response, step, plus, linear, adjacent, rule]
  cases x (j-1) <;> cases x j <;> cases x (j+1) <;>
    cases d (j-1) <;> cases d j <;> cases d (j+1) <;> rfl

/-- In a temporal difference, recover the next site to the left. -/
theorem decode (x : Row) (j : Int) :
    x (j-1) = xor (plus x (step x) j) (!(x j) && x (j+1)) := by
  simp only [plus, step, rule]
  cases x (j-1) <;> cases x j <;> cases x (j+1) <;> rfl

theorem finite_injective (x y : Row) (bound : Int)
    (right : ∀ i : Int, bound ≤ i → x i = y i)
    (h : plus x (step x) = plus y (step y)) : x = y := by
  have scan : ∀ n : Nat, ∀ i : Int, bound - n ≤ i → x i = y i := by
    intro n
    induction n with
    | zero => simpa using right
    | succ n ih =>
      intro i hi
      have a := decode x (i+1)
      rw [h, ih (i+1) (by omega), ih (i+1+1) (by omega), ← decode y] at a
      simpa using a
  funext i
  exact scan (bound-i).toNat i (by omega)

/-- Nonlinear version of a sum of individual responses. A correction is
emitted wherever the quadratic term of the sum differs from the sum of
quadratic terms. The list can have arbitrary length and overlapping rows. -/
def sum : List Row → Row
  | [] => fun _ => false
  | x::xs => plus x (sum xs)

private theorem sumPair (f g : Row → Row) (ds : List Row) :
    sum (ds.map fun d => plus (f d) (g d)) =
    plus (sum (ds.map f)) (sum (ds.map g)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, sum, ih]
    funext j
    simp only [plus]
    cases f d j <;> cases g d j <;> cases sum (ds.map f) j <;>
      cases sum (ds.map g) j <;> rfl

private theorem linearPlus (x a b : Row) :
    linear x (plus a b) = plus (linear x a) (linear x b) := by
  funext j
  simp only [linear, plus]
  cases x j <;> cases x (j+1) <;> cases a (j-1) <;> cases a j <;> cases a (j+1) <;>
    cases b (j-1) <;> cases b j <;> cases b (j+1) <;> rfl

private theorem sumLinear (x : Row) (ds : List Row) :
    sum (ds.map (linear x)) = linear x (sum ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, sum, ih, linearPlus]

def births (ds : List Row) := plus (adjacent (sum ds)) (sum (ds.map adjacent))

theorem composition (x : Row) (ds : List Row) :
    response x (sum ds) = plus (sum (ds.map (response x))) (births ds) := by
  have f : response x = fun d => plus (linear x d) (adjacent d) := funext (one_tick x)
  rw [f, sumPair, sumLinear]
  funext j
  simp only [births, plus]
  cases linear x (sum ds) j <;> cases adjacent (sum ds) j <;>
    cases sum (ds.map adjacent) j <;> rfl

/-- Choose any decomposition of births into new impulses. -/
def WaveRun (x : Row) (ds : Nat → List Row) : Prop :=
  ∀ t, sum (ds (t+1)) =
    plus (sum ((ds t).map (response (evol x t)))) (births (ds t))

theorem all_ticks {x : Row} {ds : Nat → List Row} (h : WaveRun x ds) (t : Nat) :
    sum (ds t) = plus (evol (plus x (sum (ds 0))) t) (evol x t) := by
  induction t with
  | zero =>
    funext j
    simp only [plus, evol]
    cases x j <;> cases sum (ds 0) j <;> rfl
  | succ t ih =>
    rw [h, ← composition, ih]
    let y := evol (plus x (sum (ds 0))) t
    have cancel : plus (evol x t) (plus y (evol x t)) = y := by
      funext i
      simp only [plus]
      cases evol x t i <;> cases y i <;> rfl
    unfold response
    rw [cancel]
    rfl

def dmg (x : Row) (a : Int) (t : Nat) := plus (evol (flip x a) t) (evol x t)
def error (x : Row) (a b : Int) (t : Nat) := plus (dmg (flip x b) a t) (dmg x a t)

theorem edge (x : Row) (a : Int) (t : Nat) :
    dmg x a t (a+t) = true ∧ ∀ j : Int, a+t < j → dmg x a t j = false := by
  induction t with
  | zero =>
    simp only [dmg, plus, evol, flip, Int.natCast_zero, Int.add_zero]
    constructor
    · cases x a <;> simp
    · intro j hj
      simp [show j ≠ a by omega]
  | succ t ih =>
    have eq (j : Int) (h : a+t<j) : evol (flip x a) t j = evol x t j := by
      have p := ih.2 j h
      simpa [dmg,plus] using p
    constructor
    · have h := ih.1
      simp only [dmg,plus] at h ⊢
      simp only [evol,Int.natCast_succ,show a+((t:Int)+1)-1=a+t by omega,
        eq (a+((t:Int)+1)) (by omega),eq (a+((t:Int)+1)+1) (by omega),rule]
      revert h
      cases evol (flip x a) t (a+t) <;> cases evol x t (a+t) <;>
        cases evol x t (a+((t:Int)+1)) <;> cases evol x t (a+((t:Int)+1)+1) <;> decide
    · intro j hj
      simp [dmg,plus,evol,eq (j-1) (by omega),eq j (by omega),eq (j+1) (by omega)]

private theorem inner (x : Row) (a : Int) (t : Nat) :
    dmg x a (t+1) (a+((t+1:Nat):Int)-1) =
    xor (dmg x a t (a+t-1)) (!(evol x t (a+t+1))) := by
  have h := (edge x a t).1
  have e := (edge x a t).2 (a+t+1) (by omega)
  have same : evol (flip x a) t (a+t+1) = evol x t (a+t+1) := by simpa [dmg,plus] using e
  rw [show a+((t+1:Nat):Int)-1=a+t by omega]
  simp only [dmg,plus] at h ⊢
  simp only [evol,rule,same]
  revert h
  cases evol (flip x a) t (a+t) <;> cases evol x t (a+t) <;>
    cases evol x t (a+t+1) <;> cases evol x t (a+t-1) <;>
    cases evol (flip x a) t (a+t-1) <;> decide

/-- The boundary of interference between two flips is a running parity
of one diagonal of the other single-flip response. -/
theorem parity (x : Row) (a b : Int) (t : Nat) :
    error x a b (t+1) (a+((t+1:Nat):Int)-1) =
    xor (error x a b t (a+t-1)) (dmg x b t (a+t+1)) := by
  unfold error
  simp only [plus, inner]
  unfold dmg plus
  generalize evol (flip (flip x b) a) t (a+t-1) = p
  generalize evol (flip x b) t (a+t-1) = q
  generalize evol (flip x a) t (a+t-1) = r
  generalize evol x t (a+t-1) = s
  cases p <;> cases q <;> cases r <;> cases s <;> cases evol (flip x b) t (a+t+1) <;>
    cases evol x t (a+t+1) <;> rfl

def start : Row := fun j => decide (j=0)
def odd : Nat → Bool
  | 0 => false
  | t+1 => !(odd t)

private theorem seed_edge (t : Nat) :
    evol start t t = true ∧ evol start t ((t:Int)-1) = odd t ∧
    ∀ j : Int, t < j → evol start t j = false := by
  induction t with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    intro j hj
    simp [evol,start,show j ≠ 0 by omega]
  | succ t ih =>
    obtain ⟨tip,next,rest⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simp [evol,rule,tip,rest ((t:Int)+1) (by omega),rest ((t:Int)+1+1) (by omega)]
    · simp [evol,rule,odd,tip,next]
    · intro j hj
      simp [evol,rule,rest (j-1) (by omega),rest j (by omega),rest (j+1) (by omega)]

/-- Flipping +1 on the singleton is confined to the last two sites. -/
theorem stripe (t : Nat) :
    dmg start 1 t t = odd t ∧ ∀ j : Int, j<t → dmg start 1 t j = false := by
  induction t with
  | zero =>
    refine ⟨rfl,?_⟩
    intro j hj
    simp [dmg,evol,flip,plus,show j ≠ 1 by omega]
  | succ t ih =>
    obtain ⟨tip,next,rest⟩ := seed_edge t
    have east := (edge start 1 t).1
    rw [show 1+(t:Int)=t+1 by omega] at east
    have h := ih.1
    simp only [dmg,plus,tip,rest ((t:Int)+1) (by omega)] at east h
    have same (j : Int) (hj : j<t) : evol (flip start 1) t j = evol start t j := by
      simpa [dmg,plus] using ih.2 j hj
    constructor
    · simp only [dmg,plus,evol,odd,Int.natCast_succ,Int.add_sub_cancel,rule,tip,
        rest ((t:Int)+1) (by omega),rest ((t:Int)+1+1) (by omega)]
      revert h east
      cases odd t <;> cases evol (flip start 1) t t <;>
        cases evol (flip start 1) t ((t:Int)+1) <;>
        cases evol (flip start 1) t ((t:Int)+1+1) <;> decide
    · intro j hj
      by_cases e : j+1=t
      · have je : j=(t:Int)-1 := by omega
        subst j
        simp only [dmg,plus,evol,rule,same ((t:Int)-1-1) (by omega),
          same ((t:Int)-1) (by omega),Int.sub_add_cancel,next,tip]
        revert h
        cases odd t <;> cases evol (flip start 1) t t <;>
          cases evol start t ((t:Int)-1-1) <;> decide
      · by_cases f : j=t
        · subst j
          simp only [dmg,plus,evol,rule,same ((t:Int)-1) (by omega),tip,next]
          revert east
          cases odd t <;> cases evol (flip start 1) t t <;>
            cases evol (flip start 1) t ((t:Int)+1) <;>
            cases evol start t ((t:Int)+1) <;> decide
        · simp [dmg,plus,evol,same (j-1) (by omega),same j (by omega),same (j+1) (by omega)]

private theorem update (x : Row) (a : Int) (t : Nat) :
    dmg x a (t+1) = plus (linear (evol x t) (dmg x a t)) (adjacent (dmg x a t)) := by
  have h : plus (evol x t) (dmg x a t) = evol (flip x a) t := by
    funext j
    simp only [plus,dmg]
    cases evol x t j <;> cases evol (flip x a) t j <;> rfl
  rw [← one_tick]
  unfold response
  rw [h]
  rfl

theorem separated (a : Int) (ha : a ≤ -2) (t : Nat) :
    dmg (flip start 1) a t = dmg start a t := by
  induction t with
  | zero =>
    funext j
    simp only [dmg,evol,plus,flip]
    cases start j <;> cases decide (j=1) <;> cases decide (j=a) <;> rfl
  | succ t ih =>
    funext j
    by_cases eq : j = a+((t+1:Nat):Int)
    · subst j
      rw [(edge _ _ _).1,(edge _ _ _).1]
    by_cases far : a+((t+1:Nat):Int) < j
    · rw [(edge _ _ _).2 j far,(edge _ _ _).2 j far]
    have same (i : Int) (hi : i < t) : evol (flip start 1) t i = evol start t i := by
      simpa [dmg,plus] using (stripe t).2 i hi
    rw [update,update start,ih]
    simp only [plus,linear,same j (by omega),same (j+1) (by omega)]

theorem no_error (a : Int) (ha : a ≤ -2) (t : Nat) (j : Int) :
    error start a 1 t j = false := by simp [error,separated a ha,plus]

def track (t : Nat) := error start (-1) 1 t ((t:Int)-2)

theorem track_step (t : Nat) : track (t+1) = xor (track t) (odd t) := by
  have p := parity start (-1) 1 t
  rw [show -1+(t:Int)+1=t by omega, (stripe t).1,
      show -1+((t+1:Nat):Int)-1=((t+1:Nat):Int)-2 by omega,
      show -1+(t:Int)-1=(t:Int)-2 by omega] at p
  exact p

theorem interference_0011 :
    track 0 = false ∧ track 1 = false ∧ ∀ t, track (t+2) = !(track t) := by
  refine ⟨rfl,rfl,?_⟩
  intro t
  rw [track_step,track_step,odd]
  cases track t <;> cases odd t <;> rfl

/-- For the initial natural flip set, the joint run is the original orbit one tick on. -/
theorem temporal (t : Nat) :
    evol (flip (flip start 1) (-1)) t = cell (t+1) := by
  induction t with
  | zero =>
    funext j
    simp only [evol,flip,start,cell,rule,show (j-1=0) ↔ (j=1) by omega,
      show (j+1=0) ↔ (j= -1) by omega]
    by_cases a : j=1
    · subst j; decide
    by_cases b : j=0
    · subst j; decide
    simp [a,b]
  | succ t ih =>
    funext j
    rw [evol, ih]
    rfl

end FlipComposition
