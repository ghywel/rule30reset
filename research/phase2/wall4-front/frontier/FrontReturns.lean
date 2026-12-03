import Ruliology.CellularAutomata.Rule30LightCone

namespace FrontReturns
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30LightCone

abbrev Row := Int → Bool
def step (x : Row) (j : Int) := rule (x (j-1)) (x j) (x (j+1))
def AgreeWest (x y : Row) (m : Int) := ∀ j, j<m → x j=y j
def Ready (x y : Row) (m : Int) := AgreeWest x y m ∧ x m=false ∧ y m=true ∧ x (m+1)=false
def Return (x y : Row) (m : Int) := Ready x y m ∧ y (m+1)=true

private theorem commonStep {x y : Row} {m j : Int} (w : AgreeWest x y m) (h : j+1<m) :
    step x j=step y j := by
  unfold step
  rw [w _ (by omega), w _ (by omega), w _ h]

/-- Two white controls advance the physical front and give 00/11. -/
theorem advance {x y : Row} {m : Int} (h : Ready x y m)
    (c : x (m-1)=false) (u : x (m-2)=false) : Return (step x) (step y) (m-1) := by
  rcases h with ⟨w,xm,ym,xe⟩
  have yc := (w (m-1) (by omega)).symm.trans c
  have yu := (w (m-2) (by omega)).symm.trans u
  refine ⟨⟨fun j hj => commonStep w (by omega), ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [step, show m-1-1=m-2 by omega, show m-1+1=m by omega,
      c,u,yc,yu,xm,ym,xe,rule] <;> simp

/-- A black control holds the physical front at its present site and exchanges
its white and black copies. The resulting state meets the advance hypothesis. -/
theorem hold {x y : Row} {m : Int} (h : Return x y m) (c : x (m-1)=true) :
    Ready (step y) (step x) m := by
  rcases h with ⟨⟨w,xm,ym,xe⟩,ye⟩
  have yc := (w (m-1) (by omega)).symm.trans c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hh : j+1<m
    · exact (commonStep w hh).symm
    · obtain rfl : j=m-1 := by omega
      simp only [step,yc,c,rule,Bool.true_or]
      rw [w _ (by omega)]
  · simp [step,yc,ym,rule]
  · simp [step,c,xm,xe,rule]
  · simp [step,show m+1-1=m by omega,ym,ye,rule]

/-! The western controls can be prescribed at arbitrary times. Observation d
uses the site with leftmost raw input -(d+1). Each raw pivot is used once. -/

private def setBit (x : Row) (p : Int) (v : Bool) : Row :=
  fun j => if j=p then v else x j

private def put (x : Row) (t : Nat) (p : Int) (v : Bool) : Row :=
  if evol x t (p+t)=v then x else setBit x p (!(x p))

private theorem put_east (x : Row) (t : Nat) (p : Int) (v : Bool) {j : Int} (h : p<j) :
    put x t p v j=x j := by
  simp only [put]; split <;> simp [setBit,show j≠p by omega]

private theorem put_works (x : Row) (t : Nat) (p : Int) (v : Bool) :
    evol (put x t p v) t (p+t)=v := by
  unfold put
  split
  · assumption
  · rename_i h
    have flip := evol_flip_leftmost (x:=x) (x':=setBit x p (!(x p))) t (p+t)
      (fun q lo _ => by simp [setBit, show q≠p by omega])
      (by simp [setBit])
    rw [flip]
    cases val : evol x t (p+t) <;> cases v <;> simp_all

def pivot (d : Nat) : Int := -(d:Int)-1
private def stage (base : Row) (times : Nat → Nat) (bits : Nat → Bool) : Nat → Row
  | 0 => base
  | d+1 => put (stage base times bits d) (times d) (pivot d) (bits d)

private theorem stage_stable (base : Row) (times : Nat → Nat) (bits : Nat → Bool)
    {n k : Nat} (h : n≤k) {j : Int} (hj : pivot n<j) :
    stage base times bits k j=stage base times bits n j := by
  induction k with
  | zero =>
    obtain rfl : n=0 := by omega
    rfl
  | succ k ih =>
    by_cases e : n=k+1
    · rw [e]
    · rw [stage,put_east _ _ _ _ (by unfold pivot at *; omega)]
      exact ih (by omega)

/-- Given an entire fixed initial half on j≥0, any sequence of cell readings
is attainable on probes whose successive western light-cone endpoints are
-1,-2,... . The physical time may be any function of the index. -/
theorem prescribe_west (base : Row) (times : Nat → Nat) (bits : Nat → Bool) :
    ∃ x : Row, (∀ j, 0≤j → x j=base j) ∧
      ∀ d, evol x (times d) (pivot d+times d)=bits d := by
  let x : Row := fun j => stage base times bits (-j).toNat j
  have agree (n : Nat) (j : Int) (hj : pivot n<j) :
      x j=stage base times bits n j := by
    dsimp [x]
    exact (stage_stable base times bits (n:=(-j).toNat) (k:=n)
      (by unfold pivot at *; omega) (by unfold pivot; omega)).symm
  refine ⟨x,fun j hj => agree 0 j (by unfold pivot; omega),fun d => ?_⟩
  have win : evol x (times d) (pivot d+times d) =
      evol (stage base times bits (d+1)) (times d) (pivot d+times d) := by
    apply evol_window
    intro q lo _
    apply agree
    unfold pivot at *
    omega
  exact win.trans (put_works _ _ _ _)

/-! Program a physical sequence of front steps. True advances, false holds. -/
def distance (go : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => distance go t + if go t then 1 else 0

def cut (go : Nat → Bool) (t : Nat) := t+distance go t
def front (go : Nat → Bool) (t : Nat) : Int := -(distance go t:Int)

private theorem cut_succ (go : Nat → Bool) (t : Nat) :
    cut go (t+1)=cut go t+1+(if go t then 1 else 0) := by
  unfold cut
  rw [distance]
  omega

private theorem cut_mono (go : Nat → Bool) {t u : Nat} (h : t≤u) :
    cut go t≤cut go u := by
  induction u with
  | zero =>
    have e : t=0 := by omega
    simp [e]
  | succ u ih =>
    by_cases he : t=u+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (by rw [cut_succ]; omega)

private def owns (go : Nat → Bool) (n t : Nat) := cut go t≤n ∧ n<cut go (t+1)

private theorem owner_unique (go : Nat → Bool) {n t u : Nat}
    (h : owns go n t) (g : owns go n u) : t=u := by
  rcases h with ⟨h1,h2⟩; rcases g with ⟨g1,g2⟩
  by_cases ht : t<u
  · have := cut_mono go (show t+1≤u by omega); omega
  by_cases hu : u<t
  · have := cut_mono go (show u+1≤t by omega); omega
  omega

private theorem controls (base : Row) (go : Nat → Bool) :
    ∃ x : Row, (∀ j, 0≤j → x j=base j) ∧
      (∀ t, evol x t (front go t-1) = !(go t)) ∧
       ∀ t, go t=true → evol x t (front go t-2)=false := by
  classical
  let owner (n : Nat) := if h : ∃ t, owns go n t then h.choose else 0
  have own {t n} (h : owns go n t) : owner n=t := by
    have ex : ∃ u, owns go n u := ⟨t,h⟩
    simp only [owner,dite_eq_left ex]
    exact owner_unique go ex.choose_spec h
  let value (n : Nat) := if n=cut go (owner n) then !(go (owner n)) else false
  obtain ⟨x,east,read⟩ := prescribe_west base owner value
  refine ⟨x,east,fun t => ?_,fun t h => ?_⟩
  · have o : owner (cut go t)=t := own ⟨by omega, by rw [cut_succ]; omega⟩
    have eq := read (cut go t)
    simp only [value,o,ite_true] at eq
    rwa [show pivot (cut go t)+t=front go t-1 by unfold pivot cut front; omega] at eq
  · have o : owner (cut go t+1)=t := own ⟨by omega, by rw [cut_succ,h]; simp⟩
    have eq := read (cut go t+1)
    simp only [value,o,show cut go t+1≠cut go t by omega,ite_false] at eq
    rwa [show pivot (cut go t+1)+t=front go t-2 by unfold pivot cut front; omega] at eq

/-- The identity of the white copy, with A identified as false. -/
def phase (go : Nat → Bool) : Nat → Bool
  | 0 => false
  | t+1 => if go t then phase go t else !(phase go t)

def side (p : Bool) (x y : Row) : Row := if p then y else x
def flipZero (x : Row) : Row := fun j => if j=0 then !(x j) else x j

private theorem raw_west {p : Bool} {x y : Row} {m j : Int}
    (h : AgreeWest (side p x y) (side (!p) x y) m) (lo : j<m) :
    side p x y j=x j := by
  cases p with
  | false => rfl
  | true => exact h j lo

private theorem next_side {p : Bool} (x y : Row) (t : Nat) :
    side p (evol x (t+1)) (evol y (t+1)) = step (side p (evol x t) (evol y t)) := by
  cases p <;> rfl

/-- Every physical step word starting with an advance and having no consecutive
holds occurs as the actual front of a single flip on one pair of full rows.
The western half is chosen, the eastern half is any specified one beginning in
white. The phase specifies which copy is white at the front at every tick. -/
theorem program_front (base : Row) (b0 : base 0=false) (b1 : base 1=false)
    (go : Nat → Bool) (first : go 0=true) (separated : ∀ t, go t=false → go (t+1)=true) :
    ∃ x : Row, (∀ j, 0≤j → x j=base j) ∧
      ∀ t, Ready (side (phase go t) (evol x t) (evol (flipZero x) t))
                    (side (!(phase go t)) (evol x t) (evol (flipZero x) t)) (front go t) ∧
        (go t=false → Return (side (phase go t) (evol x t) (evol (flipZero x) t))
                           (side (!(phase go t)) (evol x t) (evol (flipZero x) t)) (front go t)) := by
  obtain ⟨x,east,ctrl,extra⟩ := controls base go
  refine ⟨x,east,?_⟩
  intro t
  induction t with
  | zero =>
    constructor
    · change Ready x (flipZero x) 0
      have z := (east 0 (by decide)).trans b0
      exact ⟨fun j hj => by simp [flipZero,show j≠0 by omega], z, by simp [flipZero,z],
        (east 1 (by decide)).trans b1⟩
    · simp [first]
  | succ t ih =>
    rcases ih with ⟨ready, strong⟩
    have c := (raw_west ready.1 (show front go t-1<front go t by omega)).trans (ctrl t)
    cases g : go t with
    | true =>
      have u := (raw_west ready.1 (show front go t-2<front go t by omega)).trans (extra t g)
      have returned := advance ready (by simpa [g] using c) u
      have position : front go (t+1)=front go t-1 := by simp [front,distance,g]; omega
      simp only [phase,g,ite_true,position,next_side]
      exact ⟨returned.1,fun _ => returned⟩
    | false =>
      have held := hold (strong g) (by simpa [g] using c)
      have position : front go (t+1)=front go t := by simp [front,distance,g]
      simp only [phase,g,Bool.false_eq_true,ite_false,Bool.not_not,position,next_side]
      exact ⟨held,fun impossible => by simp [separated t g] at impossible⟩

/-- Sharpness at the stated synchronization time. If the first neighbour east
of the initial single flip is black, a first hit at -1 on tick one cannot
be followed by a first hit at -2 exactly two ticks later. -/
theorem black_east_excludes_first_long (x : Row) (east : x 1=true)
    (reached : evol x 1 (-1) ≠ evol (flipZero x) 1 (-1))
    (skipped : evol x 2 (-2) = evol (flipZero x) 2 (-2)) :
    evol x 3 (-2) = evol (flipZero x) 3 (-2) := by
  simp +decide only [evol,flipZero,rule,Int.reduceAdd,Int.reduceSub,
    Int.reduceNeg,ite_true,ite_false,east] at *
  revert reached skipped
  generalize x (-5) = v0
  generalize x (-4) = v1
  generalize x (-3) = v2
  generalize x (-2) = v3
  generalize x (-1) = v4
  generalize x 0 = v5
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> decide

/-- The actual difference starts exactly at m on this row. -/
def FirstAt (x y : Row) (m : Int) := AgreeWest x y m ∧ x m≠y m

private theorem first_of_ready {p : Bool} {x y : Row} {m : Int}
    (r : Ready (side p x y) (side (!p) x y) m) : FirstAt x y m := by
  cases p <;> rcases r with ⟨w,z,b,_⟩
  · exact ⟨w, by change x m=false at z; change y m=true at b; simp [z,b]⟩
  · exact ⟨fun j h => (w j h).symm,
      by change y m=false at z; change x m=true at b; simp [z,b]⟩

/-- Exactly which fixed eastern halves admit the whole jagged itinerary
language, starting with the first westward step at tick one. -/
theorem all_itineraries_iff (base : Row) (b0 : base 0=false) :
    (∀ go : Nat → Bool, go 0=true → (∀ t, go t=false → go (t+1)=true) →
      ∃ x : Row, (∀ j, 0≤j → x j=base j) ∧
        ∀ t, FirstAt (evol x t) (evol (flipZero x) t) (front go t)) ↔ base 1=false := by
  constructor
  · intro all
    cases b1 : base 1 with
    | false => rfl
    | true =>
      let go (t : Nat) := decide (t≠1)
      have sep : ∀ t, go t=false → go (t+1)=true := by
        intro t h
        simp only [go,decide_eq_false_iff_not] at h
        have e : t=1 := by omega
        subst t
        decide
      obtain ⟨x,east,fronts⟩ := all go (by decide) sep
      have reached := (fronts 1).2
      have keep := (fronts 2).1 (-2) (by decide)
      have newHit := (fronts 3).2
      exact False.elim (newHit (black_east_excludes_first_long x
        ((east 1 (by decide)).trans b1) reached keep))
  · intro b1 go first sep
    obtain ⟨x,east,h⟩ := program_front base b0 b1 go first sep
    exact ⟨x,east,fun t => first_of_ready (h t).1⟩

end FrontReturns
