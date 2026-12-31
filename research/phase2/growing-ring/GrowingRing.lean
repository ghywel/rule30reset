module

public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing

/-! Rule 30 with one black bit inserted each tick at a marked seam.
    West is indexed from the right. East is indexed from the left. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GrowingRing
open Rule30Jen Rule30Realization
abbrev Row := Nat → Bool
abbrev History := Nat → Row

/-- At tick t, depths 0,…,n+t-1 are the word, and depth n+t is
    the incoming black. Its updated value is the new westernmost bit.
    Both occurrences of the incoming bit use the same pre-update value. -/
structure West (n : Nat) (s : History) : Prop where
  pos : 0 < n
  seam : ∀ t, s t (n+t) = true
  step : ∀ t j, j < n+t →
    s (t+1) j = rule (s t (j+1)) (s t j) (if j=0 then true else s t (j-1))
  feed : ∀ t, s (t+1) (n+t) = !(s t 0)

abbrev tip (s : History) (t : Nat) := s t 0

/-- Rebuild stationary columns from the tip, including virtual columns
    beyond the growing interval. No periodicity assumption is made. -/
def col (s : History) : Nat → Nat → Bool
  | 0, t => tip s t
  | 1, t => !(tip s (t+1))
  | j+2, t => xor (col s (j+1) (t+1)) (col s (j+1) t || col s j t)

private theorem twoStep {motive : Nat → Prop} (zero : motive 0)
    (one : motive 1) (more : ∀ j, motive j → motive (j+1) → motive (j+2))
    (j : Nat) : motive j := by
  suffices h : motive j ∧ motive (j+1) from h.1
  induction j with
  | zero => exact ⟨zero,one⟩
  | succ j ih => exact ⟨ih.2, more j ih.1 ih.2⟩

variable {s : History} {n : Nat}
theorem col_ok (h : West n s) (j t : Nat) (hj : j ≤ n+t) : col s j t = s t j := by
  induction j using twoStep generalizing t with
  | zero => rfl
  | one =>
    have hn := h.pos
    have e := h.step t 0 (by omega)
    simp [col,tip,e,rule]
  | more j ih ih' =>
    rw [col, ih' (t+1) (by omega), ih' t (by omega), ih t (by omega),
        h.step t (j+1) (by omega)]
    simp [rule]

theorem copy_col (s : History) (j t p : Nat)
    (a : ∀ i, t ≤ i → i ≤ t+j → tip s (i+p) = tip s i) :
    col s j (t+p) = col s j t := by
  induction j using twoStep generalizing t with
  | zero => exact a t (by omega) (by omega)
  | one =>
    rw [col,col,show t+p+1=t+1+p by omega, a (t+1) (by omega) (by omega)]
  | more j ih ih' =>
    rw [col,col,show t+p+1=t+1+p by omega, ih' (t+1) (fun i l r => a i (by omega) (by omega)),
        ih' t (fun i l r => a i l (by omega)), ih t (fun i l r => a i l (by omega))]

def lane (s : History) (n k t : Nat) := col s (n+t+k) t

theorem lanes_start (h : West n s) (t : Nat) :
    lane s n 0 t = true ∧ lane s n 1 t = tip s t := by
  have hn := h.pos
  have a := col_ok h (n+t) t (by omega)
  rw [h.seam] at a
  have b := col_ok h (n+t) (t+1) (by omega)
  rw [h.feed] at b
  refine ⟨a,?_⟩
  unfold lane
  generalize e : n+t = i at *
  cases i with
  | zero => omega
  | succ i => rw [col, b, a]; simp

theorem lane_step (s : History) (n k t : Nat) :
    lane s n (k+2) t =
    xor (lane s n k (t+1)) (lane s n k t || lane s n (k+1) t) := by
  unfold lane
  rw [show n+t+(k+2)=n+t+k+2 by omega, col,show n+(t+1)+k=n+t+k+1 by omega,
      show n+t+(k+1)=n+t+k+1 by omega,Bool.or_comm]

/-- Even a finite agreement on the indicated interval forces the two returns. -/
theorem square_window (h : West n s) (t p : Nat)
    (a : ∀ i, t ≤ i → i ≤ 2*t+n+p+1 → tip s (i+p) = tip s i) :
    lane s n p t = true ∧ lane s n (p+1) t = tip s t := by
  have b := lanes_start h (t+p)
  unfold lane at *
  rw [a t (by omega) (by omega)] at b
  rw [← copy_col s (n+t+p) t p (fun i l r => a i l (by omega)),
      ← copy_col s (n+t+(p+1)) t p (fun i l r => a i l (by omega))]
  simpa only [Nat.add_zero, Nat.add_assoc] using b

theorem lane_two (h : West n s) (t : Nat) : lane s n 2 t = false := by
  rw [lane_step s n 0, (lanes_start h (t+1)).1, (lanes_start h t).1]
  simp

theorem lane_three (h : West n s) (t : Nat) :
    lane s n 3 t = xor (tip s (t+1)) (tip s t) := by
  rw [lane_step s n 1, (lanes_start h (t+1)).2, (lanes_start h t).2, lane_two h t]
  simp

/-- Lanes 2 and 3 lose a simultaneous complementation. Every later lane
    is determined by them. -/
theorem loses_sign (h : West n s) (k t q : Nat)
    (a : ∀ i, t ≤ i → i ≤ t+k → tip s (i+q) = !(tip s i)) :
    lane s n (k+2) (t+q) = lane s n (k+2) t := by
  induction k using twoStep generalizing t with
  | zero => rw [lane_two h,lane_two h]
  | one =>
    rw [lane_three h,lane_three h,show t+q+1=t+1+q by omega,
        a (t+1) (by omega) (by omega),a t (by omega) (by omega)]
    cases tip s t <;> cases tip s (t+1) <;> decide
  | more k ih ih' =>
    rw [lane_step s n (k+2),lane_step s n (k+2),show t+q+1=t+1+q by omega,
        ih (t+1) (fun i l r => a i (by omega) (by omega)),ih t (fun i l r => a i l (by omega)),
        show k+2+1=k+1+2 by omega, ih' t (fun i l r => a i l (by omega))]

theorem no_complement_window (h : West n s) (t q : Nat) (hq : 0 < q) :
    ¬ (∀ i, t ≤ i → i ≤ 2*t+n+5*q+1 → tip s (i+q) = !(tip s i)) := by
  intro a
  have e (u : Nat) (l : t ≤ u) (r : u ≤ t+q) :
      lane s n (2*q+1) u = tip s u := by
    refine (square_window h u (2*q) ?_).2
    intro i li ri
    rw [show i+2*q=i+q+q by omega,a (i+q) (by omega) (by omega),a i (by omega) (by omega)]
    simp
  have b := loses_sign h (2*q-1) t q (fun i l r => a i l (by omega))
  rw [show 2*q-1+2=2*q+1 by omega, e (t+q) (by omega) (by omega),
      e t (by omega) (by omega),a t (by omega) (by omega)] at b
  revert b
  cases tip s t <;> decide

theorem no_eventual_antiperiod (h : West n s) (t q : Nat) (hq : 0 < q) :
    ¬ (∀ i, t ≤ i → tip s (i+q) = !(tip s i)) :=
  fun a => no_complement_window h t q hq (fun i l _ => a i l)

/-! Append black. Columns 0 through n+t−1 are the actual word.
    Both virtual sites represent the same incoming black bit. -/
open Rule30CheckerboardLock
abbrev Plane := Int → Bool
structure East (n : Nat) (s : Nat → Plane) : Prop where
  pos : 0 < n
  left : ∀ t, s t (-1) = true
  right : ∀ t, s t (n+(t:Int)) = true
  step : ∀ (t : Nat) (i : Int), 0 ≤ i → i < (n:Int)+t →
    s (t+1) i = rule (s t (i-1)) (s t i) (s t (i+1))
  last : ∀ t, s (t+1) (n+(t:Int)) = !(s t (n+(t:Int)-1))

def extend (n : Nat) (s : Nat → Plane) (i : Int) : Bool :=
  if i < 0 then cb i else if i ≤ (n:Int) then s 0 i else false

def Edge (x : Plane) (r : Int) := x r = true ∧ ∀ i, r < i → x i = false
theorem advances {x : Plane} {r : Int} (h : Edge x r) (t : Nat) :
    Edge (evol x t) (r+t) := by
  induction t with
  | zero => simpa [evol] using h
  | succ t ih =>
    constructor
    · rw [show r+((t+1:Nat):Int)=r+t+1 by omega, evol]
      rw [show r+t+1-1=r+t by omega, ih.1, ih.2 _ (by omega), ih.2 _ (by omega)]
      rfl
    · intro i l
      rw [evol,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

variable {f : Nat → Plane}
theorem extended_edge (h : East n f) : Edge (extend n f) n := by
  constructor
  · simpa [extend,show ¬(n:Int)<0 by omega] using h.right 0
  · intro i hi
    simp [extend,show ¬ i < 0 by omega,show ¬ i ≤ (n:Int) by omega]

theorem cb_left {x : Plane} (h : ∀ i, i < 0 → x i = cb i)
    (t : Nat) (i : Int) (hi : i < 0) : evol x t i = cb i := by
  apply Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion.2 0 x
    (fun j l => h j (by omega)) 0 t (by omega) i (by omega)

theorem east_cut (h : East n f) (t : Nat) (i : Int) (l : -1 ≤ i) (r : i ≤ (n:Int)+t) :
    f t i = evol (extend n f) t i := by
  have a := h.pos
  induction t generalizing i with
  | zero =>
    by_cases b : i < 0
    · rw [show i = -1 by omega, h.left]; rfl
    · simp [evol,extend,b,show i ≤ (n:Int) by omega]
  | succ t ih =>
    by_cases b : i < 0
    · rw [show i = -1 by omega, h.left, cb_left (fun j hj => by simp [extend,hj]) _ _ (by decide)]
      rfl
    by_cases c : i = (n:Int)+((t+1:Nat):Int)
    · subst i
      exact (h.right _).trans (advances (extended_edge h) _).1.symm
    by_cases d : i = (n:Int)+t
    · subst i
      rw [h.last,ih _ (by omega) (by omega),evol,(advances (extended_edge h) t).1]
      simp [rule]
    rw [h.step _ _ (by omega) (by omega),evol,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

def waitPairs (k : Nat) := (108*k+61)/13

theorem shield {x : Plane} (h : ∀ i, i < 0 → x i = cb i) (t k : Nat)
    (age : waitPairs k ≤ t) (i : Int) (l : i < 2*(k:Int)) :
    evol x t i = cb i := by
  by_cases b : i < 0
  · exact cb_left h _ _ b
  have a := Rule30WallPotential.Refined.builds x (-1) k (t-waitPairs k)
    (fun u _ => cb_left h _ _ (by decide))
  change Rule30PulseRelay.EchoGeometry.WBAt x (t-waitPairs k+waitPairs k) (-1) k at a
  rw [Nat.sub_add_cancel age] at a
  have c := a (i.toNat/2+1) (by omega) (by omega)
  unfold cb
  by_cases e : i%2=1
  · rw [decide_eq_true e]
    rw [show i = -1 + 2 * ((i.toNat/2+1:Nat):Int) by omega]; exact c.2
  · rw [decide_eq_false e]
    rw [show i = -1 + 2 * ((i.toNat/2+1:Nat):Int) - 1 by omega]; exact c.1

theorem east_locked (h : East n f) (t k : Nat) (age : waitPairs k ≤ t)
    (i : Int) (l : 0 ≤ i) (r : i < 2*(k:Int)) : f t i = cb i := by
  unfold waitPairs at age
  rw [east_cut h t i (by omega) (by omega)]
  exact shield (fun j hj => by simp [extend,hj]) t k age i r

/-! The single-seed cut has an ordinary past with an exact retreating front. -/
def initial (i : Int) : Bool := if i < 0 then cb i else decide (i ≤ 1)

theorem seed_cut (h : East 1 f) (seed : f 0 0 = true) : extend 1 f = initial := by
  funext i
  unfold extend initial
  split
  · rfl
  · split
    · have a : i = 0 ∨ i = 1 := by omega
      rcases a with rfl|rfl
      · exact seed
      · exact h.right 0
    · symm
      apply decide_eq_false
      omega

def reverseRow (y : Plane) (r : Int) (i : Int) :=
  (back (fun j => y (r-j)) (r-i).toNat (false,false)).1

theorem reverse_ok {y : Plane} {r : Int} (h : Edge y r) :
    PreAll (reverseRow y r) y ∧ Edge (reverseRow y r) (r-1) := by
  have white (i : Int) (l : r ≤ i) : reverseRow y r i = false := by
    unfold reverseRow
    rw [show (r-i).toNat=0 by omega]; rfl
  constructor
  · intro i
    by_cases e : r < i
    · rw [h.2 _ e,white _ (by omega),white _ (by omega),white _ (by omega)]
      rfl
    unfold reverseRow
    rw [show (r-(i-1)).toNat=(r-i).toNat+1 by omega,back,
        show r-((r-i).toNat : Int)=i by omega]
    have pair : (back (fun j => y (r-j)) (r-i).toNat (false,false)).2 =
        (back (fun j => y (r-j)) (r-(i+1)).toNat (false,false)).1 := by
      by_cases a : i=r
      · subst i
        rw [show (r-r).toNat=0 by omega,show (r-(r+1)).toNat=0 by omega]; rfl
      rw [show (r-i).toNat=(r-(i+1)).toNat+1 by omega,back]
    simp [pair,rule]
  · constructor
    · unfold reverseRow
      rw [show (r-(r-1)).toNat=1 by omega, back,show r-((0:Nat):Int)=r by omega,h.1]
      rfl
    exact fun _ l => white _ (by omega)

def past : Nat → Plane
  | 0 => initial
  | k+1 => reverseRow (past k) (1-k)

theorem past_edge (k : Nat) : Edge (past k) (1-k) := by
  induction k with
  | zero =>
    refine ⟨by decide,fun i l => ?_⟩
    simp [past,initial,show ¬i<0 by omega,show ¬i≤1 by omega]
  | succ k ih =>
    rw [show 1-((k+1:Nat):Int)=1-(k:Int)-1 by omega]
    exact (reverse_ok ih).2

theorem past_step (k : Nat) : PreAll (past (k+1)) (past k) :=
  (reverse_ok (past_edge k)).1

theorem past_forward (k t : Nat) : evol (past k) (k+t) = evol initial t := by
  induction k with
  | zero => rw [Nat.zero_add,past]
  | succ k ih =>
    rw [show k+1+t=(k+t)+1 by omega,← ih]
    generalize k+t=u
    clear ih
    induction u with
    | zero => exact (funext (past_step k)).symm
    | succ u hu =>
      funext i
      change rule (evol _ (u+1) _) (evol _ (u+1) _) (evol _ (u+1) _) = rule (evol _ u _) (evol _ u _) (evol _ u _)
      rw [hu]

theorem past_lock (k : Nat) (h : 2 ≤ k) : Lock (past k) (-4*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases b : k=1
    · subst k
      have l := pre_clean_left _ _ 0 ((past_step 0).pre _) (fun i hi => by simp [past,initial,hi])
      have l' := pre_clean_left _ _ (-4) ((past_step 1).pre _) (fun j hj => l j (by omega))
      have word : ∀ j : Fin 10, past 2 (-8 + (j.val:Int)) =
          xor (cb (-8 + (j.val:Int))) (letter false j.val) := by decide +kernel
      exact ⟨false,by decide,(fun j hj => l' j (by omega)),fun j hj => word ⟨j,hj⟩⟩
    rw [show -4*((k+1:Nat):Int) = -4*(k:Int)-4 by omega]
    exact lock_pre _ _ _ ((past_step k).pre _) (ih (by omega))

def ray (x : Plane) (r d : Int) (t : Nat) := evol x t (r+t-d)
def repeats (g : Nat → Bool) (p : Nat) := ∀ t, g (t+p) = g t

theorem ray_tick (x : Plane) (r d : Int) (t : Nat) :
    ray x r (d+1) (t+1) = xor (ray x r (d+1) t) (ray x r d t || ray x r (d-1) t) := by
  unfold ray
  rw [evol]
  unfold rule
  congr 2 <;> try omega
  all_goals congr 1 <;> omega

theorem ray_period {x : Plane} {r : Int} (h : Edge x r) (d : Nat) :
    repeats (ray x r d) (2^d) ∧ repeats (ray x r (d-1)) (2^d) := by
  induction d with
  | zero =>
    constructor
    · intro t
      simp only [ray, Int.natCast_zero, Int.sub_zero, (advances h _).1]
    · intro t
      exact ((advances h _).2 _ (by omega)).trans ((advances h _).2 _ (by omega)).symm
  | succ d ih =>
    rw [Int.natCast_succ, Nat.pow_succ,Int.add_sub_cancel]
    obtain ⟨u,v⟩ := ih
    constructor
    · let a := ray x r ((d:Int)+1)
      have e : ∀ t, xor (a (t+2^d)) (a t) = xor (a (2^d)) (a 0) := by
        intro t
        induction t with
        | zero => rw [Nat.zero_add]
        | succ t ht =>
          rw [← ht,show t+1+2^d=t+2^d+1 by omega]
          unfold a
          rw [ray_tick, ray_tick x r d t, u t, v t]
          generalize (ray x r d t || ray x r (d-1) t) = f
          cases f <;> simp
      intro t
      have g := (e (t+2^d)).trans (e t).symm
      rw [show t+2^d*2=t+2^d+2^d by omega]
      exact (show ∀ a b c : Bool, xor a b = xor b c → a=c by decide) _ _ _ g
    · intro t
      rw [show t+2^d*2=t+2^d+2^d by omega,u,u]

theorem from_start {g : Nat → Bool} {p q : Nat} (h : repeats g p) (l : 0 < p)
    (a : Nat) (e : ∀ t, a ≤ t → g (t+q) = g t) : repeats g q := by
  induction a with
  | zero => exact fun t => e t (by omega)
  | succ a ih =>
    apply ih
    intro t ht
    rw [← h (t+q), show t+q+p=t+p+q by omega,e (t+p) (by omega),h]

theorem odd_collapse {g : Nat → Bool} {p : Nat} (e : repeats g p) (odd : p%2=1)
    (d : Nat) (h : repeats g (2^d)) : repeats g 1 := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    rw [Nat.pow_succ] at h
    have a (m : Nat) : repeats g (m*p) := by
      induction m with
      | zero => simp [repeats]
      | succ m hm =>
        intro t
        rw [Nat.succ_mul,← Nat.add_assoc,e,hm t]
    have b : ∀ m t, g (t+2^d*2*m)=g t := by
      intro m t
      induction m with
      | zero => simp
      | succ m hm => rw [Nat.mul_succ,← Nat.add_assoc,h,hm]
    intro t
    have hp : 2^d*p=2^d*2*(p/2)+2^d := by
      rw [Nat.mul_assoc,← Nat.mul_succ,show (2*(p/2)).succ=p by omega]
    have z := a (2^d) t
    rw [hp,show t+(2^d*2*(p/2)+2^d)=t+2^d+2^d*2*(p/2) by omega,b] at z
    exact z


/-- The early interval extends to the left of the ring as well as into
    its already settled prefix. -/
theorem clean_interval (v m : Nat) (slack : m=0 ∨ 82*m+75 ≤ 13*v)
    (i : Nat) (hi : i < v+2*m) :
    evol initial i ((i:Int)-v) = cb (i-v) := by
  have h : ∀ a, a < 0 → initial a = cb a := fun a ha => by simp [initial,ha]
  by_cases b : i < v
  · exact cb_left h _ _ (by omega)
  apply shield h i ((i-v)/2+1)
  · unfold waitPairs; omega
  · omega

theorem past_mark (k v : Nat) (hk : 2 ≤ k) (d : v=3*k ∨ v+1=3*k) :
    past k (-(k:Int)-v) = !cb (-(k:Int)-v) := by
  obtain ⟨a,_,_,z⟩ := past_lock k hk
  rcases d with h|h
  · have e := z 0 (by omega)
    rw [show -(k:Int)-v= -4*(k:Int)+((0:Nat):Int) by omega,e]
    simp [letter]
  · have e := z 1 (by omega)
    rw [show -(k:Int)-v= -4*(k:Int)+((1:Nat):Int) by omega,e]
    simp [letter]

/-- A period measured only after depth v has appeared in the growing
    ring must also repeat the defect at time -k. -/
theorem wheel_lower (h : East 1 f) (seed : f 0 0 = true)
    (k v m p a : Nat) (hk : 2 ≤ k) (d : v=3*k ∨ v+1=3*k)
    (slack : m=0 ∨ 82*m+75 ≤ 13*v) (hp : 0 < p)
    (e : ∀ t : Nat, a ≤ t → v ≤ t →
      f (t+p) ((t:Int)+p-v) = f t ((t:Int)-v)) :
    p%2=0 ∧ k+v+2*m ≤ p := by
  let g := ray (past k) (1-k) ((v+1:Nat):Int)
  have u (t : Nat) : g (k+t) = evol initial t ((t:Int)-v) := by
    unfold g ray
    rw [past_forward, show 1-(k:Int)+((k+t:Nat):Int)-((v+1:Nat):Int)=(t:Int)-v by omega]
  have c : repeats g (2^(v+1)) := (ray_period (past_edge k) (v+1)).1
  have b : repeats g p := by
    apply from_start c (by exact Nat.two_pow_pos _) (k+a+v)
    intro t ht
    have z := e (t-k) (by omega) (by omega)
    rw [east_cut h _ _ (by omega) (by omega), east_cut h _ _ (by omega) (by omega),
        seed_cut h seed] at z
    rw [show t+p=k+(t-k+p) by omega,u,show t=k+(t-k) by omega,u]
    simpa only [Int.natCast_add,show k+(t-k)-k=t-k by omega] using z
  have clear (t : Nat) (ht : t < v+2*m) : g (k+t) = cb ((t:Int)-v) :=
    (u t).trans (clean_interval v m slack t ht)
  have even : p%2=0 := by
    apply Classical.byContradiction
    intro odd
    have z := odd_collapse b (by omega) (v+1) c k
    rw [clear 1 (by omega),show k=k+0 from rfl] at z
    have e0 := clear 0 (by omega)
    unfold cb at e0 z
    simp at e0 z
    rw [e0] at z
    simp at z
    omega
  refine ⟨even,?_⟩
  apply Classical.byContradiction
  intro lt
  have later : ∃ t, k ≤ t ∧ t < k+v+2*m ∧ g t = g 0 ∧ t%2=0 := by
    have mid : ∀ i, i < k → ∃ t, i < t ∧ t ≤ i+p ∧ g t = g 0 ∧ t%2=0 := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨p,by omega,by omega,by simpa using b 0,even⟩
      | succ i ih =>
        intro hi
        obtain ⟨t,l,r,val,par⟩ := ih (by omega)
        by_cases m : i+1<t
        · exact ⟨t,m,by omega,val,par⟩
        · exact ⟨t+p,by omega,by omega,(b t).trans val,by omega⟩
    by_cases z : p < k
    · obtain ⟨t,l,r,val,par⟩ := mid (k-1) (by omega)
      exact ⟨t,by omega,by omega,val,par⟩
    exact ⟨p,by omega,by omega,by simpa using b 0,even⟩
  obtain ⟨t,l,r,val,par⟩ := later
  have z : g 0 = !cb (-(k:Int)-v) := by
    unfold g ray
    rw [show 1-(k:Int)+((0:Nat):Int)-((v+1:Nat):Int)= -(k:Int)-v by omega]
    exact past_mark k v hk d
  have w := clear (t-k) (by omega)
  have same : cb (((t-k:Nat):Int)-v) = cb (-(k:Int)-v) := by
    unfold cb
    simp only [decide_eq_decide]
    omega
  rw [show k+(t-k)=t by omega,val,z,same] at w
  revert w
  cases cb (-(k:Int)-v) <;> decide


/-- A constant tip would have to close the square at one, requiring
    both the first and second lanes to be black. -/
theorem no_constant (h : West n s) (t : Nat) :
    ¬ (∀ i, t ≤ i → tip s i = tip s t) := by
  intro a
  have e := square_window h t 1 (fun i l _ =>
    (a (i+1) (by omega)).trans (a i l).symm)
  rw [(lanes_start h t).2, lane_two h t] at e
  exact Bool.false_ne_true (e.2.trans e.1)

/-- Equality after adding a whole number of 01 pairs on the left,
    even just at one tick, would yield a uniform bound on all clocks. -/
theorem no_padded_return (h : East 1 f) (seed : f 0 0 = true)
    (t p : Nat) (hp : 0 < p) (even : p%2=0)
    (pad : ∀ i : Int, 0 ≤ i → i < (p:Int) → f (t+p) i = cb i)
    (copy : ∀ i : Int, 0 ≤ i → i ≤ (t:Int) → f (t+p) (i+p) = f t i) :
    False := by
  let x := extend 1 f
  have left (u : Nat) (i : Int) (l : i < 0) : evol x u i = cb i :=
    cb_left (fun j hj => by simp [x,extend,hj]) u i l
  have edge (u : Nat) : Edge (evol x u) (1+(u:Int)) := advances (extended_edge h) u
  have same (i : Int) : evol x (t+p) (i+p) = evol x t i := by
    by_cases l : i < 0
    · rw [left t i l]
      have eq : cb (i+p) = cb i := by
        unfold cb
        simp only [decide_eq_decide]
        omega
      rw [← eq]
      by_cases z : i+(p:Int) < 0
      · exact left (t+p) _ z
      exact (east_cut h (t+p) _ (by omega) (by omega)).symm.trans (pad _ (by omega) (by omega))
    by_cases r : i ≤ (t:Int)
    · exact (east_cut h (t+p) _ (by omega) (by omega)).symm.trans
        ((copy i (by omega) r).trans (east_cut h t _ (by omega) (by omega)))
    by_cases atEdge : i = 1+(t:Int)
    · rw [atEdge, show 1+(t:Int)+p=1+((t+p:Nat):Int) by omega,(edge _).1,(edge _).1]
    rw [(edge (t+p)).2 _ (by omega),(edge t).2 _ (by omega)]
  have stays (u : Nat) (i : Int) : evol x (t+p+u) (i+p) = evol x (t+u) i := by
    induction u generalizing i with
    | zero => exact same i
    | succ u ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc t u 1, evol, evol,
        show i+p-1=i-1+p by omega, show i+p+1=i+1+p by omega, ih, ih, ih]
  have low := wheel_lower h seed (p+2) (3*(p+2)) 0 p t
    (by omega) (.inl rfl) (.inl rfl) hp
    (fun a ha va => by
      rw [east_cut h _ _ (by omega) (by omega),east_cut h _ _ (by omega) (by omega)]
      have z := stays (a-t) ((a:Int)-((3*(p+2):Nat):Int))
      rw [show t+p+(a-t)=a+p by omega, show t+(a-t)=a by omega] at z
      rw [show (a:Int)+p-((3*(p+2):Nat):Int)=a-((3*(p+2):Nat):Int)+p by omega]
      exact z)
  omega

/-! Neither colour can freeze at *any* stationary column of the west process. -/

theorem no_four (h : West n s) (t : Nat) :
    ¬ (∀ i, t ≤ i → tip s (i+4) = tip s i) := by
  intro per
  apply no_eventual_antiperiod h t 1 (by decide)
  intro u hu
  have e := (square_window h u 4 (fun i l _ => per i (by omega))).1
  rw [lane_step s n 2, lane_two h, lane_two h, lane_three h] at e
  revert e
  cases tip s (u+1) <;> cases tip s u <;> decide

open Rule30BlackRuns (stepRow runBlack nine_black_core)

/-- Rightward list from position j to j−l+1, with 1 on the right rim. -/
def strip (s : History) (t j : Nat) : Nat → List Bool
  | 0 => []
  | l+1 => s t j :: strip s t (j-1) l

theorem strip_length (s : History) (t j l : Nat) : (strip s t j l).length = l := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih => simp [strip,ih]

theorem short_step (h : West n s) (t j l : Nat) (left : j+1 ≤ n+t) (len : l ≤ j) :
    stepRow (s t (j+1)) (strip s t j (l+1)) = strip s (t+1) j l := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih =>
    cases j with
    | zero => omega
    | succ j =>
      have e := ih j (by omega) (by omega)
      rw [strip] at e
      rw [strip,strip,stepRow,strip,h.step _ _ (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_one_sub_one]
      rw [e]

theorem stay_black (h : West n s) (t j r : Nat) (left : j+1 ≤ n+t)
    (len : r+1 ≤ j) (black : ∀ i, t ≤ i → s i (j+1) = true) :
    runBlack r (strip s t j (2+r)) = strip s (t+r) j 2 := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    have e := short_step h t j (2+r) left (by omega)
    rw [black t (by omega)] at e
    rw [show 2+(r+1)=2+r+1 by omega, runBlack, e, ih (t+1) (by omega) (by omega)
      (fun i li => black i (by omega)), show t+1+r=t+(r+1) by omega]

def box : Nat → List Bool → List Bool
  | 0, x => x
  | r+1, x => box r (stepRow true (x ++ [true]))

theorem whole_step (h : West n s) (t j : Nat) (left : j+1 ≤ n+t) :
    stepRow (s t (j+1)) (strip s t j (j+1) ++ [true]) = strip s (t+1) j (j+1) := by
  induction j with
  | zero =>
    have z := h.step t 0 (by omega)
    simp [strip, stepRow,z]
  | succ j ih =>
    have e := ih (by omega)
    rw [strip,List.cons_append] at e
    rw [strip,strip,List.cons_append,List.cons_append,stepRow,strip,h.step _ _ (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_one_sub_one]
    rw [e]

theorem box_ok (h : West n s) (t j r : Nat) (left : j+1 ≤ n+t)
    (black : ∀ i, t ≤ i → s i (j+1) = true) :
    box r (strip s t j (j+1)) = strip s (t+r) j (j+1) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    have e := whole_step h t j left
    rw [black t (by omega)] at e
    rw [box, e, ih (t+1) (by omega) (fun i li => black i (by omega)),
      show t+1+r=t+(r+1) by omega]

theorem tip_eq {s : History} (a b j : Nat)
    (h : strip s a j (j+1) = strip s b j (j+1)) : tip s a = tip s b := by
  induction j with
  | zero => exact (List.cons.inj h).1
  | succ j ih => exact ih (List.cons.inj h).2

set_option maxHeartbeats 4000000 in
theorem boxes : ∀ i : Fin 4, ∀ x ∈ allLists (i.val+1), box 11 x = box 7 x := by
  decide +kernel

def inner : List Bool → Bool
  | _ :: b :: _ => b
  | _ => false

set_option maxHeartbeats 4000000 in
theorem short_shield : ∀ i : Fin 6, ∀ x ∈ allLists (i.val+5), inner (box 9 x) = true := by
  decide +kernel

theorem west_unfrozen (h : West n s) (j t : Nat) (c : Bool) :
    ¬ (∀ i, t ≤ i → s i j = c) := by
  induction j using Nat.strongRecOn generalizing t c with
  | ind j ih =>
    intro const
    cases j with
    | zero => exact no_constant h t (fun i l => (const i l).trans (const t (by omega)).symm)
    | succ j =>
      let a := t+j+1
      have eq (i : Nat) (hi : a ≤ i) : s i (j+1) = c := const i (by omega)
      cases c with
      | false =>
        by_cases b : ∃ i, a ≤ i ∧ s i j = true
        · obtain ⟨i,l,v⟩ := b
          apply ih j (by omega) i true
          intro u r
          suffices v' : ∀ d : Nat, s (i+d) j = true by
            simpa [show i+(u-i)=u by omega] using v' (u-i)
          intro d
          induction d with
          | zero => exact v
          | succ d w =>
            rw [← Nat.add_assoc, h.step (i+d) j (by omega), eq _ (by omega), w]
            rfl
        apply ih j (by omega) a false
        intro i hi
        cases e : s i j with
        | false => rfl
        | true => exact False.elim (b ⟨i,hi,e⟩)
      | true =>
        by_cases bj : j < 4
        · apply no_four h (a+7)
          intro i li
          have mem := mem_allLists (strip s (i-7) j (j+1))
          rw [strip_length] at mem
          have e := boxes ⟨j,bj⟩ _ mem
          rw [box_ok h _ _ _ (by omega) (fun x l => eq x (by omega)),
              box_ok h _ _ _ (by omega) (fun x l => eq x (by omega)),
              show i-7+11=i+4 by omega,show i-7+7=i by omega] at e
          exact tip_eq _ _ _ e
        apply ih (j-1) (by omega) (a+9) true
        intro i li
        by_cases small : j < 10
        · have mem := mem_allLists (strip s (i-9) j (j+1))
          rw [strip_length] at mem
          have z := short_shield ⟨j-4,by omega⟩
          change ∀ x ∈ allLists (j-4+5), inner (box 9 x) = true at z
          rw [show j-4+5=j+1 by omega] at z
          have e := z _ mem
          rw [box_ok h _ _ _ (by omega) (fun x l => eq x (by omega)),
              show i-9+9=i by omega] at e
          cases j with
          | zero => omega
          | succ j => exact e
        have mem := mem_allLists (strip s (i-9) j (2+9))
        rw [strip_length] at mem
        have e := stay_black h (i-9) j 9 (by omega) (by omega) (fun x l => eq x (by omega))
        rw [nine_black_core _ mem,show i-9+9=i by omega,strip,strip] at e
        exact (List.cons.inj (List.cons.inj e).2).1.symm

end Ruliology.CellularAutomata.Rule30GrowingRing
