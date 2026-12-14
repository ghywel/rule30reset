import Pins

/-!
Links between unknown cells of Rule 30. White interiors let us combine
midpoint observations into one parity equation, even when the heights
vary. A physical row exists for every assignment satisfying the equation.
-/

namespace PhaseTwo.Links
open PhaseTwo.Pins

/-- At any height h one free bit b between endpoints 0 and 1
produces opposite colours at h and 3h, in either order. -/
theorem opposite (h : Nat) (pos : 0 < h) (b : Bool) (x : Row)
    (start : x 0 = false) (middle : x (2*h) = b) (finish : x (4*h) = true)
    (white : ∀ i : Int, 0 < i → i < 4*h → i ≠ 2*h → x i = false) :
    X x h h = b ∧ X x h (3*h) = !b := by
  have left := white_gap (a:=0) (x:=x) h pos (fun i hi hj => white i hi (by omega) (by omega))
  have right := white_gap (a:=2*h) (x:=x) h pos
    (fun i hi hj => white i (by omega) (by omega) (by omega))
  rw [Int.zero_add,Int.zero_add,start,middle,Bool.false_xor] at left
  rw [show 2*(h:Int)+h=3*h by omega,show 2*(h:Int)+2*h=4*h by omega,
      middle,finish,Bool.xor_true] at right
  exact ⟨left,right⟩

/-- No extra constraints on the middle bit are needed. -/
def pair (h : Nat) (b : Bool) : Row := fun i =>
  if i=4*h then true else if i=2*h then b else false

theorem pair_image (h : Nat) (pos : 0 < h) (b : Bool) :
    X (pair h b) h h = b ∧ X (pair h b) h (3*h) = !b := by
  apply opposite h pos b
  · unfold pair
    repeat' split
    all_goals first | rfl | omega
  · simp [pair,show 2*(h:Int) ≠ 4*h by omega]
  · simp [pair]
  · intro i lo hi ne
    simp [pair,ne,show i ≠ 4*h by omega]

abbrev Heights := Nat → Nat
abbrev Bits := Nat → Bool

/-- Consecutive endpoint sites differ by twice the requested height. -/
def site (height : Heights) : Nat → Int
  | 0 => 0
  | i+1 => site height i + 2*height i

def midpoint (height : Heights) (x : Row) (i : Nat) : Bool :=
  X x (height i) (site height i + height i)

/-- A chain of n gaps, numbered 0 to n−1. The n+1 endpoints are free. -/
def Gaps (height : Heights) (n : Nat) (x : Row) : Prop :=
  ∀ i, i < n → ∀ k, site height i < k → k < site height (i+1) → x k = false

def Reads (height : Heights) (n : Nat) (x : Row) (p : Bits) : Prop :=
  ∀ i, i < n → midpoint height x i = p i

def parity (p : Bits) : Nat → Bool
  | 0 => false
  | i+1 => xor (parity p i) (p i)

variable {height : Heights} {p : Bits} {x : Row} {n : Nat}

theorem link (pos : ∀ i, 0 < height i) (gaps : Gaps height n x) {i : Nat} (hi : i < n) :
    midpoint height x i = xor (x (site height i)) (x (site height (i+1))) :=
  white_gap (height i) (pos i) (gaps i hi)

/-- A known first endpoint gives every other endpoint by prefix XOR. -/
theorem recover (pos : ∀ i, 0 < height i) (gaps : Gaps height n x)
    (obs : Reads height n x p) (i : Nat) (hi : i ≤ n) :
    x (site height i) = xor (x 0) (parity p i) := by
  induction i with
  | zero => simp [site,parity]
  | succ i ih =>
    rw [parity,← obs i hi,link pos gaps hi,ih (by omega)]
    cases x 0 <;> cases parity p i <;> cases x (site height (i+1)) <;> rfl

/-- A known endpoint anywhere in the chain suffices. Even without one,
the right-hand parity tells whether the two endpoints must disagree. -/
theorem relative (pos : ∀ i, 0 < height i) (gaps : Gaps height n x)
    (obs : Reads height n x p) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    xor (x (site height i)) (x (site height j)) = xor (parity p i) (parity p j) := by
  rw [recover pos gaps obs i hi,recover pos gaps obs j hj]
  cases x 0 <;> cases parity p i <;> cases parity p j <;> rfl

private theorem increasing (pos : ∀ i, 0 < height i) {i j : Nat} (lt : i < j) :
    site height i < site height j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [site]
    have h := pos j
    by_cases eq : i=j
    · subst i; omega
    have := ih (by omega)
    omega

/-- Place the reconstructed endpoints on a white background. -/
noncomputable def place (height : Heights) (n : Nat) (p : Bits) (b : Bool) : Row := by
  classical
  exact fun k => decide (∃ i, i ≤ n ∧ site height i = k ∧ xor b (parity p i) = true)

private theorem placed (pos : ∀ i, 0 < height i) (n : Nat) (p : Bits) (b : Bool)
    (i : Nat) (hi : i ≤ n) :
    place height n p b (site height i) = xor b (parity p i) := by
  unfold place
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j,_,eq,h⟩
    have same : j=i := by
      rcases Nat.lt_trichotomy j i with lt | e | gt
      · have := increasing pos lt
        omega
      · exact e
      · have := increasing pos gt
        omega
    rwa [← same]
  · exact fun h => ⟨i,hi,rfl,h⟩

private theorem blanks (pos : ∀ i, 0 < height i) (n : Nat) (p : Bits) (b : Bool) :
    Gaps height n (place height n p b) := by
  intro i _ k lo hi
  unfold place
  apply decide_eq_false
  rintro ⟨j,_,eq,_⟩
  rcases Nat.lt_trichotomy j i with lt | e | gt
  · have := increasing pos lt
    omega
  · subst j; omega
  by_cases same : j=i+1
  · subst j; omega
  have := increasing pos (show i+1 < j by omega)
  omega

/-- Every initial colour and every proposed midpoint pattern occur,
with all sites away from the chosen endpoints white. -/
theorem realize (pos : ∀ i, 0 < height i) (n : Nat) (p : Bits) (b : Bool) :
    ∃ x : Row, Gaps height n x ∧ Reads height n x p ∧ x 0 = b ∧
      (∀ k, (∀ i, i ≤ n → site height i ≠ k) → x k = false) := by
  have gaps := blanks pos n p b
  refine ⟨place height n p b,gaps,?_,?_,?_⟩
  · intro i hi
    rw [link pos gaps hi,placed pos _ _ _ i (by omega),placed pos _ _ _ (i+1) hi,parity]
    cases b <;> cases parity p i <;> cases p i <;> rfl
  · simpa [site,parity] using placed pos n p b 0 (by omega)
  · intro k outside
    unfold place
    apply decide_eq_false
    rintro ⟨i,hi,h,_⟩
    exact outside i hi h

/-- Exactly one global parity constraint survives when the two extreme
endpoint colours have been fixed. -/
theorem possible (pos : ∀ i, 0 < height i) (n : Nat) (p : Bits) (b c : Bool) :
    (∃ x : Row, Gaps height n x ∧ Reads height n x p ∧ x 0 = b ∧ x (site height n) = c)
      ↔ parity p n = xor b c := by
  constructor
  · rintro ⟨x,gaps,obs,start,finish⟩
    rw [← start,← finish,recover pos gaps obs n (by omega)]
    cases x 0 <;> cases parity p n <;> rfl
  · intro h
    obtain ⟨x,gaps,obs,start,_⟩ := realize pos n p b
    refine ⟨x,gaps,obs,start,?_⟩
    rw [recover pos gaps obs n (by omega),start,h]
    cases b <;> cases c <;> rfl

/-- Both colours really are possible at each single endpoint, even
after fixing every midpoint in an arbitrarily long chain. -/
theorem either_endpoint (pos : ∀ i, 0 < height i) (p : Bits) {k : Nat}
    (hk : k ≤ n) (b : Bool) :
    ∃ x : Row, Gaps height n x ∧ Reads height n x p ∧ x (site height k) = b := by
  obtain ⟨x,gaps,obs,start,_⟩ := realize pos n p (xor b (parity p k))
  refine ⟨x,gaps,obs,?_⟩
  rw [recover pos gaps obs k hk,start]
  cases b <;> cases parity p k <;> rfl

def replace (p : Bits) (k : Nat) (y : Bool) : Bits :=
  fun j => if j=k then y else p j

private theorem replace_parity (p : Bits) (k n : Nat) (y : Bool) :
    parity (replace p k y) n =
      if k<n then xor (xor (parity p n) (p k)) y else parity p n := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,ih,parity,replace]
    rcases Nat.lt_trichotomy k n with lt | eq | gt
    · rw [ite_eq_left lt,ite_eq_right (by omega : n ≠ k),ite_eq_left (by omega : k<n+1)]
      cases parity p n <;> cases p k <;> cases p n <;> cases y <;> rfl
    · subst k
      simp only [Nat.lt_irrefl,ite_false,ite_true,Nat.lt_succ_self]
      cases parity p n <;> cases p n <;> cases y <;> rfl
    · rw [ite_eq_right (by omega : ¬k<n),ite_eq_right (by omega : n ≠ k),
          ite_eq_right (by omega : ¬k<n+1)]

/-- Prescribe both ends and every midpoint except k. A unique value of
that missing bit completes the readings to a physical chain. The formula
works with either placeholder p k, which cancels in the XOR. -/
theorem missing (pos : ∀ i, 0 < height i) (p : Bits) (b c : Bool)
    {k : Nat} (hk : k < n) (y : Bool) :
    (∃ x : Row, Gaps height n x ∧ Reads height n x (replace p k y) ∧
      x 0 = b ∧ x (site height n) = c) ↔
    y = xor (xor (parity p n) (p k)) (xor b c) := by
  rw [possible pos,replace_parity,ite_eq_left hk]
  cases xor (parity p n) (p k) <;> cases xor b c <;> cases y <;> decide

/-- White margins of 2h move both endpoint readings to the same future
row as the midpoints. All n+2 observed colours then have exactly one
constraint, for every n and every h>0, with arbitrary farther exterior. -/
theorem one_row (h : Nat) (pos : 0 < h) (n : Nat) (p : Bits) (b c : Bool) :
    let H : Heights := fun _ => h
    (∃ x : Row, Gaps H n x ∧ Reads H n x p ∧
      (∀ k, -2*(h:Int) ≤ k → k < 0 → x k = false) ∧
      (∀ k, site H n < k → k ≤ site H n + 2*h → x k = false) ∧
      X x h (-(h:Int)) = b ∧ X x h (site H n+h) = c)
    ↔ parity p n = xor b c := by
  let H : Heights := fun _ => h
  have live : ∀ i, 0 < H i := fun _ => pos
  have margins (x : Row)
      (west : ∀ k, -2*(h:Int) ≤ k → k < 0 → x k = false)
      (east : ∀ k, site H n < k → k ≤ site H n + 2*h → x k = false) :
      X x h (-(h:Int)) = x 0 ∧ X x h (site H n+h) = x (site H n) := by
    have left := white_gap (x:=x) (a:= -2*h) h pos (fun i lo hi => west i (by omega) (by omega))
    have right := white_gap (x:=x) (a:=site H n) h pos (fun i lo hi => east i lo (by omega))
    rw [show -2*(h:Int)+h= -h by omega,show -2*(h:Int)+2*h=0 by omega,
        west _ (by omega) (by omega),Bool.false_xor] at left
    rw [east (site H n + 2*h) (by omega) (by omega),Bool.xor_false] at right
    exact ⟨left,right⟩
  constructor
  · rintro ⟨x,gaps,obs,west,east,left,right⟩
    obtain ⟨L,R⟩ := margins x west east
    exact (possible live n p b c).mp ⟨x,gaps,obs,L.symm.trans left,R.symm.trans right⟩
  · intro eq
    obtain ⟨x,gaps,obs,start,quiet⟩ := realize live n p b
    have west (k : Int) (_ : -2*(h:Int) ≤ k) (hk : k<0) : x k = false := by
      apply quiet
      intro i _
      by_cases e : i=0
      · subst i; rw [site]; omega
      have less := increasing live (by omega : 0<i)
      rw [site] at less
      omega
    have east (k : Int) (hk : site H n<k) (_ : k ≤ site H n + 2*h) : x k = false := by
      apply quiet
      intro i hi
      by_cases e : i=n
      · subst i; omega
      have less := increasing live (by omega : i<n)
      omega
    obtain ⟨L,R⟩ := margins x west east
    refine ⟨x,gaps,obs,west,east,L.trans start,R.trans ?_⟩
    rw [recover live gaps obs n (by omega),start,eq]
    cases b <;> cases c <;> rfl

end PhaseTwo.Links
