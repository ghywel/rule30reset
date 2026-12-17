import Stripe

/-!
# Lifting a western word which forces a later centre

Digits run from site −1 westward. The starting pin and entire east are free.
The length-eight identity was already recorded in placego L1143 (GC2026–2028)
as a consequence of Rule30ZeroBoundary.col1_five_check, the absorbing 01
pair and left permutivity. Here it is checked on a finite cone. The lift
takes a word of any positive length back through either pin input.
-/

namespace SplitForecast.WesternLift

def Has (x : Film) (w : Row) (d : Nat) :=
  ∀ j : Nat, j < d → x 0 (-1-(j:Int)) = w j

def Forces (w : Row) (d : Nat) (b : Bool) :=
  ∀ x : Film, Rule x → Has x w d → x d 0 = b

/-- 0101010b starting at −1, with the last digit repeated as unused padding. -/
def base (b : Bool) (i : Nat) : Bool := if i < 7 then decide (i%2=1) else b

private def slice (x : Film) (t : Nat) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x t i :: slice x t (i+1) n

private def tick : List Bool → List Bool
  | a :: b :: c :: xs => (a ^^ (b || c)) :: tick (b :: c :: xs)
  | _ => []

private def cone : Nat → List Bool → List Bool
  | 0, v => v
  | n+1, v => cone n (tick v)

private theorem narrow (x : Film) (hx : Rule x) (t n : Nat) (i : Int) :
    tick (slice x t i (n+2)) = slice x (t+1) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (x t i ^^ (x t (i+1) || x t (i+1+1))) :: tick (slice x t (i+1) (n+2))
      = x (t+1) (i+1) :: slice x (t+1) (i+1+1) n
    rw [ih,hx,show i+1-1=i by omega]

private theorem tip (x : Film) (hx : Rule x) (n t : Nat) (i : Int) :
    cone n (slice x t i (2*n+1)) = [x (t+n) (i+n)] := by
  induction n generalizing i t with
  | zero => simp [slice,cone]
  | succ n ih =>
    rw [cone,show 2*(n+1)+1=2*n+1+2 by omega,narrow x hx t (2*n+1) i,ih,
        show t+1+n=t+(n+1) by omega,show i+1+(n:Int)=i+↑(n+1) by omega]

private theorem returned :
    ∀ b p a c d e f g h i : Bool,
      cone 8 [b,false,true,false,true,false,true,false,p,a,c,d,e,f,g,h,i] = [b] := by
  decide +kernel

theorem eight (b : Bool) : Forces (base b) 8 b := by
  intro x hx w
  have h := tip x hx 8 0 (-8)
  have p := returned b (x 0 0) (x 0 1) (x 0 2) (x 0 3) (x 0 4)
    (x 0 5) (x 0 6) (x 0 7) (x 0 8)
  change cone 8 [x 0 (-8), x 0 (-7), x 0 (-6), x 0 (-5), x 0 (-4), x 0 (-3),
    x 0 (-2), x 0 (-1), x 0 0, x 0 1, x 0 2, x 0 3, x 0 4, x 0 5, x 0 6, x 0 7, x 0 8]
      = [x 8 0] at h
  have w0 : x 0 (-1) = false := w 0 (by decide)
  have w1 : x 0 (-2) = true := w 1 (by decide)
  have w2 : x 0 (-3) = false := w 2 (by decide)
  have w3 : x 0 (-4) = true := w 3 (by decide)
  have w4 : x 0 (-5) = false := w 4 (by decide)
  have w5 : x 0 (-6) = true := w 5 (by decide)
  have w6 : x 0 (-7) = false := w 6 (by decide)
  have w7 : x 0 (-8) = b := w 7 (by decide)
  rw [w0,w1,w2,w3,w4,w5,w6,w7,p] at h
  exact (List.cons.inj h).1.symm

/-- Start with a black cell blocking the pin. Solve for each next western parent. -/
def lift (w : Row) : Row
  | 0 => true
  | 1 => !w 0
  | j+2 => w (j+1) ^^ (lift w (j+1) || lift w j)

theorem drive_lift (w : Row) (c : Bool) : Stripe.drive c (lift w) = w := by
  funext j
  cases j with
  | zero => simp [Stripe.drive,lift]
  | succ j =>
    rw [Stripe.drive, lift]
    simp

variable {d : Nat} {w y : Row} {b : Bool}

/-- The lift is unique among predecessors whose western update gives w
for both possible values of the starting pin. -/
theorem unique_lift (hd : 0 < d)
    (h : ∀ c, ∀ j < d, Stripe.drive c y j = w j) :
    ∀ j < d+1, y j = lift w j := by
  have f := h false 0 hd
  have t := h true 0 hd
  simp only [Stripe.drive] at f t
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    match j with
    | 0 => rw [lift]; grind
    | 1 => rw [lift,←t]; simp
    | k+2 =>
      have q := h true (k+1) (by omega)
      rw [Stripe.drive, ih k (by omega) (by omega), ih (k+1) (by omega) (by omega)] at q
      rw [lift,←q]
      simp

/-- Requiring the lifted word on one row is exactly equivalent to seeing
a black cell at site −1 and the original word one tick later. -/
theorem step_iff {x : Film} (hx : Rule x) :
    Has x (lift w) (d+1) ↔ x 0 (-1) = true ∧ Has (fun t => x (t+1)) w d := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    change x 1 (-1-(j:Int)) = w j
    rw [hx 0, show -1-(j:Int)-1 = -1-↑(j+1) by omega,h (j+1) (by omega),h j (by omega)]
    cases j with
    | zero => simp [lift]
    | succ j =>
      rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,h j (by omega),lift]
      simp
  · rintro ⟨a,h⟩
    cases d with
    | zero =>
      intro j hj
      rw [show j=0 by omega]
      exact a
    | succ d =>
      apply unique_lift (y:=fun j => x 0 (-1-(j:Int))) (by omega)
      intro c j hj
      have t : x 1 (-1-(j:Int)) = w j := h j hj
      rw [← t,hx 0, show -1-(j:Int)-1 = -1-↑(j+1) by omega]
      cases j with
      | zero => simp [Stripe.drive,a]
      | succ j => rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega]; rfl

theorem lift_forces (p : Forces w d b) : Forces (lift w) (d+1) b := by
  intro x hx h
  let z : Film := fun t => x (t+1)
  have hz : Rule z := by intro t i; exact hx (t+1) i
  exact p z hz ((step_iff hx).mp h).2

def iter (w : Row) : Nat → Row
  | 0 => w
  | n+1 => lift (iter w n)

/-- Each additional western cell delays the forced reading by one. -/
theorem tower (p : Forces w d b) (n : Nat) : Forces (iter w n) (d+n) b := by
  induction n with
  | zero => exact p
  | succ n ih => exact lift_forces ih

theorem family (b : Bool) (n : Nat) : Forces (iter (base b) n) (8+n) b :=
  tower (eight b) n

def Split (w y : Row) (d : Nat) :=
  (∀ j < d, w j = y j) ∧ w d ≠ y d

theorem lift_split (p : Split w y d) : Split (lift w) (lift y) (d+1) := by
  have same : ∀ j < d+1, lift w j = lift y j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      match j with
      | 0 => rfl
      | 1 => rw [lift,lift,p.1 0 (by omega)]
      | k+2 => rw [lift,lift,p.1 (k+1) (by omega),ih k (by omega) (by omega),
                     ih (k+1) (by omega) (by omega)]
  refine ⟨same,?_⟩
  cases d with
  | zero =>
    simp [lift,p.2]
  | succ d =>
    rw [lift,lift,same d (by omega),same (d+1) (by omega)]
    simpa using p.2

/-- At every depth ≥8 the two forcing words have a common near part.
Changing the outermost digit alone reverses the specified reading. -/
theorem family_split (n : Nat) :
    Split (iter (base false) n) (iter (base true) n) (7+n) := by
  induction n with
  | zero =>
    refine ⟨fun j hj => ?_,by decide⟩
    simp [iter,base,show j < 7 by omega]
  | succ n ih => exact lift_split ih

/-- Longer lifts require longer black intervals at the *named* neighbour.
The remaining test is the original word at the end of that interval. -/
theorem occurrence_iff {x : Film} (hx : Rule x) (n : Nat) :
    Has x (iter w n) (d+n) ↔
      (∀ t < n, x t (-1) = true) ∧ Has (fun t => x (t+n)) w d := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    have hy : Rule (fun t => x (t+1)) := by intro t i; exact hx (t+1) i
    rw [iter,show d+n.succ=d+n+1 by omega,step_iff hx,ih hy]
    constructor
    · rintro ⟨a,h,w'⟩
      refine ⟨?_,w'⟩
      intro t ht
      cases t with
      | zero => exact a
      | succ t => exact h t (by omega)
    · rintro ⟨h,w'⟩
      exact ⟨h 0 (by omega),fun t ht => h (t+1) (by omega),w'⟩

end SplitForecast.WesternLift
