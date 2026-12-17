import Init

/-!
# The western row at the first change of the centre

Positions increase eastward, the centre has coordinate zero, and time starts on
the given row. The theorem concerns any first change time r. It requires only
the nearest black east if visible through distance r, and only on a white start.
The right-edge clock is stated at all bit positions, without a period bound.
-/

namespace SplitForecast

abbrev Film := Nat → Int → Bool
abbrev Row := Nat → Bool

def Rule (x : Film) : Prop :=
  ∀ t i, x (t+1) i = (x t (i-1) ^^ (x t i || x t (i+1)))

def Run (x : Film) (c : Bool) (r : Nat) : Prop :=
  (∀ t < r, x t 0 = c) ∧ x r 0 = !c

/-- D may be any number above r if no eastern black is in range. -/
def East (x : Film) (c : Bool) (r D : Nat) : Prop :=
  c = false → ∀ j : Nat, 0 < j → j ≤ r → j ≤ D → x 0 (j : Int) = decide (j = D)

variable {x : Film} {c : Bool} {r D : Nat}

theorem east_one (hx : Rule x) (hc : ∀ t < r, x t 0 = false) (he : East x false r D)
    (hd : 0 < D) : ∀ t < r, x t 1 = decide (D ≤ t+1) := by
  have advance : ∀ t i : Nat, 0 < i → t+i ≤ r → t+i ≤ D →
      x t (i : Int) = decide (t+i = D) := by
    intro t
    induction t with
    | zero =>
      intro i hi hr hD
      simp only [Nat.zero_add] at *
      exact he rfl i hi hr hD
    | succ t ih =>
      intro i hi hr hD
      have west : x t ((i : Int)-1) = false := by
        by_cases a : i = 1
        · subst i
          exact hc t (by omega)
        rw [show (i : Int)-1 = ((i-1 : Nat) : Int) by omega,
            ih (i-1) (by omega) (by omega) (by omega), decide_eq_false (by omega)]
      rw [hx, west, ih i hi (by omega) (by omega), decide_eq_false (by omega),
          show (i : Int)+1 = ((i+1 : Nat) : Int) by omega,
          ih (i+1) (by omega) (by omega) (by omega),
          show t+(i+1) = t+1+i by omega]
      simp
  intro t
  induction t with
  | zero =>
    intro hr
    have a := advance 0 1 (by omega) (by omega) (by omega)
    simpa [show (D ≤ 1) = (1 = D) by apply propext; omega] using a
  | succ t ih =>
    intro hr
    by_cases h : t+1+1 ≤ D
    · have a := advance (t+1) 1 (by omega) (by omega) h
      simpa [show (D ≤ t+1+1) = (t+1+1 = D) by apply propext; omega] using a
    rw [hx, show (1:Int)-1 = 0 by rfl, hc t (by omega), ih (by omega),
        decide_eq_true (by omega), decide_eq_true (by omega)]
    simp

/-- The constant-centre templates in physical coordinates. -/
def template (c : Bool) (D t k : Nat) : Bool :=
  if c then decide (k % 2 = 0)
  else decide (0 < k ∧ D ≤ t+k ∧ (k % 2 = 1 ∨ t+k = D))

private theorem template_step (c : Bool) (D t j : Nat) :
    template c D t (j+2) =
      (template c D (t+1) (j+1) ^^ (template c D t (j+1) || template c D t j)) := by
  cases c <;> simp only [template] <;> grind

/-- At the first difference from the template the digit is complemented.
The same description applies at every earlier point of its right-going ray. -/
theorem west_triangle (hx : Rule x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D) :
    ∀ k t : Nat, t+k ≤ r →
      x t (-(k : Int)) = (template c D t k ^^ decide (t+k = r)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k hist =>
   match k with
   | 0 =>
    intro t ht
    by_cases h : t = r
    · subst t
      cases c <;> simp [hc.2, template]
    · rw [show -((0:Nat) : Int) = 0 by rfl, hc.1 t (by omega)]
      cases c <;> simp [template,h]
   | 1 =>
    intro t ht
    have left := hx t 0
    have centre : x (t+1) 0 = (c ^^ decide (t+1 = r)) := by
      by_cases h : t+1 = r
      · rw [h,hc.2]
        simp
      · rw [hc.1 (t+1) (by omega),decide_eq_false h]
        simp
    rw [centre, hc.1 t (by omega)] at left
    change _ = (x t (-1) ^^ (c || x t 1)) at left
    cases c
    · rw [east_one hx hc.1 he hd t (by omega)] at left
      simp only [template]
      grind
    · simp only [template]
      grind
   | k+2 =>
    have ih := hist k (by omega)
    have ih' := hist (k+1) (by omega)
    intro t ht
    have left := hx t (-((k+1 : Nat) : Int))
    rw [show -((k+1 : Nat) : Int) - 1 = -((k+2 : Nat) : Int) by omega,
        show -((k+1 : Nat) : Int) + 1 = -(k : Int) by omega,
        ih' (t+1) (by omega), ih' t (by omega), ih t (by omega),
        decide_eq_false (show t+(k+1) ≠ r by omega),
        decide_eq_false (show t+k ≠ r by omega),
        show t+1+(k+1) = t+(k+2) by omega] at left
    rw [template_step]
    have flip : ∀ a b d e : Bool, (a ^^ e) = (b ^^ d) → b = ((a ^^ d) ^^ e) := by decide
    simp only [Bool.xor_false] at left
    exact flip _ _ _ _ left

/-- Four cap lengths. The three-bit cap has separate black and white phases. -/
inductive Mode where
  | bare | far | near | pair (black : Bool)
  deriving DecidableEq

def mode (c : Bool) (D r : Nat) : Mode :=
  if c then .pair true else
  if r < D then .far else
  if r = D then .bare else
  if r = D+1 then .near else .pair false

def width : Mode → Nat
  | .bare => 0
  | .far => 1
  | .near => 2
  | .pair _ => 3

def cons (b : Bool) (y : Row) : Row
  | 0 => b
  | j+1 => y j

def parity (b : Bool) (k : Nat) : Bool := decide (k%2 = 0) ^^ b

def prepare (m : Mode) (k : Nat) (y : Row) : Row :=
  match m with
  | .bare => y
  | .far => cons true y
  | .near => cons true (cons (parity false k) y)
  | .pair b => cons true (cons (parity b k) (cons (parity b k) y))

def prev := cons false

def step (y : Row) (j : Nat) : Bool := y j ^^ (prev y j || prev (prev y) j)

def clock (y : Row) : Nat → Row
  | 0 => y
  | t+1 => step (clock y t)

def Shape (m : Mode) (k : Nat) (y : Row) : Prop :=
  match m with
  | .bare => True
  | .far => y 0 = true
  | .near => y 0 = true ∧ y 1 = parity false k
  | .pair b => y 0 = true ∧ y 1 = parity b k ∧ y 2 = parity b k

private theorem shape_step {m : Mode} {k : Nat} {y : Row} (h : Shape m (k+1) y) :
    Shape m k (step y) := by
  have flip : ∀ b : Bool, parity b (k+1) = !(parity b k) := by
    intro b
    unfold parity
    cases b <;> grind
  cases m <;> simp [Shape,step,prev,cons,flip] at * <;> grind

private theorem clock_shape (m : Mode) (y : Row) (t : Nat) (ht : t ≤ r) :
    Shape m (r-t) (clock (prepare m r y) t) := by
  induction t with
  | zero => cases m <;> simp [Shape,clock,prepare,cons]
  | succ t ih =>
    rw [clock]
    apply shape_step
    rw [show r-(t+1)+1 = r-t by omega]
    exact ih (by omega)

/-- The virtual neighbours agree with the real ones, except that in the
two-bit case the farther neighbour is complemented on the last tick. -/
theorem driving_pair (hx : Rule x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    {t : Nat} (ht : t < r) {y : Row} (hy : Shape (mode c D r) (r-t) y) :
    let n := width (mode c D r)
    x t (-((r-t : Nat) : Int)) = prev y n ∧
    x t (-((r-t-1 : Nat) : Int)) =
      (prev (prev y) n ^^ decide (mode c D r = .near ∧ t+1 = r)) := by
  dsimp only
  rw [west_triangle hx hc he hd (r-t) t (by omega),
      west_triangle hx hc he hd (r-t-1) t (by omega),
      decide_eq_true (show t+(r-t) = r by omega),
      decide_eq_false (show t+(r-t-1) ≠ r by omega)]
  cases c
  · rcases Nat.lt_trichotomy r D with h|h|h
    · simp [mode,h,Shape,width,prev,cons,template,show ¬D ≤ t+(r-t) by omega,
            show ¬D ≤ t+(r-t-1) by omega] at hy ⊢
      grind
    · simp [mode,h,Shape,width,prev,cons,template,show 0 < D-t by omega,
            show t+(D-t) = D by omega, show ¬D ≤ t+(D-t-1) by omega] at hy ⊢
    · by_cases ha : r = D+1
      · have hm : mode false D r = .near := by simp [mode]; grind
        rw [hm] at hy ⊢
        simp only [Shape,width,prev,cons,template,parity] at hy ⊢
        by_cases e : (r-t)%2 = 0 <;> grind
      · have hm : mode false D r = .pair false := by simp [mode]; grind
        rw [hm] at hy ⊢
        simp only [Shape,width,prev,cons,template,parity] at hy ⊢
        by_cases e : (r-t)%2 = 0 <;> grind
  · simp only [mode,Shape,width,prev,cons,template,parity,ite_true] at hy ⊢
    by_cases e : (r-t)%2 = 0 <;> grind

/-- Cells strictly west of the first mismatch, nearest first. -/
def tail (x : Film) (r : Nat) (j : Nat) := x 0 (-(r : Int)-1-(j : Int))

private theorem moving (hx : Rule x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    (t : Nat) (ht : t ≤ r) (j : Nat) :
    let m := mode c D r
    let a := clock (prepare m r (tail x r)) t
    x t ((t : Int)-r-1-j) = (a (width m + j) ^^ decide (m = .near ∧ t = r ∧ j = 0)) := by
  dsimp only
  induction t generalizing j with
  | zero =>
    rw [decide_eq_false (by intro e; simp [mode, show r = 0 by omega] at e; grind)]
    cases mode c D r <;> simp [clock,prepare,width,tail,cons,Nat.add_comm]
  | succ t ih =>
    let m := mode c D r
    let y := clock (prepare m r (tail x r)) t
    have h := driving_pair hx hc he hd (show t < r by omega) (clock_shape m (tail x r) t (by omega))
    have now (i : Nat) : x t ((t : Int)-r-1-i) = y (width m+i) := by
      simpa only [decide_eq_false (show ¬(mode c D r = .near ∧ t = r ∧ i = 0) by omega),
        Bool.xor_false] using ih (by omega) i
    change x (t+1) _ = (step y (width m + j) ^^ decide (m = .near ∧ t+1 = r ∧ j = 0))
    rw [hx]
    match j with
    | 0 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(0 : Nat):Int))-1 = (t:Int)-r-1-(↑(0 : Nat):Int) by omega,
          now, show ((t+1 : Nat) : Int)-r-1-(↑(0 : Nat):Int) = -((r-t : Nat) : Int) by omega,
          show -((r-t : Nat) : Int)+1 = -((r-t-1 : Nat) : Int) by omega,h.1,h.2]
      change (y (width m+0) ^^ (prev y (width m) ||
        (prev (prev y) (width m) ^^ decide (m = .near ∧ t+1 = r)))) = _
      by_cases a : m = .near ∧ t+1 = r
      · have hm := a.1
        have hs : Shape m (r-t) y := clock_shape m (tail x r) t (by omega)
        rw [hm] at hs ⊢
        simp [Shape,parity,show r-t=1 by omega] at hs
        simp [step,width,prev,cons,hs.1,hs.2,a.2]
      · simp only [Nat.add_zero,step,and_true,decide_eq_false a,Bool.xor_false]
    | 1 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(1 : Nat):Int))-1 = (t:Int)-r-1-(↑(1 : Nat):Int) by omega,
          now, show ((t+1 : Nat) : Int)-r-1-(↑(1 : Nat):Int) = (t:Int)-r-1-(↑(0 : Nat):Int) by omega,now,
          show ((t:Int)-r-1-(↑(0 : Nat):Int))+1 = -((r-t : Nat) : Int) by omega,h.1]
      simp [step,prev,cons,m,y]
    | k+2 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(k+2):Int))-1 = (t:Int)-r-1-(↑(k+2):Int) by omega,
          now,show ((t+1 : Nat) : Int)-r-1-(↑(k+2):Int) = (t:Int)-r-1-(↑(k+1):Int) by omega,now,
          show ((t:Int)-r-1-(↑(k+1):Int))+1 = (t:Int)-r-1-(k:Int) by omega,now]
      simp [step,prev,cons,← Nat.add_assoc]

/-- The entire west at the first switch is an ordinary right-edge clock
with at most three appended digits and one explicit possible bit correction. -/
theorem break_west (hx : Rule x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    (j : Nat) :
    let m := mode c D r
    let a := clock (prepare m r (tail x r)) r
    x r (-(j : Int)-1) = (a (width m + j) ^^ decide (m = .near ∧ j = 0)) := by
  have h := moving hx hc he hd r (by omega) j
  simpa [show (-1 : Int)-(j : Int) = -(j : Int)-1 by omega] using h

end SplitForecast
