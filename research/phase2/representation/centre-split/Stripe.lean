import Boundary

/-!
# Extending a stripe toward the centre

A finite alternating interval ends black at its eastern end. Closer cells
can have arbitrary colours. After a delay controlled by the distance to
the centre, the first western mismatch becomes visible there even in the
phase with a white arrival.

The shield used below is the mechanism of the kit's Rule30BlackRuns,
Rule30FiniteBlackRuns and Quint's Rule30MultiStrainHealing. We recheck
the eight-step cone allowing either colour at the final boundary tick.
-/
namespace SplitForecast.Stripe

/-- Western sites indexed by depth from −1, nearest first. -/
def stripe (j : Nat) : Bool := decide (j % 2 = 0)

def drive (c : Bool) (w : Row) : Row
  | 0 => w 1 ^^ (w 0 || c)
  | j+1 => w (j+2) ^^ (w (j+1) || w j)

/-- Only this stripe is unchanged by both possible centre inputs. -/
theorem unique_fixed (w : Row) : (∀ c, drive c w = w) ↔ w = stripe := by
  have flip (j : Nat) : stripe (j+1) = !stripe j := by
    unfold stripe
    grind
  constructor
  · intro h
    have a := congrFun (h false) 0
    have b := congrFun (h true) 0
    simp only [drive] at a b
    funext j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      match j with
      | 0 => change w 0 = true; grind
      | 1 => change w 1 = false; grind
      | k+2 =>
        have t := congrFun (h false) (k+1)
        simp only [drive] at t
        rw [ih k (by omega), ih (k+1) (by omega), flip] at t
        rw [flip, flip]
        cases v : stripe k <;> simp_all
  · rintro rfl c
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      simp only [drive,flip]
      cases stripe j <;> decide

variable {x : Film}

private def take (x : Film) (t : Nat) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x t i :: take x t (i+1) n

private def tick (a : Bool) : List Bool → List Bool
  | b :: c :: tail => (a ^^ (b || c)) :: tick b (c :: tail)
  | _ => []

private def black : Nat → List Bool → List Bool
  | 0, row => row
  | n+1, row => black n (tick true row)

private theorem window (hx : Rule x) (t : Nat) (n : Nat) (i : Int) :
    tick (x t (i-1)) (take x t i (n+1)) = take x (t+1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := ih (i+1)
    rw [show i+1-1=i by omega] at h
    change (x t (i-1) ^^ (x t i || x t (i+1))) :: tick (x t i) (take x t (i+1) (n+1))
      = x (t+1) i :: take x (t+1) (i+1) n
    rw [h,hx]

private theorem drive_window (hx : Rule x) (t n : Nat) (i : Int)
    (h : ∀ u, t ≤ u → u < t+n → x u (i-1) = true) :
    black n (take x t i (3+n)) = take x (t+n) i 3 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have a := window hx t (3+n) i
    rw [h t (by omega) (by omega)] at a
    rw [show 3+(n+1)=3+n+1 by omega, black, a, ih (t+1) (fun u hu hu' => h u (by omega) (by omega)),
        show t+1+n=t+(n+1) by omega]

private def ready : List Bool → Bool
  | [a,b,c] => (a || b) && (a ^^ (b || c))
  | _ => false

private theorem eight :
    ∀ a b c d e f g h i j k : Bool, ready (black 8 [a,b,c,d,e,f,g,h,i,j,k]) = true := by
  decide +kernel

/-- Eight black inputs followed by any bit b give the neighbouring pair (!b,1).
The usual nine-black shield is the b=1 case. -/
theorem shield (hx : Rule x) (i : Int) (t : Nat)
    (h : ∀ u, t ≤ u → u < t+8 → x u i = true) :
    x (t+9) (i+1) = !x (t+8) i ∧ x (t+9) (i+2) = true := by
  have a : ready (black 8 (take x t (i+1) 11)) = true := eight _ _ _ _ _ _ _ _ _ _ _
  have b := drive_window hx t 8 (i+1) (by rw [show i+1-1=i by omega]; exact h)
  rw [b] at a
  simp only [take, ready, Bool.and_eq_true] at a
  rw [hx (t+8), hx (t+8), show i+2 = i+1+1 by omega, show i+1+1-1=i+1 by omega,
      show i+1-1=i by omega,a.1, Bool.xor_true]
  exact ⟨rfl,a.2⟩


/-- An interval of black ticks whose immediate successor is white. -/
def Ends (x : Film) (i : Int) (a b : Nat) :=
  (∀ t, a ≤ t → t < b → x t i = true) ∧ x b i = false

/-- The black interval ending at offset b−1 drives a white interval one site
east and a black interval two sites east, each with a determined end. -/
theorem transfer (hx : Rule x) {i : Int} {a b : Nat} (h : Ends x i a b)
    (h8 : a+8 ≤ b) :
    ((∀ t, a+9 ≤ t → t ≤ b → x t (i+1) = false) ∧ x (b+1) (i+1) = true) ∧
    Ends x (i+2) (a+9) (b+2) := by
  have hv (u : Nat) (ha : a+8 ≤ u) (hb : u ≤ b) :
      x (u+1) (i+1) = !x u i ∧ x (u+1) (i+2) = true := by
    have m := shield hx i (u-8) (fun t ht ht' => h.1 t (by omega) (by omega))
    rwa [show u-8+9=u+1 by omega,show u-8+8=u by omega] at m
  have z := hv b h8 (by omega)
  rw [h.2] at z
  refine ⟨⟨?_,z.1⟩,?_,?_⟩
  · intro t ht ht'
    have f := (hv (t-1) (by omega) (by omega)).1
    rwa [show t-1+1=t by omega,h.1 (t-1) (by omega) (by omega)] at f
  · intro t ht ht'
    have f := (hv (t-1) (by omega) (by omega)).2
    rwa [show t-1+1=t by omega] at f
  · rw [hx (b+1),show i+2-1=i+1 by omega,z.1,z.2]
    rfl

/-- d cells agree with the alternating west ending black at site i.
The next more western cell differs. -/
def Departure (x : Film) (i : Int) (d : Nat) :=
  ∀ j ≤ d, x 0 (i-(j:Int)) = (stripe j ^^ decide (j = d))

theorem erode (hx : Rule x) {i : Int} {d : Nat} (h : Departure x i d) :
    ∀ t j : Nat, t+j ≤ d →
    x t (i-(j:Int)) = (stripe j ^^ decide (t+j = d)) := by
  intro t
  induction t with
  | zero => simpa [Departure] using h
  | succ t ih =>
    intro j hj
    rw [hx, show i-(j:Int)-1=i-↑(j+1) by omega, ih (j+1) (by omega),
        ih j (by omega),decide_eq_false (show t+j ≠ d by omega),
        show t+(j+1)=t+1+j by omega]
    cases j with
    | zero => simp [stripe]
    | succ j =>
      rw [show i-↑(j+1)+1=i-↑j by omega, ih j (by omega),decide_eq_false (show t+j ≠ d by omega)]
      unfold stripe
      grind

theorem first_end (hx : Rule x) {i : Int} {d : Nat} (h : Departure x i d) :
    Ends x i 0 d := by
  constructor
  · intro t _ ht
    simpa [stripe,show t ≠ d by omega] using erode hx h t 0 (by omega)
  · simpa [stripe] using erode hx h d 0 (by omega)

/-- The white arrival is exactly followed by black. -/
theorem white_rise (hx : Rule x) {d : Nat} (h : Departure x (-1) d) (hd : 9 ≤ d) :
    (∀ t, 9 ≤ t → t ≤ d → x t 0 = false) ∧ x (d+1) 0 = true :=
  (transfer hx (first_end hx h) (by omega)).1

private theorem advance (hx : Rule x) {d j : Nat} {i : Int}
    (h : Departure x i d) (n : 9*j+1 ≤ d+2*j) :
    Ends x (i+2*(j:Int)) (9*j) (d+2*j) := by
  induction j with
  | zero => simpa using first_end hx h
  | succ j ih =>
    have a := (transfer hx (ih (by omega)) (by omega)).2
    rwa [show i+2*(j:Int)+2=i+2*↑(j+1) by omega,
         show 9*j+9=9*(j+1) by omega,show d+2*j+2=d+2*(j+1) by omega] at a

/-- An alternating interval from −d to −k ending black, and a mismatch
at −d−1. The gap of k−1 inner bits, the pin and all eastern bits are free. -/
theorem stripe_window (hx : Rule x) {d k : Nat} (_hk : 1 ≤ k) (hkd : k ≤ d)
    (h : Departure x (-(k:Int)) (d-k+1)) (wide : 9*((k+1)/2) ≤ d) :
    (∀ t, 9*((k+1)/2) ≤ t → t ≤ d → x t 0 = decide (k % 2 = 0)) ∧
    x (d+1) 0 = !decide (k % 2 = 0) := by
  by_cases even : k%2=0
  · have a := advance (j:=(k+1)/2) hx h (by omega)
    rw [show -(k:Int)+2*↑((k+1)/2)=0 by omega,show d-k+1+2*((k+1)/2)=d+1 by omega] at a
    rw [decide_eq_true even]
    exact ⟨fun t ht hu => a.1 t ht (by omega),a.2⟩
  · have a := advance (j:=k/2) hx h (by omega)
    rw [show -(k:Int)+2*↑(k/2) = -1 by omega,show d-k+1+2*(k/2)=d by omega] at a
    have b := (transfer hx a (by omega)).1
    rw [show 9*(k/2)+9=9*((k+1)/2) by omega] at b
    rw [decide_eq_false even]
    exact b

/-- Reversing the black run template at an arbitrary named site. -/
theorem departure_iff (hx : Rule x) (i : Int) (d : Nat) :
    Departure x i d ↔ Ends x i 0 d := by
  refine ⟨first_end hx,fun h => ?_⟩
  let y : Film := fun t p => x t (i+p)
  have hy : Rule y := by
    intro t j
    simp only [y]
    rw [hx,Int.add_sub_assoc,Int.add_assoc]
  have r : Run y true d := by
    simp only [Run,y,Int.add_zero,Bool.not_true]
    exact ⟨fun t ht => h.1 t (by omega) ht,h.2⟩
  intro j hj
  have q := west_triangle (D:=1) hy r (by simp [East]) (by decide) j 0 (by omega)
  simpa [y,template,stripe,Int.sub_eq_add_neg] using q

/-- Arbitrarily large excess of the available time over the shielding time. -/
def Wide (x : Film) : Prop :=
  ∀ n : Nat, ∃ s d k : Nat, 1 ≤ k ∧ k ≤ d ∧ 9*((k+1)/2)+n ≤ d ∧
    Departure (fun t => x (s+t)) (-(k:Int)) (d-k+1)

private theorem later (hx : Rule x) (s : Nat) : Rule (fun t => x (s+t)) := by
  intro t i
  exact hx (s+t) i

/-- Allowing arbitrary inner words is useful at a given finite scale.
At unbounded scales the exact remaining condition is long black runs
ending at one of the two named sites. -/
theorem wide_iff (hx : Rule x) :
    Wide x ↔ ∀ n : Nat, ∃ i : Int, ∃ s b : Nat,
      (i = -1 ∨ i = 0) ∧ s+n ≤ b ∧ Ends x i s b := by
  constructor
  · intro w n
    obtain ⟨s,d,k,hk,hkd,hb,h⟩ := w n
    have a := advance (j:=k/2) (later hx s) h (by omega)
    refine ⟨-(k:Int)+2*↑(k/2),s+9*(k/2),s+(d-k+1+2*(k/2)),by omega,by omega,?_,a.2⟩
    intro u hu hu'
    have z := a.1 (u-s) (by omega) (by omega)
    simpa only [show s+(u-s)=u by omega] using z
  · intro b n
    obtain ⟨i,s,t,hi,hb,h⟩ := b (n+10)
    have a : Ends (fun u => x (s+u)) i 0 (t-s) := by
      refine ⟨fun u _ hu => h.1 _ (by omega) (by omega),?_⟩
      change x (s+(t-s)) i = false
      rw [Nat.add_sub_of_le (show s ≤ t by omega)]
      exact h.2
    have z := (departure_iff (later hx s) i (t-s)).mpr a
    rcases hi with rfl|rfl
    · refine ⟨s,t-s,1,by omega,by omega,by omega,?_⟩
      rw [show t-s-1+1=t-s by omega]
      exact z
    · refine ⟨s,t-s-1,2,by omega,by omega,by omega,?_⟩
      intro j hj
      have y := z (j+2) (by omega)
      rw [show (0:Int)-↑(j+2) = -(2:Int)-(j:Int) by omega,
          show stripe (j+2) = stripe j by unfold stripe; grind,
          show decide (j+2 = t-s) = decide (j = t-s-1-2+1) by grind] at y
      exact y

/-- A constant centre window with the opposite endpoint breaks any
candidate eventual period once the surplus covers the onset and period. -/
theorem not_periodic (hx : Rule x) (w : Wide x) (T P : Nat) (hp : 0 < P) :
    ¬ ∀ t, T ≤ t → x (t+P) 0 = x t 0 := by
  intro per
  obtain ⟨s,d,k,hk,hkd,hb,h⟩ := w (T+P)
  obtain ⟨a,b⟩ := stripe_window (later hx s) hk hkd h (by omega)
  have z := a (d+1-P) (by omega) (by omega)
  have v := per (s+(d+1-P)) (by omega)
  rw [show s+(d+1-P)+P=s+(d+1) by omega,b,z] at v
  revert v
  cases decide (k%2=0) <;> decide

end SplitForecast.Stripe
