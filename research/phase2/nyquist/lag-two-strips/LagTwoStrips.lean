import ClockWords

/-! Signed products along rays whose moving indices differ by two. Their strip drift has
a parity fixed by the clock multipliers and the temporal separation. -/

namespace Ruliology.CellularAutomata.Rule30LagTwoStrips

open Rule30Realization Rule30WesternCut Rule30FiniteDiagonals Rule30WesternPairs
  Rule30AntitheticGreenAndTauberian Rule30P2Bridge

def bit (b : Bool) : Int := if b then 1 else 0

def shiftBit (w : Nat → Bool) (d u : Nat) : Int := bit (xor (w u) (w (u+d)))

private theorem count_xor (a b : Nat → Bool) (n : Nat) :
    sumTo (fun i => bit (xor (a i) (b i))) n % 2 =
      (sumTo (fun i => bit (a i)) n + sumTo (fun i => bit (b i)) n) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    have step : bit (xor (a n) (b n)) % 2 = (bit (a n) + bit (b n)) % 2 := by
      cases a n <;> cases b n <;> decide
    rw [show sumTo (fun i => bit (a i)) n + bit (a n) +
      (sumTo (fun i => bit (b i)) n + bit (b n)) =
      (sumTo (fun i => bit (a i)) n + sumTo (fun i => bit (b i)) n) +
        (bit (a n)+bit (b n)) by omega, Int.add_emod, ih, step, ← Int.add_emod]

/-- Parity can be read by summing along either side of a p by d rectangle. -/
private theorem swap_shift (w : Nat → Bool) (u p d : Nat) :
    sumTo (fun i => shiftBit w d (u+i)) p % 2 =
      sumTo (fun i => shiftBit w p (u+i)) d % 2 := by
  unfold shiftBit
  rw [count_xor (fun i => w (u+i)) (fun i => w (u+i+d)),
    count_xor (fun i => w (u+i)) (fun i => w (u+i+p))]
  let f := fun i => bit (w (u+i))
  have bridge (a b : Nat) :
      sumTo f (a+b) = sumTo f a + sumTo (fun i => bit (w (u+i+a))) b := by
    rw [sumTo_add]
    congr 1
    apply sumTo_congr
    intro i _
    simp only [f]
    congr 2
    omega
  have left := bridge p d
  have right := bridge d p
  rw [Nat.add_comm d p] at right
  change (sumTo f p+sumTo (fun i => bit (w (u+i+d))) p)%2 =
    (sumTo f d+sumTo (fun i => bit (w (u+i+p))) d)%2
  omega

private theorem shift_count {w : Nat → Bool} {s p u : Nat}
    (anti : ∀ t ≥ s, w (t+p)= !w t) (hu : s ≤ u) (d : Nat) :
    sumTo (fun i => shiftBit w d (u+i)) p % 2 = (d : Int)%2 := by
  rw [swap_shift, sumTo_congr _ (fun _ => 1) _ (fun i _ => ?_)]
  · induction d with
    | zero => rfl
    | succ d ih => rw [sumTo_succ, Int.add_emod, ih, ← Int.add_emod]; rfl
  · unfold shiftBit
    rw [anti _ (by omega)]
    cases w (u+i) <;> decide

/-- At offset d = 1 the bit read is exactly the colour west of the white cut. -/
theorem read_driver {x : Int → Bool} {e : Int} {j s p t : Nat}
    (h : Doubles x e j s p) (ht : s ≤ t) :
    bit (diagonal x (e+j-1) t) = shiftBit (Ld x e (j+1)) 1 t := by
  have eq (i u : Nat) : diagonal x (e+i) u = Ld x e i u := by
    unfold diagonal Ld
    congr 1
    omega
  have step := diagonal_step x (e+(j+1 : Nat)) t
  rw [eq, show e+(j+1 : Nat)-2=e+j-1 by omega,
    show e+(j+1 : Nat)-1=e+j by omega, eq, eq, h.1 t ht, Bool.false_or] at step
  unfold shiftBit
  rw [step]
  cases diagonal x (e+j-1) t <;> cases Ld x e (j+1) t <;> decide


private theorem shift_period {x : Int → Bool} {e : Int} {j s p : Nat}
    (h : Doubles x e j s p) (d u : Nat) (hu : s ≤ u) :
    shiftBit (Ld x e (j+1)) d (u+p) = shiftBit (Ld x e (j+1)) d u := by
  unfold shiftBit
  rw [h.2 u hu, show u+p+d=u+d+p by omega, h.2 _ (by omega)]
  cases Ld x e (j+1) u <;> cases Ld x e (j+1) (u+d) <;> decide

def depth (j t : Nat) := (t-j)/2

def landingTime (j t : Nat) := t - depth j t

def landingBit (x : Int → Bool) (e : Int) (j d t : Nat) : Int :=
  if (t-j)%2 = 0 then 0 else shiftBit (Ld x e (j+1)) d (landingTime j t)

/-- The pair starts at (t,e) and (t+d+1,e+1-d). The two moving indices differ by two. -/
def charge (x : Int → Bool) (e : Int) (j d t : Nat) : Int :=
  pairRayDefect x t (t+d+1) e (e+1-d) (depth j t)

/-- The boundary is -1 except on odd landings with differing colours at offset d. -/
theorem boundary_reading {x : Int → Bool} {e : Int} {j s p t : Nat} (d : Nat)
    (h : Doubles x e j s p) (ht : j+2*(s+p+1) ≤ t) :
    spinPair x t (t+d+1) e (e+1-d) = -1 + 2*landingBit x e j d t + 2*charge x e j d t := by
  have black (u : Nat) (hu : s+p+1 ≤ u) : diagonal x (e+j+2) u = true := by
    have step := (after_doubling h).1 u hu
    unfold diagonal
    unfold Ld at step
    rwa [show e+(j : Int)+2-u = e-u+((j+2 : Nat) : Int) by omega]
  let m := depth j t
  let u := t-m
  have hm : m ≤ t := by unfold m depth; omega
  have hu : s+p+1 ≤ u := by unfold u m depth; omega
  have eq (i : Int) (hi : (t : Int)-2*m = i) :
      spinPair x (t-m) (t+d+1-m) (e-m) (e+1-d-m) = spanTwo x (e+i) u (u+(d+1)) := by
    simp only [spinPair, spanTwo, diagonal]
    have second : t+d+1-m=u+(d+1) := by unfold u; omega
    have cast_u : (u : Int) = (t : Int)-(m : Int) := by unfold u; exact Int.ofNat_sub hm
    rw [second, show e-(m : Int)=e+i-(u : Int) by omega,
      show e+1-(d : Int)-(m : Int)=e+i+2-((u+(d+1) : Nat) : Int) by omega]
  have step := pair_ray x m t (t+d+1) e (e+1-d) hm (by omega)
  unfold landingBit
  by_cases phase : (t-j)%2 = 0
  · rw [ite_eq_left phase]
    rw [eq j (by unfold m depth; omega),
      show e+(j : Int) = e+j+2-2 by omega, lag_two_even black hu (by omega)] at step
    change _ = -1 + 2*0 + 2*pairRayDefect x t (t+d+1) e (e+1-d) m
    simpa using step
  · rw [ite_eq_right phase]
    rw [eq (j+1) (by unfold m depth; omega)] at step
    have near (v : Nat) : diagonal x (e+j+1) v = Ld x e (j+1) v := by
      unfold diagonal Ld
      congr 1
      omega
    have complement := complement_across_black (black (u+d) (by omega))
    rw [show e+(j : Int)+2-1=e+j+1 by omega, near] at complement
    rw [show e+((j : Int)+1) = e+j+1 by omega] at step
    unfold spanTwo at step
    rw [near, show e+(j : Int)+1+2=e+j+2+1 by omega,
      show u+(d+1)=u+d+1 by omega, complement] at step
    change spinPair x t (t+d+1) e (e+1-d) = _ + 2*charge x e j d t at step
    rw [step]
    change _ = -1 + 2*shiftBit (Ld x e (j+1)) d u + 2*charge x e j d t
    have sign (a b : Bool) : spinValP2 a * spinValP2 (!b) = -1 + 2*bit (xor a b) := by
      cases a <;> cases b <;> decide
    rw [sign]; rfl

/-- The first odd landing at or after a. The case split keeps the convention at a white landing. -/
def firstDriver (j a : Nat) := landingTime j a + if (a-j)%2 = 0 then 1 else 0

private theorem pair_reading (x : Int → Bool) (e : Int) (j d a : Nat) (ha : j ≤ a) (i : Nat) :
    landingBit x e j d (a+2*i) + landingBit x e j d (a+2*i+1) =
      shiftBit (Ld x e (j+1)) d (firstDriver j a+i) := by
  unfold landingBit firstDriver landingTime depth
  simp only [show (a+2*i-j)%2=(a-j)%2 by omega,
    show (a+2*i+1-j)%2=0 ↔ (a-j)%2≠0 by omega]
  by_cases h : (a-j)%2=0
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, Int.zero_add]
    rw [show a+2*i+1-(a+2*i+1-j)/2 = a-(a-j)/2+1+i by omega]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, Int.add_zero, Nat.add_zero]
    rw [show a+2*i-(a+2*i-j)/2 = a-(a-j)/2+i by omega]

theorem landing_sum (x : Int → Bool) (e : Int) (j d a n : Nat) (ha : j ≤ a) :
    sumTo (fun i => landingBit x e j d (a+i)) (2*n) =
      sumTo (fun i => shiftBit (Ld x e (j+1)) d (firstDriver j a+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, show 2*n+2=(2*n+1)+1 by omega, sumTo_succ, sumTo_succ,
      sumTo_succ, ih, Int.add_assoc, ← Nat.add_assoc, pair_reading x e j d a ha]

def strip (x : Int → Bool) (e : Int) (j k d t : Nat) : Int :=
  charge x e j d t - charge x e k d t

theorem strip_tick {x : Int → Bool} {e : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j+2*(s+p+1) ≤ t) (hkt : k+2*(S+q+1) ≤ t) :
    strip x e j k d t = landingBit x e k d t - landingBit x e j d t := by
  have h := boundary_reading d hj hjt
  have g := boundary_reading d hk hkt
  unfold strip
  omega

theorem strip_sum {x : Int → Bool} {e : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j+2*(s+p+1) ≤ a) (hka : k+2*(S+q+1) ≤ a) (n : Nat) :
    sumTo (fun i => strip x e j k d (a+i)) (2*n) =
      sumTo (fun i => shiftBit (Ld x e (k+1)) d (firstDriver k a+i)) n -
      sumTo (fun i => shiftBit (Ld x e (j+1)) d (firstDriver j a+i)) n := by
  rw [sumTo_congr _ _ _ (fun i _ => strip_tick hj hk (by omega : j+2*(s+p+1) ≤ a+i)
    (by omega : k+2*(S+q+1) ≤ a+i)), sumTo_sub, landing_sum _ _ _ _ _ _ (by omega),
    landing_sum _ _ _ _ _ _ (by omega)]

/-- A common 2n-tick window detects the parities of the two period multipliers. -/
theorem strip_parity {x : Int → Bool} {e : Int} {j k s S p q d a n v w : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j+2*(s+p+1) ≤ a) (hka : k+2*(S+q+1) ≤ a)
    (left : n = p*v) (right : n = q*w) :
    sumTo (fun i => strip x e j k d (a+i)) (2*n) % 2 =
      (((w : Int)-(v : Int))*(d : Int)) % 2 := by
  have ju : s ≤ firstDriver j a := by unfold firstDriver landingTime depth; omega
  have ku : S ≤ firstDriver k a := by unfold firstDriver landingTime depth; omega
  have small :=
    periodic_window (h := shiftBit (Ld x e (j+1)) d) (u := firstDriver j a)
      (per := fun u hu => shift_period hj d u (by omega : s ≤ u)) v
  have large :=
    periodic_window (h := shiftBit (Ld x e (k+1)) d) (u := firstDriver k a)
      (per := fun u hu => shift_period hk d u (by omega : S ≤ u)) w
  rw [← left] at small
  rw [← right] at large
  rw [strip_sum hj hk hja hka, small, large, Int.sub_emod, Int.mul_emod (w : Int),
    Int.mul_emod (v : Int), shift_count hk.2 ku, shift_count hj.2 ju, ← Int.mul_emod,
    ← Int.mul_emod, ← Int.sub_emod, ← Int.sub_mul]

/-- Every late block of 2q ticks has an odd signed strip sum for odd d and q/p even. -/
theorem strip_odd {x : Int → Bool} {e : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j+2*(s+p+1) ≤ a) (hka : k+2*(S+q+1) ≤ a)
    (odd : d % 2 = 1) (multiple : ∃ l, q = p*(2*l)) :
    sumTo (fun i => strip x e j k d (a+i)) (2*q) % 2 = 1 := by
  obtain ⟨l,hl⟩ := multiple
  rw [strip_parity hj hk hja hka hl (Nat.mul_one q).symm, Int.mul_emod]
  have head : (1-((2*l : Nat) : Int))%2=1 := by omega
  have tail : (d : Int)%2=1 := by omega
  rw [tail]
  change ((1-((2*l : Nat) : Int))%2 * 1)%2 = 1
  rw [head]
  decide

theorem landing_period {x : Int → Bool} {e : Int} {j s p d t : Nat}
    (h : Doubles x e j s p) (ht : j+2*(s+p+1) ≤ t) :
    landingBit x e j d (t+2*p) = landingBit x e j d t := by
  unfold landingBit landingTime depth
  rw [show (t+2*p-j)%2=(t-j)%2 by omega,
    show t+2*p-(t+2*p-j)/2=t-(t-j)/2+p by omega, shift_period h d _ (by omega)]

theorem landing_multiple {x : Int → Bool} {e : Int} {j s p d t : Nat}
    (h : Doubles x e j s p) (ht : j+2*(s+p+1) ≤ t) (m : Nat) :
    landingBit x e j d (t+2*(p*m)) = landingBit x e j d t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.mul_add, ← Nat.add_assoc, landing_period h (by omega), ih]

theorem strip_period {x : Int → Bool} {e : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j+2*(s+p+1) ≤ t) (hkt : k+2*(S+q+1) ≤ t) (divides : p ∣ q) :
    strip x e j k d (t+2*q) = strip x e j k d t := by
  obtain ⟨m, eq⟩ := divides
  rw [strip_tick hj hk (by omega) (by omega), strip_tick hj hk hjt hkt,
    landing_period hk hkt]
  rw [eq, landing_multiple hj hjt]

/-- After the clocks have settled, every 2q-tick window has the same odd drift. -/
theorem strip_drift {x : Int → Bool} {e : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j+2*(s+p+1) ≤ a) (hka : k+2*(S+q+1) ≤ a)
    (odd : d % 2 = 1) (multiple : ∃ l, q = p*(2*l)) :
    ∃ drift : Int, drift % 2 = 1 ∧ ∀ t ≥ a, ∀ m,
      sumTo (fun i => strip x e j k d (t+i)) ((2*q)*m) = (m : Int)*drift := by
  let drift := sumTo (fun i => strip x e j k d (a+i)) (2*q)
  refine ⟨drift, strip_odd hj hk hja hka odd multiple, fun t ht m => ?_⟩
  have divides : p ∣ q := by
    obtain ⟨l,hl⟩ := multiple
    exact ⟨2*l,hl⟩
  have per (u : Nat) (hu : a ≤ u) : strip x e j k d (u+2*q) = strip x e j k d u :=
    strip_period hj hk (by omega) (by omega) divides
  have moved := period_shift per (t-a)
  rw [Nat.add_sub_of_le ht] at moved
  rw [periodic_window (u := t) (fun u hu => per u (by omega)) m, moved]

/-- The actual single seed has strips of exact nonzero drift for every clock and even multiple. -/
theorem singleton_strips (p m d : Nat) (hp : 0 < p) (hm : 0 < m) (odd : d % 2 = 1) :
    let q := p*(2*m)
    ∃ j k a, (∃ s, Doubles seed 0 j s p) ∧ (∃ S, Doubles seed 0 k S q) ∧
      ∃ drift : Int, drift % 2 = 1 ∧ ∀ t ≥ a, ∀ n,
        sumTo (fun i => strip seed 0 j k d (t+i)) ((2*q)*n) = (n : Int)*drift := by
  let q := p*(2*m)
  obtain ⟨j,s,_,hj⟩ := Rule30ClockWords.clock p hp
  obtain ⟨k,S,_,hk⟩ := Rule30ClockWords.clock q (by unfold q; exact Nat.mul_pos hp (by omega))
  let a := max (j+2*(s+p+1)) (k+2*(S+q+1))
  exact ⟨j,k,a,⟨s,hj⟩,⟨S,hk⟩,
    strip_drift hj hk (Nat.le_max_left ..) (Nat.le_max_right ..) odd ⟨m,rfl⟩⟩

end Ruliology.CellularAutomata.Rule30LagTwoStrips
