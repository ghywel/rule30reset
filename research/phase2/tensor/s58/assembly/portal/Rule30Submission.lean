import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30DrivenLeft
import Ruliology.CellularAutomata.Rule30EtherThree
import Ruliology.CellularAutomata.Rule30EtherThreeLeft
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
import Ruliology.CellularAutomata.Rule30FourFronts
import Ruliology.CellularAutomata.Rule30FrontLaw
import Ruliology.CellularAutomata.Rule30LeftReset
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30TraceEdge
import Ruliology.CellularAutomata.Rule30WhiteSpacing
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes

/-! Black runs, coupled periodic windows and masked windows limited by a settled western clock in Rule 30.
Compatibility version for the verifier's kit 5fb5915. The kit excerpts below supply the declarations the
proof uses from modules that kit predates. The new results are in the last three namespaces,
Rule30BlackClockReach, Rule30CoupledClockEntry and Rule30DrivenClockWindow. -/
open Ruliology.CellularAutomata

/- Rule30SuperluminalWaves (Cappallo), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission
namespace Rule30SuperluminalWaves

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30LightCone (evol_window evol_flip_leftmost)
theorem evol_shift (x : Int → Bool) (e : Int) (t : Nat) (i : Int) :
    evol (fun q => x (q + e)) t i = evol x t (i + e) :=
  (Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun q => x (q + e)) (x' := x) (d := e)
    (fun _ => rfl) t i).symm

end Rule30SuperluminalWaves
end Rule30Submission

/- Rule30WhiteTenWall (Cappallo), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission
namespace Rule30WhiteTenWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns
open Rule30BlackRuns (stepRow)
theorem evol_step (x : Int → Bool) (t : Nat) (p q r : Int) (hq : q = p + 1) (hr : r = p + 2) :
    evol x (t + 1) q = rule (evol x t p) (evol x t q) (evol x t r) := by
  subst hq; subst hr
  show rule (evol x t (p + 1 - 1)) (evol x t (p + 1)) (evol x t (p + 1 + 1)) = _
  rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega]

end Rule30WhiteTenWall
end Rule30Submission

/- Rule30EvasivenessCertificate (Cappallo), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30EvasivenessCertificate
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
theorem evol_cone : ∀ (t : Nat) (x y : Int → Bool) (c : Int),
    (∀ q : Int, c - t ≤ q → q ≤ c + t → x q = y q) → evol x t c = evol y t c
  | 0, x, y, c, h => h c (by omega) (by omega)
  | t + 1, x, y, c, h => by
    show rule (evol x t (c - 1)) (evol x t c) (evol x t (c + 1)) =
      rule (evol y t (c - 1)) (evol y t c) (evol y t (c + 1))
    rw [evol_cone t x y (c - 1) (fun q h1 h2 => h q (by omega) (by omega)),
      evol_cone t x y c (fun q h1 h2 => h q (by omega) (by omega)),
      evol_cone t x y (c + 1) (fun q h1 h2 => h q (by omega) (by omega))]

end Rule30Submission.Rule30EvasivenessCertificate

/- Rule30AlternatingPreimageSync (Molina and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30AlternatingPreimageSync
open Ruliology.CellularAutomata Rule30Realization
open Ruliology.CellularAutomata.Rule30TraceEdge (HasLeftEdge)
/-- Increasing depth moves west, so depth `-1` is the first eastern cell. -/
def west (x : Int → Bool) (t : Nat) (d : Int) : Bool := evol x t (-d)

theorem inverse (x : Int → Bool) (t : Nat) (d : Int) :
    west x t (d+1) = (west x (t+1) d ^^ (west x t d || west x t (d-1))) := by
  have h (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl
  unfold west
  rw [show -(d+1) = -d-1 by omega, show -(d-1) = -d+1 by omega]
  exact h _ _

def carry (v : Bool × Bool) (b : Bool) : Bool × Bool := (v.2, b ^^ (v.1 || v.2))

def scan (image : Nat → Bool) (init : Bool × Bool) : Nat → Bool × Bool
  | 0 => init
  | n+1 => carry (scan image init n) (image n)

theorem scan_physical (x : Int → Bool) (t : Nat) (d : Int) (n : Nat) :
    scan (fun i => west x (t+1) (d+i)) (west x t (d-1), west x t d) n =
      (west x t (d+n-1), west x t (d+n)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih]
    change (west x t (d+n), west x (t+1) (d+n) ^^ (west x t (d+n-1) || west x t (d+n))) = _
    rw [show d+(↑(n+1):Int)-1 = d+n by omega, show d+(↑(n+1):Int) = d+n+1 by omega,
      Bool.or_comm (west x t (d+n-1)), ← inverse]

def alternate (phase : Bool) (m : Nat) : Bool := if m%2 = 0 then phase else !phase

theorem alternate_succ (phase : Bool) (m : Nat) : alternate phase (m+1) = !(alternate phase m) := by
  unfold alternate
  by_cases even : m%2 = 0
  · simp [even, show (m+1)%2 ≠ 0 by omega]
  · simp [even, show (m+1)%2 = 0 by omega]

private theorem four_alt (a b phase : Bool) :
    (carry (carry (carry (carry (a,b) phase) (!phase)) phase) (!phase)).2 = phase := by
  cases a <;> cases b <;> cases phase <;> rfl

/-- One rewind drops at most four cells from the near end and exposes one at the far end. -/
theorem rewind_one (x : Int → Bool) (t lo hi : Nat) (phase : Bool)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (t+1) m = alternate phase m)
    (m : Nat) (near : lo+4 ≤ m) (far : m < hi+1) : west x t m = alternate phase m := by
  let d := m-4
  have where_m : d+4=m := by omega
  have readings (i : Nat) (small : i < 4) :
      west x (t+1) ((d:Int)+i) = alternate phase (d+i) := by
    rw [← Int.natCast_add]
    exact band _ (by omega) (by omega)
  have h := congrArg Prod.snd (scan_physical x t (d:Int) 4)
  change (carry (carry (carry (carry (_,_) (west x (t+1) ((d:Int)+(↑(0:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(1:Nat):Int)))) (west x (t+1) ((d:Int)+(↑(2:Nat):Int))))
    (west x (t+1) ((d:Int)+(↑(3:Nat):Int)))).2 = west x t ((d:Int)+4) at h
  rw [readings 0 (by decide), readings 1 (by decide), readings 2 (by decide),
    readings 3 (by decide)] at h
  change (carry (carry (carry (carry (_,_) (alternate phase d)) (alternate phase (d+1)))
    (alternate phase (d+1+1))) (alternate phase (d+1+1+1))).2 = _ at h
  simp only [alternate_succ, Bool.not_not, four_alt] at h
  show west x t (m:Int) = _
  rw [← where_m, Int.natCast_add]
  change west x t ((d:Int)+4) = alternate phase (d+1+1+1+1)
  simpa only [alternate_succ, Bool.not_not] using h.symm

theorem rewind (x : Int → Bool) (age T : Nat) (phase : Bool) (lo hi : Nat)
    (band : ∀ m : Nat, lo ≤ m → m < hi → west x (age+T) m = alternate phase m)
    (m : Nat) (near : lo+4*T ≤ m) (far : m < hi+T) : west x age m = alternate phase m := by
  induction T generalizing lo hi with
  | zero => exact band m (by omega) (by omega)
  | succ T ih =>
    exact ih (lo+4) (hi+1) (fun q a b => rewind_one x (age+T) lo hi phase band q a b)
      (by omega) (by omega)

private theorem or_opposite (b : Bool) : ((!b) || b) = true := by cases b <;> rfl

theorem constant_bridge (x : Int → Bool) (T stop : Nat) (phase : Bool)
    (center : ∀ t, T ≤ t → t < stop → west x t 0 = phase)
    (mask : ∀ t, T ≤ t → t+1 < stop → (west x t 0 || west x t (-1)) = true)
    (m t : Nat) (start : T ≤ t) (window : t+m < stop) : west x t m = alternate phase m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => simpa [alternate] using center t start (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega) (by omega), mask _ start (by omega)] at h
        simpa [alternate] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega) (by omega),
          ih (k+1) (by omega) t start (by omega), ih k (by omega) t start (by omega)] at h
        simpa [alternate_succ, or_opposite] using h

theorem black_tail_sync (x : Int → Bool) (T B m : Nat)
    (center : ∀ t, T ≤ t → t < T+B → evol x t 0 = true)
    (near : 4*T ≤ m) (far : m < T+B) : x (-(m:Int)) = alternate true m := by
  have h : ∀ k, 0 ≤ k → k < B → west x T k = alternate true k := by
    intro k _ hk
    refine constant_bridge x T (T+B) true center ?_ k T (by omega) (by omega)
    intro t late fit
    simp [show west x t 0 = true from center t late (by omega)]
  exact rewind x 0 T true 0 B (by simpa only [Nat.zero_add] using h) m (by omega) (by omega)

end Rule30Submission.Rule30AlternatingPreimageSync

/- Rule30ErrorEdge (Herbert and collaborators), kit ef77d0f, revised. The declarations this proof uses. -/
namespace Rule30Submission.Rule30ErrorEdge

open Rule30AgedLeftDiagonals
set_option autoImplicit false

/-- `a` and `b` agree on every wheel below `m` at tick `t`. -/
def Agree (a b : Nat → Nat → Bool) (m t : Nat) : Prop := ∀ j, j < m → a j t = b j t

theorem agree_step {a b : Nat → Nat → Bool} {m t : Nat} (ha : Recurrence a) (hb : Recurrence b)
    (h : Agree a b m t) : Agree a b m (t + 1) := by
  intro j hj
  match j, hj with
  | 0, hj => rw [ha.1, hb.1, h 0 hj]
  | 1, hj => rw [ha.2.1, hb.2.1, h 0 (by omega), h 1 hj]
  | k + 2, hj => rw [ha.2.2, hb.2.2, h k (by omega), h (k + 1) (by omega), h (k + 2) hj]

theorem agree_after {a b : Nat → Nat → Bool} {m t : Nat} (ha : Recurrence a) (hb : Recurrence b)
    (h : Agree a b m t) (n : Nat) : Agree a b m (t + n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact agree_step ha hb ih

/-- Every array with the recurrence, read from row T on, is the left-diagonal array of a configuration
that is white left of 0. -/
theorem exists_configuration {b : Nat → Nat → Bool} (law : Recurrence b) (T : Nat) :
    ∃ x : Int → Bool, (∀ p, p < 0 → x p=false) ∧
      ∀ j t, Rule30FiniteDiagonals.Ld x 0 j t=b j (T+t) := by
  let x := fun p : Int => if p < 0 then false else b p.toNat T
  have left : ∀ p, p < 0 → x p=false := fun p hp => by simp [x,hp]
  have shifted : Recurrence (fun i t => b i (T+t)) :=
    ⟨fun t => law.1 _,fun t => law.2.1 _,fun i t => law.2.2 i _⟩
  refine ⟨x,left,fun j t => ?_⟩
  have h := agree_after (Rule30AgedLeftDiagonals.Ld_recurrence left) shifted (m:=j+1) (t:=0)
    (fun i _ => by simp [Rule30FiniteDiagonals.Ld,Rule30Realization.evol,x,show ¬(i:Int)<0 by omega]) t
  simpa using h j (Nat.lt_succ_self j)

end Rule30Submission.Rule30ErrorEdge

/- Rule30ForcingSets (Cappallo), kit ef77d0f. The declarations this proof uses. -/
set_option autoImplicit false

namespace Rule30Submission
namespace Rule30ForcingSets

open Rule30Jen Rule30Realization Rule30Diagonals Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30ZeroBoundaryBarriers (evol_local left_edge)
open Rule30LightCone (evol_window evol_eq_false_of_window_false)
open Rule30UniversalLeftSide (rowAt ofRow ofRow_left Ld_ofRow)
open Rule30FourLeftSides (Sp Sp_mod Sp_add_mul A0 A1 B0 B1 A0_return A1_return B0_return B1_return rows_finite)
open Rule30FourFrontsBase (OnStrip AlignedFrom F)
open Rule30FourFronts (forced_front_four forced_front_four_left_side wd wd_lt)
theorem wheel_zero_const {b : Nat → Nat → Bool} (hb : Recurrence b) (h0 : b 0 0 = true) : ∀ t, b 0 t = true
  | 0 => h0
  | t + 1 => by rw [hb.1 t]; exact wheel_zero_const hb h0 t

end Rule30ForcingSets
end Rule30Submission

/- Rule30EdgeLocation (Cappallo), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30EdgeLocation

open Rule30Jen
abbrev Diagram := Nat → Int → Bool

/-- Coordinates count east from the moving leftmost black. -/
def Law (x : Diagram) : Prop := ∀ t i,
  x (t+1) i = rule (x t (i-2)) (x t (i-1)) (x t i)

def Edge (x : Diagram) : Prop := x 0 0 = true ∧ ∀ i < 0, x 0 i = false

def Cycles (x : Diagram) (b : Int) (P : Nat) : Prop :=
  ∀ t, x (t+P) b = x t b ∧ x (t+P) (b-1) = x t (b-1)

def SameWord (x y : Diagram) (b a : Int) (w : Nat) : Prop :=
  ∀ i : Nat, i < w → x 0 (b-i) = y 0 (a-i)

private theorem cone {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {w : Nat} (eq : SameWord x y b a w) (t i : Nat) (room : i+2*t < w) :
    x t (b-i) = y t (a-i) := by
  induction t generalizing i with
  | zero => exact eq i (by omega)
  | succ t ih =>
    rw [hx, hy, show b-i-2 = b-↑(i+2 : Nat) by omega,
      show a-i-2 = a-↑(i+2 : Nat) by omega,
      show b-i-1 = b-↑(i+1 : Nat) by omega,
      show a-i-1 = a-↑(i+1 : Nat) by omega, ih (i+2) (by omega),
      ih (i+1) (by omega), ih i (by omega)]

private theorem undo {x : Diagram} (hx : Law x) (t : Nat) (i : Int) :
    x t (i-2) = xor (x (t+1) i) (x t (i-1) || x t i) := by
  rw [hx]
  cases x t (i-2) <;> cases x t (i-1) <;> cases x t i <;> rfl

/-- Only the two terminal diagonals on each side need a known cycle. -/
theorem recover {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {P : Nat} (hp : 0 < P) (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) (i t : Nat) :
    x t (b-i) = y t (a-i) := by
  have ends : ∀ k, x k b = y k a ∧ x k (b-1) = y k (a-1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < P
      · constructor
        · simpa using cone hx hy eq k 0 (by omega)
        · simpa using cone hx hy eq k 1 (by omega)
      obtain ⟨j,rfl⟩ : ∃ j, k = j+P := ⟨k-P,by omega⟩
      rw [(px j).1,(py j).1,(px j).2,(py j).2]
      exact ih j (by omega)
  suffices h : ∀ d : Nat, ∀ k, x k (b-d) = y k (a-d) ∧
      x k (b-d-1) = y k (a-d-1) from (h i t).1
  intro d
  induction d with
  | zero => simpa using ends
  | succ d ih =>
    intro k
    rw [show b-↑(d+1 : Nat) = b-d-1 by omega,
        show a-↑(d+1 : Nat) = a-d-1 by omega]
    refine ⟨(ih k).2,?_⟩
    rw [show b-d-1-1 = b-d-2 by omega, show a-d-1-1 = a-d-2 by omega,
      undo hx k (b-d),undo hy k (a-d),(ih (k+1)).1,(ih k).2,(ih k).1]

/-- Distinct endpoints at or east of the edge cannot have equal words.
The second endpoint may even be outside the occupied region. -/
theorem locate {x y : Diagram} (hx : Law x) (hy : Law y) (ex : Edge x) (ey : Edge y)
    {b a : Int} (hb : 0 ≤ b) {P : Nat} (hp : 0 < P)
    (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) : b = a := by
  by_cases h : a < b
  · have e := recover hx hy hp px py eq b.toNat 0
    rw [show b-↑b.toNat = 0 by omega,ex.1,ey.2 _ (by omega)] at e
    contradiction
  by_cases g : b < a
  · have e := recover hx hy hp px py eq a.toNat 0
    rw [show a-↑a.toNat = 0 by omega,ey.1,ex.2 _ (by omega)] at e
    contradiction
  omega

end Rule30Submission.Rule30EdgeLocation

/- Rule30RootedWhiteReturns (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30RootedWhiteReturns
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
open Ruliology.CellularAutomata.Rule30LeftUnbounded (code code_lt code_inj pigeonhole)
abbrev Column := Nat → Bool
abbrev ProfilePair := Column × Column
private def z : Column := fun _ => false
private def sig (d : Nat → Column) : Nat → ProfilePair
  | 0 => (z,z)
  | 1 => (z,d 0)
  | n+2 => (d n,d (n+1))

private def back (v : ProfilePair) : ProfilePair :=
  (fun t => xor (v.2 (t+1)) (v.1 t || v.2 t), v.1)

private theorem back_zero : back (z,z) = (z,z) := rfl

private theorem back_sig {d : Nat → Column} (hd : Recurrence d) (i : Nat) :
    back (sig d (i+1)) = sig d i := by
  apply Prod.ext
  · funext t
    match i with
    | 0 => change xor (d 0 (t+1)) (false || d 0 t) = false
           rw [hd.1]; cases d 0 t <;> rfl
    | 1 => change xor (d 1 (t+1)) (d 0 t || d 1 t) = false
           rw [hd.2.1]; cases d 0 t <;> cases d 1 t <;> rfl
    | n+2 =>
      change xor (d (n+2) (t+1)) (d (n+1) t || d (n+2) t) = d n t
      rw [hd.2.2]; cases d n t <;> cases d (n+1) t <;> cases d (n+2) t <;> rfl
  · cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

private theorem sig_pos {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true) :
    ∀ n, sig d (n+1) ≠ (z,z) := by
  intro n
  induction n with
  | zero =>
    intro e
    have h := congrArg (fun v : ProfilePair => v.2 0) e
    change d 0 0 = false at h
    rw [h0] at h; contradiction
  | succ n ih =>
    intro h
    apply ih
    rw [← back_sig hd (n+1),h,back_zero]

private theorem distinct {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true) :
    ∀ i j, i<j → sig d i ≠ sig d j := by
  intro i
  induction i with
  | zero =>
    intro j hj h
    cases j with
    | zero => omega
    | succ j => exact sig_pos hd h0 j h.symm
  | succ i ih =>
    intro j hj h
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (by rw [← back_sig hd i, ← back_sig hd j,h])

private theorem period_code {a b : Column} {p : Nat} (hp : 0<p)
    (ha : PeriodFrom a 0 p) (hb : PeriodFrom b 0 p) (hc : code a p = code b p) : a=b := by
  funext t
  have decomp : t%p + (t/p)*p = t := by simpa [Nat.mul_comm] using Nat.mod_add_div t p
  calc a t = a (t%p) := by
         simpa [decomp] using period_mul ha (t/p) (t%p) (Nat.zero_le _)
       _ = b (t%p) := code_inj _ _ _ hc _ (Nat.mod_lt _ hp)
       _ = b t := by simpa [decomp] using (period_mul hb (t/p) (t%p) (Nat.zero_le _)).symm

private theorem two_code {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    {p : Nat} (hp : 0<p) (m : Nat) (periods : ∀ i, i≤m+1 → PeriodFrom (d i) 0 p) :
    m+1 ≤ 2^p * 2^p := by
  let num := fun i => code (d (i+1)) p + 2^p * code (d i) p
  have base : 0 < 2^p := Nat.two_pow_pos _
  apply pigeonhole (2^p*2^p) (m+1) num
  · intro i _
    have h := code_lt (d i) p
    have h' := code_lt (d (i+1)) p
    have h'' := Nat.mul_le_mul_right (2^p) (show code (d i) p + 1 ≤ 2^p by omega)
    dsimp [num]; rw [Nat.mul_comm (2^p) (code (d i) p)]; rw [Nat.add_mul,Nat.one_mul] at h''; omega
  · intro i j hi hj h
    have high := congrArg (fun v => v / 2^p) h
    have low := congrArg (fun v => v % 2^p) h
    simp [num, Nat.add_mul_div_left _ _ base, Nat.div_eq_of_lt (code_lt _ _),
          Nat.mod_eq_of_lt (code_lt _ _)] at high low
    have e : sig d (i+2) = sig d (j+2) :=
      Prod.ext (period_code hp (periods _ (by omega)) (periods _ (by omega)) high)
               (period_code hp (periods _ (by omega)) (periods _ (by omega)) low)
    by_cases lt : i<j
    · exact False.elim (distinct hd h0 _ _ (by omega) e)
    by_cases gt : j<i
    · exact False.elim (distinct hd h0 _ _ (by omega) e.symm)
    omega

/-- Every black-edged strip eventually leaves any prescribed common clock. -/
theorem escapes_clock {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    {p : Nat} (hp : 0<p) : ∃ j, j ≤ 2^p*2^p+1 ∧ ¬PeriodFrom (d j) 0 p := by
  classical
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i ≤ 2^p*2^p+1 → PeriodFrom (d i) 0 p := by
    intro i hi
    apply Classical.byContradiction
    intro bad
    exact h ⟨i,hi,bad⟩
  have hbad := two_code hd h0 hp _ hall
  omega

private theorem first_at (pred : Nat → Prop) (n : Nat) (hn : pred n) :
    ∃ m, m ≤ n ∧ pred m ∧ ∀ i, i<m → ¬pred i := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i<n ∧ pred i
    · obtain ⟨i, hin, hi⟩ := e
      obtain ⟨m, hm, hp, hfirst⟩ := ih i hin hi
      exact ⟨m, by omega, hp, hfirst⟩
    · exact ⟨n, by omega, hn, fun i hi h => e ⟨i,hi,h⟩⟩

private theorem white_flip {a x : Column} {p : Nat} (ha : PeriodFrom a 0 p)
    (step : ∀ t, x (t+1) = xor (a t) (x t)) (loss : ¬PeriodFrom x 0 p) :
    ∀ t, x (t+p) = !(x t) := by
  have same : x p ≠ x 0 := by
    intro e
    apply loss
    intro t _
    induction t with
    | zero => simpa using e
    | succ t ih =>
      rw [show t+1+p=(t+p)+1 by omega, step (t+p), step t,ha t (by omega),ih (by omega)]
  intro t
  induction t with
  | zero => cases hp : x p <;> cases h : x 0 <;> simp_all
  | succ t ih =>
    rw [show t+1+p=(t+p)+1 by omega,step (t+p),step t,ha t (by omega),ih]
    cases a t <;> cases x t <;> rfl

/-- Beyond any already settled pointed prefix, the first loss of its common
clock occurs immediately after a permanently white wheel. The next column
is antiperiodic at that clock, at every tick including the marked phase. -/
theorem first_clock_loss {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    (recurrent : ∀ j, ∃ q, 0<q ∧ PeriodFrom (d j) 0 q)
    {p m : Nat} (hp : 0<p) (hm : 1≤m)
    (hprefix : ∀ i, i≤m → PeriodFrom (d i) 0 p) :
    ∃ j, m≤j ∧ j+1 ≤ 2^p*2^p+1 ∧
      (∀ i, i≤j → PeriodFrom (d i) 0 p) ∧
      (∀ t, d j t=false) ∧ (∀ t, d (j+1) (t+p) = !(d (j+1) t)) := by
  classical
  obtain ⟨n, hn, bad⟩ := escapes_clock hd h0 hp
  obtain ⟨k, hkn, hk, first⟩ := first_at (fun i => ¬PeriodFrom (d i) 0 p) n bad
  have good : ∀ i, i<k → PeriodFrom (d i) 0 p := fun i hi => Classical.not_not.mp (first i hi)
  have hmk : m<k := by
    by_cases h : k≤m
    · exact False.elim (hk (hprefix k h))
    · omega
  obtain ⟨i, rfl⟩ : ∃ i, k=i+2 := ⟨k-2, by omega⟩
  have white : ∀ t, d (i+1) t=false := by
    intro t
    cases h : d (i+1) t with
    | false => rfl
    | true =>
      obtain ⟨q,hq,hperiod⟩ := recurrent (i+2)
      exact False.elim (hk (reset_inherits (hd.2.2 i) (good i (by omega))
        (good (i+1) (by omega)) hperiod hq (Nat.zero_le t) h))
  refine ⟨i+1,by omega,by omega,fun j hj => good j (by omega),white,?_⟩
  apply white_flip (good i (by omega)) _ hk
  intro t
  simpa only [white,Bool.false_or] using hd.2.2 i t

/-- A white wheel and a black wheel two places deeper occur beyond any cutoff.
The common-prefix clock hypothesis is satisfied by the pointed cycle systems. -/
theorem unbounded_anchors {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    (clocks : ∀ m, ∃ p, 0<p ∧ ∀ i, i≤m → PeriodFrom (d i) 0 p) (lo : Nat) :
    ∃ j, lo≤j ∧ (∀ t, d j t=false) ∧ (∀ t, d (j+2) t=true) := by
  have recurrent : ∀ j, ∃ p, 0<p ∧ PeriodFrom (d j) 0 p := by
    intro j
    obtain ⟨p,hp,h⟩ := clocks j
    exact ⟨p,hp,h j (by omega)⟩
  obtain ⟨p,hp,hprefix⟩ := clocks (lo+1)
  obtain ⟨j,hj,_,_,hw,anti⟩ := first_clock_loss hd h0 recurrent hp (by omega : 1≤lo+1) hprefix
  have blackTick : ∃ t, d (j+1) t=true := by
    cases h : d (j+1) 0 with
    | true => exact ⟨0,h⟩
    | false => exact ⟨0+p,by rw [anti 0,h]; rfl⟩
  obtain ⟨t,ht⟩ := blackTick
  have latch : ∀ k, d (j+2) (t+1+k)=true := by
    intro k
    induction k with
    | zero => simp [hd.2.2,hw,ht]
    | succ k ih =>
      rw [show t+1+(k+1)=(t+1+k)+1 by omega,hd.2.2,hw,ih]; simp
  obtain ⟨q,hq,hper⟩ := recurrent (j+2)
  refine ⟨j,by omega,hw,?_⟩
  intro u
  have le : t+1 ≤ (t+1)*q := by
    simpa using Nat.mul_le_mul_left (t+1) (show 1≤q by omega)
  have e := latch (u+(t+1)*q-(t+1))
  rw [show t+1+(u+(t+1)*q-(t+1))=u+(t+1)*q by omega, period_mul hper _ u (by omega)] at e
  exact e

end Rule30Submission.Rule30RootedWhiteReturns

/- Rule30RecurrentStrip (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30RecurrentStrip
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
open Rule30Submission.Rule30RootedWhiteReturns
def Clock (d : Nat → Column) (m p : Nat) := ∀ i, i ≤ m → PeriodFrom (d i) 0 p

private theorem divides_clock {d m p q} (hp : 0 < p) (h : Clock d m p)
    (least : ∀ r, 0 < r → Clock d m r → p ≤ r) (other : Clock d m q) : p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : q%p = 0
  · exact hz
  have hr : Clock d m (q%p) := by
    intro i hi t ht
    have e := period_mul (h i hi) (q/p) (t + q%p) (by omega)
    have split : q%p + q/p*p = q := by simpa [Nat.mul_comm] using Nat.mod_add_div q p
    rw [Nat.add_assoc, split] at e
    exact e.symm.trans (other i hi t ht)
  have := least (q%p) (by omega) hr
  have := Nat.mod_lt q hp
  omega

/-- The least positive common period through each wheel is a power of two. -/
theorem dyadic_prefix_clock {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true)
    (recurrent : ∀ i, ∃ q, 0 < q ∧ PeriodFrom (d i) 0 q) (m : Nat) :
    ∃ e, Clock d m (2^e) ∧ ∀ q, 0 < q → Clock d m q → 2^e ≤ q := by
  have edge (t : Nat) : d 0 t = true := by
    induction t with
    | zero => exact h0
    | succ t ih => exact (hd.1 t).trans ih
  have front (t : Nat) : d 1 t = true := by
    obtain ⟨q,hq,per⟩ := recurrent 1
    obtain ⟨u, hu⟩ : ∃ u, t+q=u+1 := ⟨t+q-1, by omega⟩
    rw [← per t (by omega), hu, hd.2.1, edge, Bool.true_or]
  induction m with
  | zero =>
    refine ⟨0, ?_, fun _ hq _ => hq⟩
    intro i hi t _
    have h : i=0 := by omega
    simp [h, edge]
  | succ m ih =>
    by_cases hm : m=0
    · subst m
      refine ⟨0, ?_, fun _ hq _ => hq⟩
      intro i hi t _
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [edge, front]
    obtain ⟨e, cp, least⟩ := ih
    let p := 2^e
    have hp : 0 < p := Nat.two_pow_pos _
    by_cases inherit : PeriodFrom (d (m+1)) 0 p
    · refine ⟨e, ?_, fun q hq cq => least q hq (fun i hi => cq i (by omega))⟩
      intro i hi
      by_cases h : i=m+1
      · exact h ▸ inherit
      · exact cp i (by omega)
    obtain ⟨j,hmj,_,cj,_,anti⟩ := first_clock_loss hd h0 recurrent hp (by omega : 1≤m) cp
    have hj : j=m := by
      by_cases hu : m+1≤j
      · exact (inherit (cj _ hu)).elim
      · omega
    subst j
    refine ⟨e+1, ?_, ?_⟩
    · intro i hi t ht
      change d i (t + 2^(e+1)) = d i t
      rw [Nat.pow_succ, ← show p = 2^e from rfl, show t+p*2=t+p+p by omega]
      by_cases last : i=m+1
      · simp [last, anti]
      · rw [cp i (by omega) (t+p) (by omega), cp i (by omega) t ht]
    · intro q hq cq
      have dq := divides_clock hp cp least (fun i hi => cq i (by omega))
      obtain ⟨k,hk⟩ := dq
      have hne : q ≠ p := by
        rintro rfl
        exact inherit (cq _ (by omega))
      have hk2 : 2 ≤ k := by
        by_cases k0 : k=0
        · simp [k0] at hk; omega
        by_cases k1 : k=1
        · simp [k1] at hk; contradiction
        omega
      rw [Nat.pow_succ, hk]
      exact Nat.mul_le_mul_left p hk2

/-- A closed run at a single tick, including both white endpoints. -/
def Reset (r : Nat → Bool) (j n : Nat) : Prop :=
  n % 3 = 1 ∧ r j = false ∧ (∀ k, k < n → r (j+1+k) = true) ∧ r (j+1+n) = false

end Rule30Submission.Rule30RecurrentStrip

/- Rule30RelaxedWindows (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30RelaxedWindows

open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals
open Rule30Submission.Rule30RecurrentStrip (Clock Reset dyadic_prefix_clock)
open Rule30Submission.Rule30RootedWhiteReturns (Column first_clock_loss unbounded_anchors)
abbrev PrefixClocks (d : Nat → Column) := ∀ m, ∃ p, 0 < p ∧ Clock d m p
def White (d : Nat → Column) (a : Nat) := ∀ t, d a t = false

/-- The least prefix clock is p = 2^e through a. The next column flips at p,
so a + 1 is the first wheel at which that clock fails. -/
structure FirstLoss (d : Nat → Column) (a e : Nat) : Prop where
  clock : Clock d a (2^e)
  least : ∀ q, 0 < q → Clock d a q → 2^e ≤ q
  white : White d a
  flip : ∀ t, d (a+1) (t+2^e) = !(d (a+1) t)

def NextWhite (d : Nat → Column) (a b : Nat) :=
  a < b ∧ White d b ∧ ∀ i, a < i → i < b → ¬ White d i

/-- Both ends of the closed run belong to the window at the same tick s. -/
def Catch (d : Nat → Column) (a c s : Nat) :=
  ∃ j n, a ≤ j ∧ j+1+n ≤ c ∧ Reset (fun i => d i s) j n

theorem exists_next_white {d : Nat → Column} (hd : Recurrence d)
    (h0 : d 0 0 = true) (clocks : PrefixClocks d) (a : Nat) :
    ∃ b, NextWhite d a b := by
  obtain ⟨b, hab, white, black⟩ := unbounded_anchors hd h0 clocks (a+1)
  clear black
  change White d b at white
  classical
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases earlier : ∃ i, a < i ∧ i < b ∧ White d i
    · obtain ⟨i, hai, hib, hi⟩ := earlier
      exact ih i hib hai hi
    · exact ⟨b, hab, white, fun i hai hib hi => earlier ⟨i, hai, hib, hi⟩⟩

theorem firstLoss_cascade_and_immediate_catch {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) :
    (∀ t, d (a + 2) t = true) ∧ (∀ t, d (a + 3) (t + 1) = !(d (a + 1) t)) ∧ a + 4 ≤ b ∧
    (∀ t, d (a + 1) t = true → d (a + 1) (t + 1) = false → Catch d a b (t + 1)) ∧
    (∃ s, 1 ≤ s ∧ s ≤ 2 ^ (e + 1) ∧ Catch d a b s) ∧
    (∀ t, d (a + 1) t = true → d (a + 4) (t + 2) = !(d (a + 4) (t + 1))) := by
  have hex_t : ∃ t1, d (a + 1) t1 = true := by
    cases h0 : d (a + 1) 0 with
    | true => exact ⟨0, h0⟩
    | false => exact ⟨2 ^ e, by have hf := loss.flip 0; simp [h0] at hf; exact hf⟩
  have hex_f : ∃ t0, d (a + 1) t0 = false := by
    cases h0 : d (a + 1) 0 with
    | false => exact ⟨0, h0⟩
    | true => exact ⟨2 ^ e, by have hf := loss.flip 0; simp [h0] at hf; exact hf⟩
  have hcol2 : ∀ t, d (a + 2) t = true := by
    obtain ⟨t1, ht1⟩ := hex_t
    have hstep : ∀ s, d (a + 2) (s + 1) = (d (a + 1) s || d (a + 2) s) := fun s => by
      rw [hd.2.2 a s, loss.white s]; cases d (a + 1) s || d (a + 2) s <;> rfl
    have hstay : ∀ k, d (a + 2) (t1 + 1 + k) = true := by
      intro k; induction k with
      | zero => simp [hstep t1, ht1]
      | succ k ih => rw [show t1 + 1 + (k + 1) = (t1 + 1 + k) + 1 by omega, hstep, ih, Bool.or_true]
    obtain ⟨p, hp, hcp⟩ := clocks (a + 2)
    intro t
    have hm := period_mul (hcp (a + 2) (Nat.le_refl _)) (t1 + 1) t (Nat.zero_le t)
    have hp1 : t1 + 1 ≤ (t1 + 1) * p := by simpa using Nat.mul_le_mul_left (t1 + 1) hp
    have htr := hstay (t + (t1 + 1) * p - (t1 + 1))
    rw [show t1 + 1 + (t + (t1 + 1) * p - (t1 + 1)) = t + (t1 + 1) * p by omega] at htr
    exact hm.symm.trans htr
  have hcol3 : ∀ t, d (a + 3) (t + 1) = !(d (a + 1) t) := fun t => by
    rw [show a + 3 = (a + 1) + 2 by omega, hd.2.2 (a + 1) t, hcol2 t, Bool.true_or]
    cases d (a + 1) t <;> rfl
  have hb4 : a + 4 ≤ b := by
    have hlt := hab.1; have hbw := hab.2.1
    have h1 : b ≠ a + 1 := fun h => by
      subst h; obtain ⟨t1, ht1⟩ := hex_t; exact absurd ((hbw t1).symm.trans ht1) (by decide)
    have h2 : b ≠ a + 2 := fun h => by
      subst h; exact absurd ((hbw 0).symm.trans (hcol2 0)) (by decide)
    have h3 : b ≠ a + 3 := fun h => by
      subst h; obtain ⟨t0, ht0⟩ := hex_f; have hc := hcol3 t0; rw [ht0] at hc
      exact absurd ((hbw (t0 + 1)).symm.trans hc) (by decide)
    omega
  have hc10 : ∀ t, d (a + 1) t = true → d (a + 1) (t + 1) = false → Catch d a b (t + 1) := by
    intro t ht0 ht1
    refine ⟨a + 1, 1, by omega, by omega, ⟨by decide, ht1, ?_, ?_⟩⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only
      rw [show a + 1 + 1 + 0 = a + 2 by omega]
      exact hcol2 (t + 1)
    · dsimp only
      rw [show a + 1 + 1 + 1 = a + 3 by omega, hcol3 t, ht0]
      rfl
  have hex_tr : ∀ m u, 0 < m → d (a + 1) u = true → d (a + 1) (u + m) = false →
      ∃ t, u ≤ t ∧ t < u + m ∧ d (a + 1) t = true ∧ d (a + 1) (t + 1) = false := by
    intro m; induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro u _ hu hum
      cases hn : d (a + 1) (u + 1) with
      | false => exact ⟨u, by omega, by omega, hu, hn⟩
      | true =>
        cases m with
        | zero => exact absurd (hn.symm.trans hum) (by decide)
        | succ m' =>
          have hum' : d (a + 1) ((u + 1) + (m' + 1)) = false := by
            rw [show (u + 1) + (m' + 1) = u + (m' + 1 + 1) by omega]; exact hum
          obtain ⟨t, h1, h2, h3, h4⟩ := ih (u + 1) (by omega) hn hum'
          exact ⟨t, by omega, by omega, h3, h4⟩
  have hex_c : ∃ s, 1 ≤ s ∧ s ≤ 2 ^ (e + 1) ∧ Catch d a b s := by
    have hP : 0 < 2 ^ e := Nat.two_pow_pos e
    have hp2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
    cases h0 : d (a + 1) 0 with
    | true =>
      have hf : d (a + 1) (0 + 2 ^ e) = false := by
        rw [Nat.zero_add]; have := loss.flip 0; simp [h0] at this; exact this
      obtain ⟨t, _, hlt, ht_t, ht_f⟩ := hex_tr (2 ^ e) 0 hP h0 hf
      exact ⟨t + 1, by omega, by omega, hc10 t ht_t ht_f⟩
    | false =>
      have htP : d (a + 1) (2 ^ e) = true := by have := loss.flip 0; simp [h0] at this; exact this
      have hf2 : d (a + 1) (2 ^ e + 2 ^ e) = false := by have := loss.flip (2 ^ e); simp [htP] at this; exact this
      obtain ⟨t, _, hlt, ht_t, ht_f⟩ := hex_tr (2 ^ e) (2 ^ e) hP htP hf2
      exact ⟨t + 1, by omega, by omega, hc10 t ht_t ht_f⟩
  refine ⟨hcol2, hcol3, hb4, hc10, hex_c, fun t ht => ?_⟩
  have hc3 := hcol3 t; rw [ht] at hc3
  rw [show a + 4 = (a + 2) + 2 by omega, hd.2.2 (a + 2) (t + 1), hcol2 (t + 1), hc3]
  cases d (a + 4) (t + 1) <;> rfl

end Rule30Submission.Rule30RelaxedWindows

/- Rule30DoublingLanes (Quint and Gemini), kit ef77d0f. The declarations this proof uses. -/
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace Rule30Submission.Rule30DoublingLanes

open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals
open Rule30Submission.Rule30RecurrentStrip (Clock Reset)
open Rule30Submission.Rule30RootedWhiteReturns (Column)
open Rule30Submission.Rule30RelaxedWindows
open Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes (band pat yFree pat_spec pats_getD pack testBit_pack pack_lt getD_tail headD_eq)
theorem period_mul_add (f : Column) {p : Nat} (hp : PeriodFrom f 0 p) :
    ∀ k t, f (t + k * p) = f t
  | 0, t => by simp
  | k + 1, t => by
    rw [show t + (k + 1) * p = (t + k * p) + p by rw [Nat.succ_mul]; omega,
        hp _ (Nat.zero_le _), period_mul_add f hp k t]

theorem period_next_of_nonwhite {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {i L : Nat} (hp0 : PeriodFrom (d i) 0 L) (hp1 : PeriodFrom (d (i + 1)) 0 L)
    (hnw : ¬ White d (i + 1)) : PeriodFrom (d (i + 2)) 0 L := by
  have ⟨t0, ht0⟩ : ∃ t0, d (i + 1) t0 = true := by
    refine Classical.byContradiction fun h => hnw fun t => ?_
    cases hb : d (i + 1) t
    · rfl
    · exact absurd ⟨t, hb⟩ h
  have htail : ∀ u, d (i + 2) (t0 + 1 + u + L) = d (i + 2) (t0 + 1 + u) := by
    intro u
    induction u with
    | zero =>
      simp only [Nat.add_zero]
      rw [show t0 + 1 + L = (t0 + L) + 1 by omega, hd.2.2 i (t0 + L), hd.2.2 i t0,
          hp0 t0 (Nat.zero_le _), hp1 t0 (Nat.zero_le _), ht0]
      simp
    | succ u ih =>
      rw [show t0 + 1 + (u + 1) + L = (t0 + 1 + u + L) + 1 by omega,
          show t0 + 1 + (u + 1) = (t0 + 1 + u) + 1 by omega,
          hd.2.2 i (t0 + 1 + u + L), hd.2.2 i (t0 + 1 + u),
          hp0 (t0 + 1 + u) (Nat.zero_le _), hp1 (t0 + 1 + u) (Nat.zero_le _), ih]
  obtain ⟨q, hq, hcq⟩ := clocks (i + 2)
  have hp2q : PeriodFrom (d (i + 2)) 0 q := hcq (i + 2) (Nat.le_refl _)
  intro t _
  have hge : t0 + 1 ≤ t + (t0 + 1) * q := by
    have : 1 * (t0 + 1) ≤ q * (t0 + 1) := Nat.mul_le_mul_right (t0 + 1) hq
    rw [Nat.one_mul, Nat.mul_comm] at this; omega
  have h1 := period_mul_add (d (i + 2)) hp2q (t0 + 1) t
  have h2 := period_mul_add (d (i + 2)) hp2q (t0 + 1) (t + L)
  have h3 := htail (t + (t0 + 1) * q - (t0 + 1))
  rw [show t0 + 1 + (t + (t0 + 1) * q - (t0 + 1)) = t + (t0 + 1) * q by omega] at h3
  rw [show t + L + (t0 + 1) * q = t + (t0 + 1) * q + L by omega] at h2
  exact h2.symm.trans (h3.trans h1)

/-- Every wheel in a white-to-white interval `[a, b]` inherits any temporal period of `d (a + 1)`. -/
theorem period_between_whites {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b L : Nat} (hwa : White d a) (hp1 : PeriodFrom (d (a + 1)) 0 L) (hab : NextWhite d a b) :
    ∀ i, a ≤ i → i ≤ b → PeriodFrom (d i) 0 L := by
  suffices h : ∀ k, a + k ≤ b → PeriodFrom (d (a + k)) 0 L by
    intro i hai hib
    simpa [show a + (i - a) = i by omega] using h (i - a) (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | k
    · intro t _; simp [hwa t, hwa (t + L)]
    · exact hp1
    · by_cases heq : a + (k + 2) = b
      · rw [heq]; intro t _; simp [hab.2.1 t, hab.2.1 (t + L)]
      · exact period_next_of_nonwhite hd clocks
          (ih k (by omega) (by omega)) (ih (k + 1) (by omega) (by omega))
          (hab.2.2 (a + k + 1) (by omega) (by omega))

end Rule30Submission.Rule30DoublingLanes

/- Rule30FirstLossBounds (Quint and Gemini), kit ef77d0f, revised. The declarations this proof uses. -/
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

namespace Rule30Submission.Rule30FirstLossBounds

open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals
open Rule30Submission.Rule30RecurrentStrip (Clock Reset)
open Rule30Submission.Rule30RootedWhiteReturns (Column)
open Rule30Submission.Rule30RelaxedWindows
open Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes (band pack testBit_pack pack_lt)
open Rule30Submission.Rule30DoublingLanes (period_mul_add period_between_whites)
def backCol (x : Column) : Nat → Column
  | 0 => fun _ => false
  | 1 => x
  | k + 2 => fun t => xor (backCol x k (t + 1)) (backCol x (k + 1) t || backCol x k t)

theorem backCol_eq_strip {d : Nat → Column} (hd : Recurrence d) {b : Nat}
    (hwb : White d b) :
    ∀ k, k ≤ b → ∀ t, d (b - k) t = backCol (d (b - 1)) k t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkb t
    rcases k with _ | _ | k
    · simpa [backCol] using hwb t
    · rfl
    · have hstep := hd.2.2 (b - (k + 2)) t
      rw [show b - (k + 2) + 2 = b - k by omega,
          show b - (k + 2) + 1 = b - (k + 1) by omega] at hstep
      have hcancel : d (b - (k + 2)) t =
          xor (d (b - k) (t + 1)) (d (b - (k + 1)) t || d (b - k) t) := by
        rw [hstep]; cases d (b - (k + 2)) t <;> cases (d (b - (k + 1)) t || d (b - k) t) <;> rfl
      rw [hcancel, ih k (by omega) (by omega) (t + 1), ih (k + 1) (by omega) (by omega) t, ih k (by omega) (by omega) t]
      rfl

def win (x : Column) (m t : Nat) : Nat := pack (fun j => x (t + j)) m

theorem win_lt (x : Column) (m t : Nat) : win x m t < 2 ^ m := pack_lt _ _

theorem win_mod (x : Column) (m t : Nat) : win x (m + 1) t % 2 ^ m = win x m t := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, win, win, testBit_pack, testBit_pack]
  by_cases hi : i < m
  · simp [hi, show i < m + 1 by omega]
  · simp [hi]

theorem win_div (x : Column) (m t : Nat) : win x (m + 1) t / 2 = win x m (t + 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show win x (m + 1) t / 2 = win x (m + 1) t >>> 1 from (Nat.shiftRight_eq_div_pow _ 1).symm,
      Nat.testBit_shiftRight, win, win, testBit_pack, testBit_pack]
  by_cases hi : i < m
  · simp [hi, show 1 + i < m + 1 by omega, show t + (1 + i) = t + 1 + i by omega]
  · simp [hi, show ¬ (1 + i < m + 1) by omega]

theorem win_top (x : Column) (m t : Nat) : (win x (m + 1) t).testBit m = x (t + m) := by
  rw [win, testBit_pack]; simp

def backPolys : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (fun _ => false, fun _ => false)
  | m + 1 =>
    let p := backPolys m
    let ep' := fun w =>
      xor (p.1 (w / 2)) (xor (w.testBit m) (p.2 (w % 2 ^ m)) || p.1 (w % 2 ^ m))
    let op' := fun w =>
      xor (p.2 (w / 2)) (ep' w || xor (w.testBit m) (p.2 (w % 2 ^ m)))
    (ep', op')

theorem backPolys_spec : ∀ m : Nat,
    (backPolys m).1 0 = false ∧ (backPolys m).2 0 = false ∧
    (∀ x t, backCol x (2 * m) t = (backPolys m).1 (win x m t)) ∧
    (∀ x t, backCol x (2 * m + 1) t = xor (x (t + m)) ((backPolys m).2 (win x m t)))
  | 0 => ⟨rfl, rfl, fun _ _ => rfl, fun x t => by simp [backCol, backPolys]⟩
  | m + 1 => by
    obtain ⟨he0, ho0, he, ho⟩ := backPolys_spec m
    have he0' : (backPolys (m + 1)).1 0 = false := by
      simp [backPolys, he0, ho0]
    have ho0' : (backPolys (m + 1)).2 0 = false := by
      simp [backPolys, he0, ho0]
    refine ⟨he0', ho0', fun x t => ?_, fun x t => ?_⟩
    · show backCol x (2 * m + 2) t = _
      dsimp only [backCol, backPolys]
      rw [he x (t + 1), ho x t, he x t, win_div, win_mod, win_top]
    · show backCol x (2 * m + 1 + 2) t = _
      have he_next : backCol x (2 * m + 2) t = (backPolys (m + 1)).1 (win x (m + 1) t) := by
        dsimp only [backCol, backPolys]
        rw [he x (t + 1), ho x t, he x t, win_div, win_mod, win_top]
      change xor (backCol x (2 * m + 1) (t + 1)) (backCol x (2 * m + 2) t || backCol x (2 * m + 1) t) = _
      rw [ho x (t + 1), he_next, ho x t]
      dsimp only [backPolys]
      rw [win_div, win_mod, win_top, show t + 1 + m = t + (m + 1) by omega]
      exact Bool.xor_assoc _ _ _

theorem exists_collision : ∀ (N : Nat) (f : Nat → Nat),
    (∀ i, i ≤ N → f i < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, f, hf => by
    by_cases hhit : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, N + 1, by omega, Nat.le_refl _, heq⟩
    · let g : Nat → Nat := fun i => if f i < f (N + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ N → g i < N := by
        intro i hi
        have hne : f i ≠ f (N + 1) := fun heq => hhit ⟨i, hi, heq⟩
        have h1 := hf i (by omega)
        have h2 := hf (N + 1) (Nat.le_refl _)
        dsimp only [g]; split <;> omega
      obtain ⟨i, j, hij, hjN, hgij⟩ := exists_collision N g hg
      have hnei : f i ≠ f (N + 1) := fun heq => hhit ⟨i, by omega, heq⟩
      have hnej : f j ≠ f (N + 1) := fun heq => hhit ⟨j, hjN, heq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      dsimp only [g] at hgij; split at hgij <;> split at hgij <;> omega

theorem period_gcd (f : Column) : ∀ a b : Nat,
    PeriodFrom f 0 a → PeriodFrom f 0 b → PeriodFrom f 0 (Nat.gcd a b) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa [Nat.gcd_zero_left] using hb
    · rw [Nat.gcd_rec]
      have hmod : PeriodFrom f 0 (b % a) := fun t _ => by
        have h1 := period_mul_add f ha (b / a) (t + b % a)
        rw [show t + b % a + b / a * a = t + (b % a + a * (b / a)) by rw [Nat.mul_comm]; omega,
            Nat.mod_add_div b a, hb t (Nat.zero_le _)] at h1
        exact h1.symm
      exact ih (b % a) (Nat.mod_lt b (by omega)) a hmod ha

theorem odd_dvd_two_pow {g : Nat} (hg1 : g % 2 = 1) : ∀ m : Nat, g ∣ 2 ^ m → g = 1
  | 0, hdvd => Nat.eq_one_of_dvd_one hdvd
  | m + 1, ⟨u, hu⟩ => by
    have hmul0 : (g * u) % 2 = 0 := by rw [← hu, Nat.pow_succ]; omega
    rw [Nat.mul_mod, hg1] at hmul0
    have hu0 : u % 2 = 0 := by rcases Nat.mod_two_eq_zero_or_one u with h | h <;> rw [h] at hmul0 <;> omega
    have hu_eq : u = 2 * (u / 2) := by omega
    have hdvd' : g ∣ 2 ^ m := by
      refine ⟨u / 2, ?_⟩
      rw [hu_eq, Nat.pow_succ] at hu
      have : 2 * 2 ^ m = 2 * (g * (u / 2)) := by
        calc 2 * 2 ^ m = 2 ^ m * 2 := Nat.mul_comm _ _
        _ = g * (2 * (u / 2)) := hu
        _ = 2 * (g * (u / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm g 2, Nat.mul_assoc]
      omega
    exact odd_dvd_two_pow hg1 m hdvd'

theorem dvd_two_pow_pred : ∀ (k : Nat) {g : Nat}, g ∣ 2 ^ (k + 1) → g < 2 ^ (k + 1) → g ∣ 2 ^ k
  | 0, g, hdvd, hlt => by
    rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1
    · have hg_zero : g = 0 := by omega
      subst hg_zero; obtain ⟨c, hc⟩ := hdvd; simp at hc
    · have hg_one := odd_dvd_two_pow hg1 1 hdvd
      subst hg_one; exact Nat.one_dvd _
  | k + 1, g, hdvd, hlt => by
    rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1
    · let g' := g / 2
      have hg_eq : g = 2 * g' := by omega
      obtain ⟨c, hc⟩ := hdvd
      have hdvd' : g' ∣ 2 ^ (k + 1) := by
        refine ⟨c, ?_⟩
        have : 2 * 2 ^ (k + 1) = 2 * (g' * c) := by
          calc 2 * 2 ^ (k + 1) = 2 ^ (k + 1) * 2 := Nat.mul_comm _ _
          _ = 2 ^ (k + 2) := (Nat.pow_succ _ _).symm
          _ = (2 * g') * c := by rw [← hg_eq]; exact hc
          _ = 2 * (g' * c) := Nat.mul_assoc _ _ _
        omega
      have hlt' : g' < 2 ^ (k + 1) := by
        have : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ _ _
        omega
      obtain ⟨d, hd⟩ := dvd_two_pow_pred k hdvd' hlt'
      exact ⟨d, by rw [hg_eq, Nat.pow_succ, hd, Nat.mul_assoc, Nat.mul_comm d 2, ← Nat.mul_assoc, Nat.mul_comm g' 2]⟩
    · have hg_one := odd_dvd_two_pow hg1 (k + 2) hdvd
      subst hg_one; exact Nat.one_dvd _

theorem backCol_period (x : Column) {p : Nat} (hp : PeriodFrom x 0 p) :
    ∀ k, PeriodFrom (backCol x k) 0 p := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · intro _ _; rfl
    · exact hp
    · intro t _
      dsimp only [backCol]
      rw [show t + p + 1 = t + 1 + p by omega,
          ih k (by omega) (t + 1) (Nat.zero_le _),
          ih (k + 1) (by omega) t (Nat.zero_le _),
          ih k (by omega) t (Nat.zero_le _)]

/-- **Universal Odd White-Gap Lower Bound:** on any `FirstLoss d a e` strip with `NextWhite d a b`,
if `b - a` is odd, then `2 * e + 5 ≤ b - a` (sharp at `e = 0`, where `b - a = 5`). -/
theorem odd_gap_ge_two_mul_add_five {d : Nat → Column} (hd : Recurrence d)
    (clocks : PrefixClocks d) {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b)
    (hodd : (b - a) % 2 = 1) : 2 * e + 5 ≤ b - a := by
  obtain ⟨m, hm_eq⟩ : ∃ m, b - a = 2 * m + 1 := ⟨(b - a) / 2, by omega⟩
  let x := d (b - 1)
  have hL : 0 < 2 * 2 ^ e := by have := Nat.two_pow_pos e; omega
  have hp1_L : PeriodFrom (d (a + 1)) 0 (2 * 2 ^ e) := fun t _ => by
    rw [show t + 2 * 2 ^ e = t + 2 ^ e + 2 ^ e by omega, loss.flip, loss.flip, Bool.not_not]
  have hx_L : PeriodFrom x 0 (2 * 2 ^ e) :=
    period_between_whites hd clocks loss.white hp1_L hab (b - 1) (by omega) (by omega)
  have hback_zero : ∀ t, backCol x (2 * m + 1) t = false := fun t => by
    have h := backCol_eq_strip hd hab.2.1 (2 * m + 1) (by omega) t
    rw [show b - (2 * m + 1) = a by omega, loss.white t] at h
    exact h.symm
  obtain ⟨he0, ho0, he_spec, ho_spec⟩ := backPolys_spec m
  let op := (backPolys m).2
  have hfsr : ∀ t, x (t + m) = op (win x m t) := fun t => by
    have h := (ho_spec x t).symm.trans (hback_zero t)
    dsimp only [op] at h ⊢
    generalize hb1 : x (t + m) = b1 at h ⊢
    generalize hb2 : (backPolys m).2 (win x m t) = b2 at h ⊢
    cases b1 <;> cases b2 <;> simp at h ⊢
  -- Rule out m = 0 (since b = a + 1 would make d(a+1) = d(b) white, contradicting loss.flip)
  rcases m with _ | m'
  · exfalso
    have hb_eq : b = a + 1 := by omega
    have hw1 : d (a + 1) 0 = false ∧ d (a + 1) (0 + 2 ^ e) = false := by
      rw [← hb_eq]; exact ⟨hab.2.1 0, hab.2.1 _⟩
    have hf := loss.flip 0
    rw [hw1.1, hw1.2] at hf; exact absurd hf (by decide)
  · let m := m' + 1
    have hstep_congr : ∀ t1 t2, win x m t1 = win x m t2 → win x m (t1 + 1) = win x m (t2 + 1) := by
      intro t1 t2 heq
      apply Nat.eq_of_testBit_eq; intro j
      rw [win, win, testBit_pack, testBit_pack]
      by_cases hj : j < m
      · simp only [hj, decide_true, Bool.true_and]
        by_cases hj1 : j + 1 < m
        · have hb := congrArg (fun v => v.testBit (j + 1)) heq
          simpa [win, testBit_pack, hj1, show t1 + (j + 1) = t1 + 1 + j by omega,
            show t2 + (j + 1) = t2 + 1 + j by omega] using hb
        · have hjm : j = m' := by omega
          rw [hjm, show t1 + 1 + m' = t1 + m by omega, show t2 + 1 + m' = t2 + m by omega,
              hfsr t1, hfsr t2, heq]
      · simp [hj]
    -- Show `win x m t ≠ 0` for all `t` (otherwise `x` becomes all `false` from `t` onward, hence globally)
    have hwin_pos : ∀ t, 0 < win x m t := by
      intro t0
      refine Classical.byContradiction fun hle => ?_
      have hw0 : win x m t0 = 0 := by omega
      have hall0 : ∀ u, win x m (t0 + u) = 0 := by
        intro u; induction u with
        | zero => simpa using hw0
        | succ u ih =>
          rw [show t0 + (u + 1) = (t0 + u) + 1 by omega]
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.zero_testBit, win, testBit_pack]
          by_cases hj : j < m
          · simp only [hj, decide_true, Bool.true_and]
            by_cases hj1 : j + 1 < m
            · have hb := congrArg (fun v => v.testBit (j + 1)) ih
              simpa [win, testBit_pack, hj1, show t0 + u + (j + 1) = t0 + u + 1 + j by omega] using hb
            · have hjm : j = m' := by omega
              rw [hjm, show t0 + u + 1 + m' = t0 + u + m by omega, hfsr (t0 + u), ih]; exact ho0
          · simp [hj]
      have hx_false : ∀ t, x t = false := fun t => by
        have hge : t0 ≤ t + t0 * (2 * 2 ^ e) := by
          have : 1 ≤ 2 * 2 ^ e := hL
          have := Nat.mul_le_mul_left t0 this; omega
        rw [← period_mul_add x hx_L t0 t]
        have hb := congrArg (fun v => v.testBit 0) (hall0 (t + t0 * (2 * 2 ^ e) - t0))
        rw [Nat.zero_testBit, win, testBit_pack] at hb
        simp only [show 0 < m by omega, decide_true, Bool.true_and, Nat.add_zero] at hb
        rw [show t0 + (t + t0 * (2 * 2 ^ e) - t0) = t + t0 * (2 * 2 ^ e) by omega] at hb
        exact hb
      have hd1_false : ∀ t, d (a + 1) t = false := fun t => by
        rw [show a + 1 = b - 2 * m by omega, backCol_eq_strip hd hab.2.1 (2 * m) (by omega) t,
            he_spec x t]
        have hwx0 : win x m t = 0 := by
          apply Nat.eq_of_testBit_eq; intro j; simp [win, testBit_pack, hx_false]
        rw [hwx0]; exact he0
      have hf := loss.flip 0
      rw [hd1_false 0, hd1_false _] at hf; exact absurd hf (by decide)
    -- Pigeonhole on `2 ^ m - 1` nonzero states `win x m i - 1`
    have hN : ∀ i, i ≤ 2 ^ m - 1 → win x m i - 1 < 2 ^ m - 1 := fun i _ => by
      have h1 := hwin_pos i; have h2 := win_lt x m i; omega
    obtain ⟨i, j, hij, hj_le, heq_sub⟩ := exists_collision (2 ^ m - 1) (fun u => win x m u - 1) hN
    have heq_ij : win x m i = win x m j := by
      have := hwin_pos i; have := hwin_pos j; omega
    let p := j - i
    have hp_pos : 0 < p := by omega
    have hp_lt : p < 2 ^ m := by omega
    have htail_win : ∀ u, win x m (i + u + p) = win x m (i + u) := by
      intro u; induction u with
      | zero => simpa [p, show i + (j - i) = j by omega] using heq_ij.symm
      | succ u ih =>
        rw [show i + (u + 1) + p = (i + u + p) + 1 by omega,
            show i + (u + 1) = (i + u) + 1 by omega]
        exact hstep_congr _ _ ih
    have hx_p : PeriodFrom x 0 p := fun t _ => by
      have hge : i ≤ t + i * (2 * 2 ^ e) := by
        have := Nat.mul_le_mul_left i hL; omega
      have h1 := period_mul_add x hx_L i t
      have h2 := period_mul_add x hx_L i (t + p)
      have hw_eq := congrArg (fun v => v.testBit 0) (htail_win (t + i * (2 * 2 ^ e) - i))
      simp only [win, testBit_pack, show 0 < m by omega, decide_true, Bool.true_and, Nat.add_zero,
        show i + (t + i * (2 * 2 ^ e) - i) = t + i * (2 * 2 ^ e) by omega,
        show t + i * (2 * 2 ^ e) + p = t + p + i * (2 * 2 ^ e) by omega] at hw_eq
      exact h2.symm.trans (hw_eq.trans h1)
    let g := Nat.gcd p (2 ^ (e + 1))
    have hx_g : PeriodFrom x 0 g :=
      period_gcd x p (2 ^ (e + 1)) hx_p (by simpa [Nat.pow_succ, Nat.mul_comm] using hx_L)
    have hg_dvd : g ∣ 2 ^ (e + 1) := Nat.gcd_dvd_right p (2 ^ (e + 1))
    have hg_le : g ≤ p := Nat.le_of_dvd hp_pos (Nat.gcd_dvd_left p (2 ^ (e + 1)))
    by_cases hglt : g < 2 ^ (e + 1)
    · exfalso
      obtain ⟨c, hc⟩ := dvd_two_pow_pred e hg_dvd hglt
      have hx_2e : PeriodFrom x 0 (2 ^ e) := fun t _ => by
        rw [hc, Nat.mul_comm]; exact period_mul_add x hx_g c t
      have hd1_per := backCol_period x hx_2e (2 * m) 0 (Nat.zero_le _)
      have hd1_eq1 := backCol_eq_strip hd hab.2.1 (2 * m) (by omega) 0
      have hd1_eq2 := backCol_eq_strip hd hab.2.1 (2 * m) (by omega) (0 + 2 ^ e)
      rw [show b - 2 * m = a + 1 by omega] at hd1_eq1 hd1_eq2
      have hsame : d (a + 1) (0 + 2 ^ e) = d (a + 1) 0 :=
        hd1_eq2.trans (hd1_per.trans hd1_eq1.symm)
      rw [loss.flip 0] at hsame
      generalize hb0 : d (a + 1) 0 = b0 at hsame
      cases b0 <;> exact absurd hsame (by decide)
    · have hpow_lt : 2 ^ (e + 1) < 2 ^ m := by omega
      have he_lt_m : e + 1 < m := by
        refine Classical.byContradiction fun hge => ?_
        have : 2 ^ m ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega

noncomputable def bpack (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i acc => Bool.rec (motive := fun _ => Nat) acc (acc ||| (1 <<< i)) (f i)) n

theorem bpack_eq_pack (f : Nat → Bool) (n : Nat) : bpack f n = pack f n := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_pack]
  induction n with
  | zero =>
    change (0 : Nat).testBit j = (decide (j < 0) && f j)
    simp [Nat.zero_testBit]
  | succ n ih =>
    change (Bool.rec (motive := fun _ => Nat) (bpack f n) (bpack f n ||| (1 <<< n)) (f n)).testBit j =
      (decide (j < n + 1) && f j)
    cases hfn : f n
    · dsimp only
      rw [ih]
      by_cases hjn : j = n
      · subst hjn; simp [hfn]
      · by_cases hlt : j < n
        · simp [hlt, show j < n + 1 by omega]
        · simp [hlt, show ¬ (j < n + 1) by omega]
    · dsimp only
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hjn : j = n
      · subst hjn; simp [hfn]
      · simp only [show ¬ (n = j) from Ne.symm hjn, decide_false, Bool.or_false]
        by_cases hlt : j < n
        · simp [hlt, show j < n + 1 by omega]
        · simp [hlt, show ¬ (j < n + 1) by omega]

theorem testBit_bpack (f : Nat → Bool) (n i : Nat) :
    (bpack f n).testBit i = (decide (i < n) && f i) := by
  rw [bpack_eq_pack, testBit_pack]

def onesMask (n : Nat) : Nat := (1 <<< n) - 1

theorem testBit_onesMask (n i : Nat) : (onesMask n).testBit i = decide (i < n) := by
  rw [onesMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

noncomputable def backVecPair (w k : Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) (0, w)
    (fun _ p => (p.2, (p.1 >>> 1) ^^^ (p.2 ||| p.1))) k

theorem backVecPair_spec (x : Column) (R t : Nat) :
    ∀ k, (∀ j, (k = 0 ∨ j + (k - 1) / 2 ≤ R) →
            (backVecPair (win x (R + 1) t) k).1.testBit j = backCol x k (t + j)) ∧
         (∀ j, j + k / 2 ≤ R →
            (backVecPair (win x (R + 1) t) k).2.testBit j = backCol x (k + 1) (t + j))
  | 0 => ⟨fun j _ => by
            change (0 : Nat).testBit j = false
            exact Nat.zero_testBit j,
          fun j hj => by
            change (win x (R + 1) t).testBit j = x (t + j)
            rw [win, testBit_pack]; simp [show j < R + 1 by omega]⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := backVecPair_spec x R t k
    refine ⟨fun j hj => ih2 j (by omega), fun j hj => ?_⟩
    change (((backVecPair (win x (R + 1) t) k).1 >>> 1) ^^^
      ((backVecPair (win x (R + 1) t) k).2 ||| (backVecPair (win x (R + 1) t) k).1)).testBit j =
      backCol x (k + 2) (t + j)
    have hprev_shift : (backVecPair (win x (R + 1) t) k).1.testBit (1 + j) = backCol x k (t + j + 1) := by
      rcases k with _ | k'
      · change (0 : Nat).testBit (1 + j) = false; exact Nat.zero_testBit _
      · rw [ih1 (1 + j) (Or.inr (by omega)), show t + (1 + j) = t + j + 1 by omega]
    have hprev_cur : (backVecPair (win x (R + 1) t) k).1.testBit j = backCol x k (t + j) := by
      rcases k with _ | k'
      · exact ih1 j (Or.inl rfl)
      · exact ih1 j (Or.inr (by omega))
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or,
        hprev_shift, ih2 j (by omega), hprev_cur]
    rfl

theorem win_split_top (x : Column) (R t : Nat) :
    win x (R + 1) t = win x R t ∨ win x (R + 1) t = win x R t + 2 ^ R := by
  let w := win x (R + 1) t
  have hmod : w % 2 ^ R = win x R t := win_mod x R t
  have hlt : w < 2 ^ R * 2 := by rw [← Nat.pow_succ]; exact win_lt x (R + 1) t
  have hq_lt : w / 2 ^ R < 2 := Nat.div_lt_of_lt_mul hlt
  have hdm : 2 ^ R * (w / 2 ^ R) + w % 2 ^ R = w := Nat.div_add_mod w (2 ^ R)
  rcases hq : w / 2 ^ R with _ | _ | q'
  · left; rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm.trans hmod
  · right; rw [hq, Nat.mul_one, hmod] at hdm; omega
  · rw [hq] at hq_lt; omega

noncomputable def stepLive1 (R okMask live : Nat) : Nat :=
  bpack (fun u =>
    live.testBit u &&
    ((okMask.testBit u && live.testBit (u / 2)) ||
     (okMask.testBit (u + 2 ^ R) && live.testBit ((u + 2 ^ R) / 2))) &&
    ((okMask.testBit (2 * u) && live.testBit ((2 * u) % 2 ^ R)) ||
     (okMask.testBit (2 * u + 1) && live.testBit ((2 * u + 1) % 2 ^ R)))) (2 ^ R)

noncomputable def prune1 (R okMask n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (onesMask (2 ^ R))
    (fun _ acc => stepLive1 R okMask acc) n

theorem win_period (x : Column) {L : Nat} (hx : PeriodFrom x 0 L) (M t : Nat) :
    win x M (t + L) = win x M t := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [win, win, testBit_pack, testBit_pack]
  by_cases hi : i < M
  · simp [hi, show t + L + i = t + i + L by omega, hx (t + i) (Nat.zero_le _)]
  · simp [hi]

theorem prune1_sound {x : Column} {R okMask L : Nat} (hL : 0 < L) (hx : PeriodFrom x 0 L)
    (hok : ∀ t, okMask.testBit (win x (R + 1) t) = true) :
    ∀ n t, (prune1 R okMask n).testBit (win x R t) = true
  | 0, t => by
    change (onesMask (2 ^ R)).testBit (win x R t) = true
    rw [testBit_onesMask]; simp [win_lt]
  | n + 1, t => by
    have ih := prune1_sound hL hx hok n
    change (stepLive1 R okMask (prune1 R okMask n)).testBit (win x R t) = true
    dsimp only [stepLive1]
    rw [testBit_bpack]
    simp only [win_lt x R t, decide_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨ih t, ?_⟩, ?_⟩
    · have hdiv : win x (R + 1) t / 2 = win x R (t + 1) := win_div x R t
      rcases win_split_top x R t with hw | hw
      · left; rw [← hw, hdiv]; exact ⟨hok t, ih (t + 1)⟩
      · right; rw [← hw, hdiv]; exact ⟨hok t, ih (t + 1)⟩
    · let t' := t + L - 1
      let w' := win x (R + 1) t'
      have hdiv' : w' / 2 = win x R t := by
        calc w' / 2 = win x R (t' + 1) := win_div x R t'
        _ = win x R (t + L) := by rw [show t' + 1 = t + L by omega]
        _ = win x R t := win_period x hx R t
      have hmod' : w' % 2 ^ R = win x R t' := win_mod x R t'
      have hdm' := Nat.div_add_mod w' 2
      rcases (show w' = 2 * win x R t ∨ w' = 2 * win x R t + 1 by omega) with hw' | hw'
      · left; rw [← hw', hmod']; exact ⟨hok t', ih t'⟩
      · right; rw [← hw', hmod']; exact ⟨hok t', ih t'⟩

noncomputable def natAll (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && f i) n

theorem natAll_eq_true {n : Nat} {f : Nat → Bool} :
    natAll n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => change true = true ↔ ∀ i, i < 0 → f i = true; simp
  | succ n ih =>
    change (natAll n f && f n) = true ↔ ∀ i, i < n + 1 → f i = true
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hlt : i < n
      · exact h1 i hlt
      · have : i = n := by omega
        subst this; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

noncomputable def natAny (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i acc => acc || f i) n

theorem natAny_eq_true {n : Nat} {f : Nat → Bool} :
    natAny n f = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [natAny]
  | succ n ih =>
    change (natAny n f || f n) = true ↔ ∃ i, i < n + 1 ∧ f i = true
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, by omega, hfi⟩
      · exact ⟨n, by omega, hfn⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases hlt : i < n
      · exact Or.inl ⟨i, hlt, hfi⟩
      · have : i = n := by omega
        subst this; exact Or.inr hfi

/-- Pure `Nat.rec` + `List.cons` filter (zero `List.append` `_sunfold`!). -/
noncomputable def filterMask (f : Nat → Bool) (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun i acc => Bool.rec (motive := fun _ => List Nat) acc (i :: acc) (f i)) n

theorem mem_filterMask {f : Nat → Bool} {n u : Nat} :
    u ∈ filterMask f n ↔ u < n ∧ f u = true := by
  induction n with
  | zero => change u ∈ [] ↔ u < 0 ∧ f u = true; simp
  | succ n ih =>
    change u ∈ Bool.rec (motive := fun _ => List Nat) (filterMask f n) (n :: filterMask f n) (f n) ↔
      u < n + 1 ∧ f u = true
    cases hfn : f n
    · dsimp only
      rw [ih]
      constructor
      · rintro ⟨hlt, hfu⟩; exact ⟨by omega, hfu⟩
      · rintro ⟨hlt, hfu⟩
        by_cases hun : u = n
        · subst hun; rw [hfn] at hfu; nomatch hfu
        · exact ⟨by omega, hfu⟩
    · dsimp only
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hlt, hfu⟩)
        · exact ⟨by omega, hfn⟩
        · exact ⟨by omega, hfu⟩
      · rintro ⟨hlt, hfu⟩
        by_cases hun : u = n
        · exact Or.inl hun
        · exact Or.inr ⟨by omega, hfu⟩

noncomputable def listLen (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => ih + 1) xs

theorem listLen_eq_length : ∀ (xs : List Nat), listLen xs = xs.length
  | [] => rfl
  | _ :: t => by change listLen t + 1 = t.length + 1; rw [listLen_eq_length t]

noncomputable def listGetD (xs : List Nat) (idx : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun h _ ih k => Nat.rec (motive := fun _ => Nat) h (fun k' _ => ih k') k) xs idx

theorem listGetD_eq_getD : ∀ (xs : List Nat) (idx : Nat), listGetD xs idx = xs.getD idx 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: t, k + 1 => listGetD_eq_getD t k

noncomputable def idxOfNat (u : Nat) (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun h _ ih => Bool.rec (motive := fun _ => Nat) (ih + 1) 0 (Nat.beq h u)) xs

theorem idxOfNat_mem {u : Nat} : ∀ {xs : List Nat},
    u ∈ xs → idxOfNat u xs < xs.length ∧ xs.getD (idxOfNat u xs) 0 = u
  | [], h => nomatch h
  | x :: xs, h => by
    change (Bool.rec (motive := fun _ => Nat) (idxOfNat u xs + 1) 0 (Nat.beq x u)) < (x :: xs).length ∧
      (x :: xs).getD (Bool.rec (motive := fun _ => Nat) (idxOfNat u xs + 1) 0 (Nat.beq x u)) 0 = u
    cases hbeq : Nat.beq x u
    · dsimp only
      rcases List.mem_cons.mp h with rfl | hmem
      · rw [Nat.beq_refl] at hbeq; exact absurd hbeq (by decide)
      · obtain ⟨hlt, hget⟩ := idxOfNat_mem hmem
        exact ⟨by simp; omega, by simpa [List.getD] using hget⟩
    · dsimp only
      rw [Nat.beq_eq] at hbeq
      exact ⟨by simp, by simp [List.getD, hbeq]⟩

theorem div_mod_pair (i1 : Nat) {i2 s : Nat} (hi2 : i2 < s) :
    (i1 * s + i2) / s = i1 ∧ (i1 * s + i2) % s = i2 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hi2, Nat.zero_add]
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi2]

theorem mul_add_lt_sq {i j m : Nat} (hi : i < m) (hj : j < m) : i * m + j < m * m := by
  calc i * m + j < i * m + m := by omega
  _ = (i + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
  _ ≤ m * m := Nat.mul_le_mul_right m (by omega)

/-- Build an `O(1)` lookup table packing `idxOfNat u S1 % 65536` into 16-bit slot `u` for `live1` vertices. -/
noncomputable def buildPosMap (live1 : Nat) (S1 : List Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun u acc => Bool.rec (motive := fun _ => Nat) acc
      (acc ||| ((idxOfNat u S1 % 65536) <<< (16 * u))) (live1.testBit u)) n

theorem buildPosMap_testBit (live1 : Nat) (S1 : List Nat) : ∀ (n i : Nat),
    (buildPosMap live1 S1 n).testBit i =
      (decide (i / 16 < n) && live1.testBit (i / 16) && ((idxOfNat (i / 16) S1) % 65536).testBit (i % 16))
  | 0, i => by
    change (0 : Nat).testBit i = _
    simp [Nat.zero_testBit]
  | n + 1, i => by
    change (Bool.rec (motive := fun _ => Nat) (buildPosMap live1 S1 n)
      ((buildPosMap live1 S1 n) ||| ((idxOfNat n S1 % 65536) <<< (16 * n))) (live1.testBit n)).testBit i = _
    cases hlv : live1.testBit n
    · dsimp only
      rw [buildPosMap_testBit live1 S1 n i]
      by_cases hlt : i / 16 < n
      · simp [hlt, show i / 16 < n + 1 by omega]
      · by_cases heq : i / 16 = n
        · simp [heq, hlv]
        · simp [hlt, show ¬ (i / 16 < n + 1) by omega]
    · dsimp only
      rw [Nat.testBit_or, buildPosMap_testBit live1 S1 n i, Nat.testBit_shiftLeft]
      by_cases hlt : i / 16 < n
      · have hle_f : ¬ (16 * n ≤ i) := by have := Nat.div_add_mod i 16; omega
        simp [hlt, show i / 16 < n + 1 by omega, hle_f]
      · by_cases heq : i / 16 = n
        · have hle_t : 16 * n ≤ i := by have := Nat.div_add_mod i 16; omega
          have hsub : i - 16 * n = i % 16 := by have := Nat.div_add_mod i 16; omega
          simp [heq, hlv, hle_t, hsub]
        · have hge : 16 ≤ i - 16 * n := by have := Nat.div_add_mod i 16; omega
          have hhigh : ((idxOfNat n S1 % 65536).testBit (i - 16 * n)) = false := by
            rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow]
            simp [show ¬ (i - 16 * n < 16) by omega]
          rw [hhigh, Bool.and_false, Bool.or_false]
          simp [show ¬ (i / 16 < n + 1) by omega, hlt]

noncomputable def posLookup (posMap u : Nat) : Nat :=
  (posMap >>> (16 * u)) % 65536

theorem posLookup_eq (live1 : Nat) (S1 : List Nat) {n u : Nat}
    (hu : u < n) (hlv : live1.testBit u = true) (hsmall : idxOfNat u S1 < 65536) :
    posLookup (buildPosMap live1 S1 n) u = idxOfNat u S1 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [posLookup, show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow]
  by_cases hj : j < 16
  · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight, buildPosMap_testBit]
    have hdm := div_mod_pair u hj
    rw [show 16 * u + j = u * 16 + j by rw [Nat.mul_comm], hdm.1, hdm.2,
        decide_eq_true hu, hlv, Bool.true_and, Bool.true_and,
        show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
        decide_eq_true hj, Bool.true_and]
  · rw [decide_eq_false hj, Bool.false_and]
    have hlt_pow : idxOfNat u S1 < 2 ^ 16 := by simpa using hsmall
    cases hbit : (idxOfNat u S1).testBit j
    · rfl
    · exfalso
      have hge := Nat.ge_two_pow_of_testBit hbit
      have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega

noncomputable def checkPairBranchFast (okMask emitMask live1 s posMap live2 u1 u2 d1 d2 : Nat) : Bool :=
  let w1 := u1 + d1
  let w2 := u2 + d2
  okMask.testBit w1 && okMask.testBit w2 &&
    xor (emitMask.testBit w1) (emitMask.testBit w2) &&
    live1.testBit (w1 / 2) && live1.testBit (w2 / 2) &&
    live2.testBit (posLookup posMap (w1 / 2) * s + posLookup posMap (w2 / 2))

noncomputable def hasPairNextFast (R okMask emitMask live1 s posMap : Nat) (S1 : List Nat) (live2 idx : Nat) : Bool :=
  let u1 := listGetD S1 (idx / s)
  let u2 := listGetD S1 (idx % s)
  let p := 2 ^ R
  checkPairBranchFast okMask emitMask live1 s posMap live2 u1 u2 0 0 ||
  checkPairBranchFast okMask emitMask live1 s posMap live2 u1 u2 0 p ||
  checkPairBranchFast okMask emitMask live1 s posMap live2 u1 u2 p 0 ||
  checkPairBranchFast okMask emitMask live1 s posMap live2 u1 u2 p p

noncomputable def stepLive2 (R okMask emitMask live1 s posMap : Nat) (S1 : List Nat) (live2 : Nat) : Nat :=
  bpack (fun idx => live2.testBit idx && hasPairNextFast R okMask emitMask live1 s posMap S1 live2 idx)
    (s * s)

noncomputable def prune2 (R okMask emitMask live1 s posMap : Nat) (S1 : List Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (onesMask (s * s))
    (fun _ acc => Bool.rec (motive := fun _ => Nat)
      (stepLive2 R okMask emitMask live1 s posMap S1 acc) 0 (Nat.beq acc 0)) n

noncomputable def hasMatEdge (R okMask emitMask s : Nat) (S1 P2 : List Nat) (i j : Nat) : Bool :=
  let idx := listGetD P2 i
  let jdx := listGetD P2 j
  let u1 := listGetD S1 (idx / s)
  let u2 := listGetD S1 (idx % s)
  let v1 := listGetD S1 (jdx / s)
  let v2 := listGetD S1 (jdx % s)
  let p := 2 ^ R
  let chk := fun d1 d2 =>
    let w1 := u1 + d1
    let w2 := u2 + d2
    okMask.testBit w1 && okMask.testBit w2 &&
      xor (emitMask.testBit w1) (emitMask.testBit w2) &&
      Nat.beq (w1 / 2) v1 && Nat.beq (w2 / 2) v2
  chk 0 0 || chk 0 p || chk p 0 || chk p p

noncomputable def mkMatNat (m : Nat) (entry : Nat → Nat → Bool) : Nat :=
  bpack (fun idx => entry (idx / m) (idx % m)) (m * m)

theorem mkMatNat_testBit {m : Nat} (entry : Nat → Nat → Bool) {i j : Nat}
    (hi : i < m) (hj : j < m) :
    (mkMatNat m entry).testBit (i * m + j) = entry i j := by
  have hlt := mul_add_lt_sq hi hj
  have hdm := div_mod_pair i hj
  rw [mkMatNat, testBit_bpack, decide_eq_true hlt, Bool.true_and, hdm.1, hdm.2]

noncomputable def matMulNat (m A B : Nat) : Nat :=
  mkMatNat m (fun i k =>
    natAny m (fun j => A.testBit (i * m + j) && B.testBit (j * m + k)))

noncomputable def matPow2Nat (m M n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) M (fun _ acc => matMulNat m acc acc) n

noncomputable def stepPlanesNat (nw B allB st : Nat) : Nat :=
  let prev := st % (1 <<< B)
  let cur := st >>> B
  let nxt := ((prev >>> nw) ^^^ (cur ||| prev)) &&& allB
  cur ||| (nxt <<< B)

noncomputable def runPlanesNat (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := bpack (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B)
    (fun _ st => stepPlanesNat nw B allB st) k

theorem backVecPair_high_false {w n : Nat} (hw : w < 2 ^ n) :
    ∀ k j, n ≤ j → (backVecPair w k).1.testBit j = false ∧ (backVecPair w k).2.testBit j = false
  | 0, j, hj => by
    refine ⟨Nat.zero_testBit j, ?_⟩
    change w.testBit j = false
    cases hb : w.testBit j
    · rfl
    · exfalso
      have := Nat.ge_two_pow_of_testBit hb
      have : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      omega
  | k + 1, j, hj => by
    have ihj := backVecPair_high_false hw k j hj
    have ihj1 := backVecPair_high_false hw k (1 + j) (by omega)
    refine ⟨ihj.2, ?_⟩
    change (((backVecPair w k).1 >>> 1) ^^^ ((backVecPair w k).2 ||| (backVecPair w k).1)).testBit j = false
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, ihj1.1, ihj.2, ihj.1]; rfl

theorem shiftLeft_one_eq_pow (B : Nat) : (1 <<< B) = 2 ^ B := by
  rw [Nat.one_shiftLeft]

theorem runPlanesNat_spec (R : Nat) :
    let nw := 2 ^ (R + 1)
    let B := (R + 1) * nw
    ∀ k, (∀ i, B ≤ i → ((runPlanesNat R k) >>> B).testBit i = false) ∧
      ∀ w j, w < nw → j < R + 1 →
        ((runPlanesNat R k) % (1 <<< B)).testBit (j * nw + w) = (backVecPair w k).1.testBit j ∧
        ((runPlanesNat R k) >>> B).testBit (j * nw + w) = (backVecPair w k).2.testBit j := by
  intro nw B k
  induction k with
  | zero =>
    refine ⟨fun i hi => ?_, fun w j hw hj => ⟨?_, ?_⟩⟩
    · change (((bpack (fun idx => (idx % nw).testBit (idx / nw)) B) <<< B) >>> B).testBit i = false
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
          decide_eq_true (Nat.le_add_right B i), Bool.true_and,
          Nat.add_sub_cancel_left, testBit_bpack,
          decide_eq_false (by omega), Bool.false_and]
    · change (((bpack (fun idx => (idx % nw).testBit (idx / nw)) B) <<< B) % (1 <<< B)).testBit (j * nw + w) =
        (0 : Nat).testBit j
      rw [shiftLeft_one_eq_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.zero_testBit]
      have hltB : j * nw + w < B := by
        calc j * nw + w < j * nw + nw := by omega
        _ = (j + 1) * nw := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (R + 1) * nw := Nat.mul_le_mul_right nw (by omega)
      simp [hltB, show ¬ (B ≤ j * nw + w) by omega]
    · change (((bpack (fun idx => (idx % nw).testBit (idx / nw)) B) <<< B) >>> B).testBit (j * nw + w) =
        w.testBit j
      have hltB : j * nw + w < B := by
        calc j * nw + w < j * nw + nw := by omega
        _ = (j + 1) * nw := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (R + 1) * nw := Nat.mul_le_mul_right nw (by omega)
      have hdm := div_mod_pair j hw
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
          decide_eq_true (Nat.le_add_right B _), Bool.true_and,
          Nat.add_sub_cancel_left, testBit_bpack, decide_eq_true hltB, Bool.true_and,
          hdm.2, hdm.1]
  | succ k ih =>
    obtain ⟨ih_hi, ih_lo⟩ := ih
    let st := runPlanesNat R k
    let allB := onesMask B
    let prev := st % (1 <<< B)
    let cur := st >>> B
    let nxt := ((prev >>> nw) ^^^ (cur ||| prev)) &&& allB
    have hnxt_hi : ∀ i, B ≤ i → nxt.testBit i = false := fun i hi => by
      dsimp only [nxt, allB]
      rw [Nat.testBit_and, testBit_onesMask, decide_eq_false (by omega), Bool.and_false]
    have hcur_hi : ∀ i, B ≤ i → cur.testBit i = false := ih_hi
    refine ⟨fun i hi => ?_, fun w j hw hj => ?_⟩
    · change ((cur ||| (nxt <<< B)) >>> B).testBit i = false
      rw [Nat.testBit_shiftRight, Nat.testBit_or, hcur_hi (B + i) (by omega), Bool.false_or,
          Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right B i), Bool.true_and,
          Nat.add_sub_cancel_left, hnxt_hi i hi]
    · have hltB : j * nw + w < B := by
        calc j * nw + w < j * nw + nw := by omega
        _ = (j + 1) * nw := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (R + 1) * nw := Nat.mul_le_mul_right nw (by omega)
      refine ⟨?_, ?_⟩
      · change ((cur ||| (nxt <<< B)) % (1 <<< B)).testBit (j * nw + w) = (backVecPair w k).2.testBit j
        rw [shiftLeft_one_eq_pow, Nat.testBit_mod_two_pow, decide_eq_true hltB, Bool.true_and,
            Nat.testBit_or, Nat.testBit_shiftLeft,
            decide_eq_false (show ¬ (B ≤ j * nw + w) by omega), Bool.false_and, Bool.or_false]
        exact (ih_lo w j hw hj).2
      · change ((cur ||| (nxt <<< B)) >>> B).testBit (j * nw + w) =
          (((backVecPair w k).1 >>> 1) ^^^ ((backVecPair w k).2 ||| (backVecPair w k).1)).testBit j
        rw [Nat.testBit_shiftRight, Nat.testBit_or,
            hcur_hi (B + (j * nw + w)) (by omega), Bool.false_or,
            Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right B _), Bool.true_and,
            Nat.add_sub_cancel_left]
        dsimp only [nxt, allB]
        rw [Nat.testBit_and, testBit_onesMask, decide_eq_true hltB, Bool.and_true,
            Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or]
        have hcur_eq : cur.testBit (j * nw + w) = (backVecPair w k).2.testBit j := (ih_lo w j hw hj).2
        have hprev_eq : prev.testBit (j * nw + w) = (backVecPair w k).1.testBit j := (ih_lo w j hw hj).1
        rw [hcur_eq, hprev_eq, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or]
        have hidx : nw + (j * nw + w) = (1 + j) * nw + w := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hidx]
        by_cases hj1 : 1 + j < R + 1
        · rw [(ih_lo w (1 + j) hw hj1).1]
        · have hgeB : B ≤ (1 + j) * nw + w := by
            have : R + 1 ≤ 1 + j := by omega
            have hm := Nat.mul_le_mul_right nw this
            dsimp only [B]; omega
          have hp_hi : prev.testBit ((1 + j) * nw + w) = false := by
            dsimp only [prev]
            rw [shiftLeft_one_eq_pow, Nat.testBit_mod_two_pow,
                decide_eq_false (by omega), Bool.false_and]
          rw [hp_hi, (backVecPair_high_false hw k (1 + j) (by omega)).1]

noncomputable def pairedGapExclude (K r1 r2 p0 e0 : Nat) : Bool :=
  decide (3 ≤ K) && decide (K ≤ 26) && decide (e0 ≤ p0) &&
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := runPlanesNat R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (matPow2Nat m M p0) (matPow2Nat m M (p0 + 1)) &&
    natAll (p0 + 1) (fun e =>
      decide (e < e0) ||
        natAll m (fun i =>
          let idx := listGetD P2 i
          let swapped := (idx % s) * s + (idx / s)
          natAll m (fun j =>
            !(Nat.beq (listGetD P2 j) swapped) ||
              !((matPow2Nat m M e).testBit (i * m + j)))))

theorem matPow2Nat_periodic (m M p0 : Nat)
    (heq : matPow2Nat m M p0 = matPow2Nat m M (p0 + 1)) :
    ∀ {e e0 : Nat}, e0 ≤ p0 → e0 ≤ e →
      ∃ e', e' < p0 + 1 ∧ e0 ≤ e' ∧ matPow2Nat m M e = matPow2Nat m M e' := by
  have hstep : ∀ k, matPow2Nat m M (p0 + k + 1) = matPow2Nat m M (p0 + k) := by
    intro k; induction k with
    | zero => exact heq.symm
    | succ k ih =>
      change matMulNat m (matPow2Nat m M (p0 + k + 1)) (matPow2Nat m M (p0 + k + 1)) =
        matMulNat m (matPow2Nat m M (p0 + k)) (matPow2Nat m M (p0 + k))
      rw [ih]
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro e0 he0p he0e
    by_cases hlt : e < p0 + 1
    · exact ⟨e, hlt, he0e, rfl⟩
    · obtain ⟨e', he'lt, he0e', heq'⟩ := ih (e - 1) (by omega) he0p (by omega)
      refine ⟨e', he'lt, he0e', ?_⟩
      have h1 := hstep (e - (p0 + 1))
      rw [show p0 + (e - (p0 + 1)) + 1 = e by omega, show p0 + (e - (p0 + 1)) = e - 1 by omega] at h1
      exact h1.trans heq'

theorem filterMask_length_le (f : Nat → Bool) : ∀ n, (filterMask f n).length ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    change (Bool.rec (motive := fun _ => List Nat) (filterMask f n) (n :: filterMask f n) (f n)).length ≤ n + 1
    have ih := filterMask_length_le f n
    cases f n <;> dsimp only <;> simp <;> omega

theorem pairedGapExclude_sound {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {K r1 r2 p0 e0 a e b : Nat} (hex : pairedGapExclude K r1 r2 p0 e0 = true)
    (hle : e0 ≤ e) (loss : FirstLoss d a e) (hab : NextWhite d a b) : b - a ≠ K := by
  intro hgap
  unfold pairedGapExclude at hex
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hex
  obtain ⟨⟨⟨hK3_b, hK26_b⟩, he0p_b⟩, hper_b, hnoswap⟩ := hex
  have hK3 : 3 ≤ K := decide_eq_true_eq.mp hK3_b
  have hK26 : K ≤ 26 := decide_eq_true_eq.mp hK26_b
  have he0p : e0 ≤ p0 := decide_eq_true_eq.mp he0p_b
  let R := (K - 1) / 2
  have hR12 : R ≤ 12 := by omega
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := runPlanesNat R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  have hs_eq : s = S1.length := listLen_eq_length S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  have hm_eq : m = P2.length := listLen_eq_length P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  let x := d (b - 1)
  let P := 2 ^ e
  let L := 2 * P
  have hL : 0 < L := by have := Nat.two_pow_pos e; omega
  have hp1_L : PeriodFrom (d (a + 1)) 0 L := fun t _ => by
    dsimp only [L, P]
    rw [show t + 2 * 2 ^ e = t + 2 ^ e + 2 ^ e by omega, loss.flip, loss.flip, Bool.not_not]
  have hx_L : PeriodFrom x 0 L :=
    period_between_whites hd clocks loss.white hp1_L hab (b - 1) (by omega) (by omega)
  have hok : ∀ t, okMask.testBit (win x (R + 1) t) = true := fun t => by
    dsimp only [okMask, allW]
    have hsp := (runPlanesNat_spec R (K - 1)).2 (win x (R + 1) t) 0 (win_lt x (R + 1) t) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add] at hsp
    rw [Nat.testBit_xor, testBit_onesMask, decide_eq_true (win_lt x (R + 1) t),
        shiftLeft_one_eq_pow, Nat.testBit_mod_two_pow, decide_eq_true (win_lt x (R + 1) t),
        Bool.true_and, hsp.2]
    have hvp := (backVecPair_spec x R t (K - 1)).2 0 (by omega)
    rw [show K - 1 + 1 = K by omega] at hvp
    simp only [Nat.add_zero] at hvp
    rw [hvp]; dsimp only [x]
    rw [← backCol_eq_strip hd hab.2.1 K (by omega) t, show b - K = a by omega, loss.white t]
    rfl
  have hemit : ∀ t, emitMask.testBit (win x (R + 1) t) = d (a + 1) t := fun t => by
    dsimp only [emitMask]
    have hsp := (runPlanesNat_spec R (K - 1)).2 (win x (R + 1) t) 0 (win_lt x (R + 1) t) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add] at hsp
    have hmodB : st % (1 <<< nw) = (st % (1 <<< B)) % (1 <<< nw) := by
      have hdvd : (1 <<< nw) ∣ (1 <<< B) := by
        rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
        exact ⟨2 ^ (B - nw), by
          rw [← Nat.pow_add, show nw + (B - nw) = B by
            have : 1 * nw ≤ (R + 1) * nw := Nat.mul_le_mul_right nw (by omega)
            dsimp only [B]; omega]⟩
      exact (Nat.mod_mod_of_dvd st hdvd).symm
    rw [hmodB, shiftLeft_one_eq_pow nw, Nat.testBit_mod_two_pow,
        decide_eq_true (win_lt x (R + 1) t), Bool.true_and, hsp.1]
    have hvp := (backVecPair_spec x R t (K - 1)).1 0 (Or.inr (by omega))
    simp only [Nat.add_zero] at hvp
    rw [hvp]; dsimp only [x]
    rw [← backCol_eq_strip hd hab.2.1 (K - 1) (by omega) t, show b - (K - 1) = a + 1 by omega]
  have hS1_mem : ∀ t, win x R t ∈ S1 := fun t =>
    mem_filterMask.mpr ⟨win_lt x R t, prune1_sound hL hx_L hok r1 t⟩
  let ix := fun t => idxOfNat (win x R t) S1
  have hix : ∀ t, ix t < s ∧ S1.getD (ix t) 0 = win x R t := fun t => by
    rw [hs_eq]; exact idxOfNat_mem (hS1_mem t)
  have hs_lt : s < 65536 := by
    have h1 : S1.length ≤ 2 ^ R := filterMask_length_le live1.testBit (2 ^ R)
    have h2 : 2 ^ R ≤ 4096 := Nat.pow_le_pow_right (by decide) hR12
    omega
  let pairIdx := fun t => ix t * s + ix (t + P)
  have hpair_lt : ∀ t, pairIdx t < s * s := fun t => mul_add_lt_sq (hix t).1 (hix (t + P)).1
  have hprune2 : ∀ n t, (prune2 R okMask emitMask live1 s posMap S1 n).testBit (pairIdx t) = true := by
    intro n; induction n with
    | zero =>
      intro t
      change (onesMask (s * s)).testBit (pairIdx t) = true
      rw [testBit_onesMask]; simp [hpair_lt t]
    | succ n ih =>
      intro t
      have hacc_ne0 : Nat.beq (prune2 R okMask emitMask live1 s posMap S1 n) 0 = false := by
        cases hbeq : Nat.beq (prune2 R okMask emitMask live1 s posMap S1 n) 0
        · rfl
        · exfalso
          have hz := Nat.beq_eq.mp hbeq
          have hbit := ih t
          rw [hz, Nat.zero_testBit] at hbit; nomatch hbit
      change (Bool.rec (motive := fun _ => Nat)
        (stepLive2 R okMask emitMask live1 s posMap S1 (prune2 R okMask emitMask live1 s posMap S1 n)) 0
        (Nat.beq (prune2 R okMask emitMask live1 s posMap S1 n) 0)).testBit (pairIdx t) = true
      rw [hacc_ne0]; dsimp only [stepLive2]
      rw [testBit_bpack, decide_eq_true (hpair_lt t), Bool.true_and, Bool.and_eq_true]
      refine ⟨ih t, ?_⟩
      dsimp only [hasPairNextFast]
      have hdm : pairIdx t / s = ix t ∧ pairIdx t % s = ix (t + P) :=
        div_mod_pair (ix t) (hix (t + P)).1
      rw [listGetD_eq_getD, listGetD_eq_getD, hdm.1, hdm.2, (hix t).2, (hix (t + P)).2]
      let w1 := win x (R + 1) t
      let w2 := win x (R + 1) (t + P)
      have hw1 : w1 = win x R t + 0 ∨ w1 = win x R t + 2 ^ R := by simpa using win_split_top x R t
      have hw2 : w2 = win x R (t + P) + 0 ∨ w2 = win x R (t + P) + 2 ^ R := by simpa using win_split_top x R (t + P)
      have hflip : xor (emitMask.testBit w1) (emitMask.testBit w2) = true := by
        rw [hemit t, hemit (t + P), loss.flip t]; cases d (a + 1) t <;> rfl
      have hlv1 : live1.testBit (w1 / 2) = true := by
        rw [win_div x R t]; exact prune1_sound hL hx_L hok r1 (t + 1)
      have hlv2 : live1.testBit (w2 / 2) = true := by
        rw [win_div x R (t + P)]; exact prune1_sound hL hx_L hok r1 (t + P + 1)
      have hpos1 : posLookup posMap (w1 / 2) = ix (t + 1) := by
        rw [win_div x R t]
        exact posLookup_eq live1 S1 (win_lt x R (t + 1)) (prune1_sound hL hx_L hok r1 (t + 1))
          (by change ix (t + 1) < 65536; have := (hix (t + 1)).1; omega)
      have hpos2 : posLookup posMap (w2 / 2) = ix (t + 1 + P) := by
        rw [win_div x R (t + P), show t + P + 1 = t + 1 + P by omega]
        exact posLookup_eq live1 S1 (win_lt x R (t + 1 + P)) (prune1_sound hL hx_L hok r1 (t + 1 + P))
          (by change ix (t + 1 + P) < 65536; have := (hix (t + 1 + P)).1; omega)
      have hnext : (prune2 R okMask emitMask live1 s posMap S1 n).testBit
          (posLookup posMap (w1 / 2) * s + posLookup posMap (w2 / 2)) = true := by
        rw [hpos1, hpos2]; exact ih (t + 1)
      have hbr : ∀ d1 d2, w1 = win x R t + d1 → w2 = win x R (t + P) + d2 →
          checkPairBranchFast okMask emitMask live1 s posMap (prune2 R okMask emitMask live1 s posMap S1 n)
            (win x R t) (win x R (t + P)) d1 d2 = true := by
        intro d1 d2 hd1 hd2
        dsimp only [checkPairBranchFast]
        rw [← hd1, ← hd2, hok t, hok (t + P), hflip, hlv1, hlv2, hnext]; rfl
      rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
      · rw [hbr 0 0 hw1 hw2]; simp
      · rw [hbr 0 (2 ^ R) hw1 hw2]; simp
      · rw [hbr (2 ^ R) 0 hw1 hw2]; simp
      · rw [hbr (2 ^ R) (2 ^ R) hw1 hw2]; simp
  have hP2_mem : ∀ t, pairIdx t ∈ P2 := fun t => mem_filterMask.mpr ⟨hpair_lt t, hprune2 r2 t⟩
  let nodeAt := fun t => idxOfNat (pairIdx t) P2
  have hnode : ∀ t, nodeAt t < m ∧ P2.getD (nodeAt t) 0 = pairIdx t := fun t => by
    rw [hm_eq]; exact idxOfNat_mem (hP2_mem t)
  have hedge : ∀ t, M.testBit (nodeAt t * m + nodeAt (t + 1)) = true := fun t => by
    rw [mkMatNat_testBit _ (hnode t).1 (hnode (t + 1)).1]
    dsimp only [hasMatEdge]
    simp only [listGetD_eq_getD]
    rw [(hnode t).2, (hnode (t + 1)).2]
    have hdm1 := div_mod_pair (ix t) (hix (t + P)).1
    have hdm2 := div_mod_pair (ix (t + 1)) (hix (t + 1 + P)).1
    rw [hdm1.1, hdm1.2, hdm2.1, hdm2.2, (hix t).2, (hix (t + P)).2, (hix (t + 1)).2, (hix (t + 1 + P)).2]
    let w1 := win x (R + 1) t
    let w2 := win x (R + 1) (t + P)
    have hw1 : w1 = win x R t + 0 ∨ w1 = win x R t + 2 ^ R := by simpa using win_split_top x R t
    have hw2 : w2 = win x R (t + P) + 0 ∨ w2 = win x R (t + P) + 2 ^ R := by simpa using win_split_top x R (t + P)
    have hflip : xor (emitMask.testBit w1) (emitMask.testBit w2) = true := by
      rw [hemit t, hemit (t + P), loss.flip t]; cases d (a + 1) t <;> rfl
    have hv1 : Nat.beq (w1 / 2) (win x R (t + 1)) = true := by
      rw [win_div x R t, Nat.beq_refl]
    have hv2 : Nat.beq (w2 / 2) (win x R (t + 1 + P)) = true := by
      rw [win_div x R (t + P), show t + P + 1 = t + 1 + P by omega, Nat.beq_refl]
    rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2
    · rw [← hw1, ← hw2, hok t, hok (t + P), hflip, hv1, hv2]; simp
    · rw [← hw1, ← hw2, hok t, hok (t + P), hflip, hv1, hv2]; simp
    · rw [← hw1, ← hw2, hok t, hok (t + P), hflip, hv1, hv2]; simp
    · rw [← hw1, ← hw2, hok t, hok (t + P), hflip, hv1, hv2]; simp
  have hpow_reach : ∀ n t, (matPow2Nat m M n).testBit (nodeAt t * m + nodeAt (t + 2 ^ n)) = true := by
    intro n; induction n with
    | zero => intro t; exact hedge t
    | succ n ih =>
      intro t
      change (matMulNat m (matPow2Nat m M n) (matPow2Nat m M n)).testBit
        (nodeAt t * m + nodeAt (t + 2 ^ (n + 1))) = true
      dsimp only [matMulNat]
      rw [mkMatNat_testBit _ (hnode t).1 (hnode (t + 2 ^ (n + 1))).1, natAny_eq_true]
      refine ⟨nodeAt (t + 2 ^ n), (hnode (t + 2 ^ n)).1, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨ih t, ?_⟩
      simpa [Nat.pow_succ, Nat.mul_two, Nat.add_assoc] using ih (t + 2 ^ n)
  obtain ⟨e', he'lt, he0e', hmat_eq⟩ :=
    matPow2Nat_periodic m M p0 (Nat.beq_eq.mp hper_b) he0p hle
  have hhit0 : (matPow2Nat m M e').testBit (nodeAt 0 * m + nodeAt P) = true := by
    rw [← hmat_eq]; simpa [P] using hpow_reach e 0
  have hswap_eq : listGetD P2 (nodeAt P) = (listGetD P2 (nodeAt 0) % s) * s + (listGetD P2 (nodeAt 0) / s) := by
    rw [listGetD_eq_getD, listGetD_eq_getD, (hnode P).2, (hnode 0).2]
    have hdm0 := div_mod_pair (ix 0) (hix (0 + P)).1
    rw [hdm0.1, hdm0.2, Nat.zero_add]
    have hix2P : ix (P + P) = ix 0 := by
      dsimp only [ix]
      rw [show P + P = 0 + L by dsimp [L]; omega, win_period x hx_L R 0]
    dsimp only [pairIdx]; rw [hix2P]
  have he'_all := natAll_eq_true.mp hnoswap e' he'lt
  simp only [show ¬ (e' < e0) by omega, decide_false, Bool.false_or] at he'_all
  have hi_all := natAll_eq_true.mp he'_all (nodeAt 0) (hnode 0).1
  have hj_all := natAll_eq_true.mp hi_all (nodeAt P) (hnode P).1
  rw [hswap_eq, Nat.beq_refl, hhit0] at hj_all
  exact absurd hj_all (by decide)

private theorem gap_excl_4 : pairedGapExclude 4 1 3 0 0 = true := by decide +kernel
private theorem gap_excl_6 : pairedGapExclude 6 1 1 1 1 = true := by decide +kernel
private theorem gap_excl_7 : pairedGapExclude 7 1 4 1 1 = true := by decide +kernel
private theorem gap_excl_8 : pairedGapExclude 8 1 5 1 1 = true := by decide +kernel
private theorem gap_excl_9 : pairedGapExclude 9 5 1 1 1 = true := by decide +kernel
private theorem gap_excl_10 : pairedGapExclude 10 4 1 1 1 = true := by decide +kernel
private theorem gap_excl_11 : pairedGapExclude 11 4 5 1 1 = true := by decide +kernel
private theorem gap_excl_12 : pairedGapExclude 12 2 6 1 1 = true := by decide +kernel
private theorem gap_excl_13 : pairedGapExclude 13 13 7 1 1 = true := by decide +kernel
private theorem gap_excl_14 : pairedGapExclude 14 3 8 1 1 = true := by decide +kernel
private theorem gap_excl_15 : pairedGapExclude 15 7 8 1 1 = true := by decide +kernel
private theorem gap_excl_16 : pairedGapExclude 16 6 12 1 1 = true := by decide +kernel
private theorem gap_excl_17 : pairedGapExclude 17 14 8 1 1 = true := by decide +kernel
private theorem gap_excl_18 : pairedGapExclude 18 8 1 1 1 = true := by decide +kernel
private theorem gap_excl_19 : pairedGapExclude 19 34 5 1 1 = true := by decide +kernel
private theorem gap_excl_20 : pairedGapExclude 20 7 4 1 1 = true := by decide +kernel
private theorem gap_excl_21 : pairedGapExclude 21 24 9 2 2 = true := by decide +kernel
private theorem gap_excl_22 : pairedGapExclude 22 6 2 2 2 = true := by decide +kernel

/-- **Sharp White-to-White Gap Bounds for `FirstLoss`:**
`a + 5 ≤ b` for all `e`; `a + 21 ≤ b` for `1 ≤ e` (sharp at `e = 1`!); and `a + 23 ≤ b` for `2 ≤ e`. -/
theorem firstLoss_gap_bounds {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) :
    a + 5 ≤ b ∧ (1 ≤ e → a + 21 ≤ b) ∧ (2 ≤ e → a + 23 ≤ b) := by
  have h4 : a + 4 ≤ b := (firstLoss_cascade_and_immediate_catch hd clocks loss hab).2.2.1
  have h5 : a + 5 ≤ b := by
    refine Classical.byContradiction fun hlt => ?_
    exact pairedGapExclude_sound hd clocks gap_excl_4 (Nat.zero_le _) loss hab (by omega)
  have h21 : 1 ≤ e → a + 21 ≤ b := fun he1 => by
    refine Classical.byContradiction fun hlt => ?_
    by_cases hk5 : b - a = 5
    · have hodd := odd_gap_ge_two_mul_add_five hd clocks loss hab (by omega)
      omega
    ·
      by_cases hle_12 : b - a ≤ 12
      ·
        by_cases hle_8 : b - a ≤ 8
        ·
          by_cases hle_6 : b - a ≤ 6
          ·
            exact pairedGapExclude_sound hd clocks gap_excl_6 he1 loss hab (by omega)
          ·
            by_cases hle_7 : b - a ≤ 7
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_7 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_8 he1 loss hab (by omega)
        ·
          by_cases hle_10 : b - a ≤ 10
          ·
            by_cases hle_9 : b - a ≤ 9
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_9 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_10 he1 loss hab (by omega)
          ·
            by_cases hle_11 : b - a ≤ 11
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_11 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_12 he1 loss hab (by omega)
      ·
        by_cases hle_16 : b - a ≤ 16
        ·
          by_cases hle_14 : b - a ≤ 14
          ·
            by_cases hle_13 : b - a ≤ 13
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_13 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_14 he1 loss hab (by omega)
          ·
            by_cases hle_15 : b - a ≤ 15
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_15 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_16 he1 loss hab (by omega)
        ·
          by_cases hle_18 : b - a ≤ 18
          ·
            by_cases hle_17 : b - a ≤ 17
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_17 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_18 he1 loss hab (by omega)
          ·
            by_cases hle_19 : b - a ≤ 19
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_19 he1 loss hab (by omega)
            ·
              exact pairedGapExclude_sound hd clocks gap_excl_20 he1 loss hab (by omega)
  have h23 : 2 ≤ e → a + 23 ≤ b := fun he2 => by
    have := h21 (by omega)
    refine Classical.byContradiction fun hlt => ?_
    by_cases hk21 : b - a = 21
    · exact pairedGapExclude_sound hd clocks gap_excl_21 he2 loss hab hk21
    · exact pairedGapExclude_sound hd clocks gap_excl_22 he2 loss hab (by omega)
  exact ⟨h5, h21, h23⟩

theorem firstLoss_gap_ge_23_of_two_le {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (he : 2 ≤ e) (loss : FirstLoss d a e) (hab : NextWhite d a b) :
    a + 23 ≤ b := (firstLoss_gap_bounds hd clocks loss hab).2.2 he

section StagedGapChecks
/-- `bpack` assembled by repeated halving. -/
private noncomputable def halvingPack (d : Nat) : (Nat → Bool) → Nat → Nat :=
  Nat.rec (motive := fun _ => (Nat → Bool) → Nat → Nat) bpack
    (fun _ ih f n => ih f (n / 2) ||| (ih (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))) d

private theorem halvingPack_eq (d : Nat) :
    ∀ (f : Nat → Bool) (n : Nat), halvingPack d f n = bpack f n := by
  induction d with
  | zero => intro f n; rfl
  | succ d ih =>
    intro f n
    change halvingPack d f (n / 2) ||| (halvingPack d (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))
      = bpack f n
    rw [ih, ih]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, testBit_bpack, Nat.testBit_shiftLeft, testBit_bpack, testBit_bpack]
    by_cases hj : j < n / 2
    · simp [hj, show j < n by omega, show ¬ (n / 2 ≤ j) by omega]
    · have h1 : n / 2 ≤ j := by omega
      have h2 : n / 2 + (j - n / 2) = j := by omega
      by_cases hjn : j < n
      · have h3 : j - n / 2 < n - n / 2 := by omega
        simp [hj, h1, h2, h3, hjn]
      · have h3 : ¬ (j - n / 2 < n - n / 2) := by omega
        simp [hj, h1, h2, h3, hjn]

/-- `runPlanesNat` with its first plane packed by halving. -/
private noncomputable def halvingPlanes (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := halvingPack 16 (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B) (fun _ st => stepPlanesNat nw B allB st) k

private theorem halvingPlanes_eq : @halvingPlanes = @runPlanesNat := by
  funext R k
  simp only [halvingPlanes, runPlanesNat, halvingPack_eq]

/-- `pairedGapExclude` with `halvingPlanes`. -/
private noncomputable def shallowExclude (K r1 r2 p0 e0 : Nat) : Bool :=
  decide (3 ≤ K) && decide (K ≤ 26) && decide (e0 ≤ p0) &&
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (matPow2Nat m M p0) (matPow2Nat m M (p0 + 1)) &&
    natAll (p0 + 1) (fun e =>
      decide (e < e0) ||
        natAll m (fun i =>
          let idx := listGetD P2 i
          let swapped := (idx % s) * s + (idx / s)
          natAll m (fun j =>
            !(Nat.beq (listGetD P2 j) swapped) ||
              !((matPow2Nat m M e).testBit (i * m + j)))))

private theorem shallowExclude_eq : @shallowExclude = @pairedGapExclude := by
  funext K r1 r2 p0 e0
  unfold shallowExclude pairedGapExclude
  rw [halvingPlanes_eq]

/-- The stages of `shallowExclude`, each evaluated at the top level. -/
private noncomputable def gapStages (K r1 r2 : Nat) : Bool :=
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (st % 3) (st % 3) && Nat.beq (live1 % 3) (live1 % 3) && Nat.beq s s &&
    Nat.beq (posMap % 3) (posMap % 3) && Nat.beq (live2 % 3) (live2 % 3) && Nat.beq m m &&
    Nat.beq (M % 3) (M % 3)

private theorem exclude_of_staged {K r1 r2 p0 e0 : Nat}
    (h : (gapStages K r1 r2 && shallowExclude K r1 r2 p0 e0) = true) :
    pairedGapExclude K r1 r2 p0 e0 = true := by
  rw [← shallowExclude_eq]
  exact (Bool.and_eq_true _ _ ▸ h).2


set_option maxRecDepth 250000 in
private theorem gap_excl_24 : pairedGapExclude 24 12 5 0 0 = true := exclude_of_staged (by decide +kernel)
set_option maxRecDepth 250000 in
private theorem gap_excl_26 : pairedGapExclude 26 10 2 2 0 = true := exclude_of_staged (by decide +kernel)

end StagedGapChecks

/-- Odd gaps are at least `2 * e + 5`, and the widths `24` and `26` are excluded at every exponent. -/
theorem firstLoss_gap_ge_28_of_twelve_le {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (he : 12 ≤ e) (loss : FirstLoss d a e) (hab : NextWhite d a b) :
    a + 28 ≤ b := by
  have h := firstLoss_gap_ge_23_of_two_le hd clocks (by omega) loss hab
  have h24 := pairedGapExclude_sound hd clocks gap_excl_24 (Nat.zero_le _) loss hab
  have h26 := pairedGapExclude_sound hd clocks gap_excl_26 (Nat.zero_le _) loss hab
  by_cases odd : (b - a) % 2 = 1
  · have := odd_gap_ge_two_mul_add_five hd clocks loss hab odd
    omega
  · omega

end Rule30Submission.Rule30FirstLossBounds

/- Rule30ReusableWire (Galindo), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30ReusableWire

open Ruliology.CellularAutomata.Rule30Jen
abbrev Row := Int → Bool
abbrev Pair := Bool × Bool
def Step (u U : Row) : Prop := ∀ i, U (i+2) = rule (u i) (u (i+1)) (u (i+2))
def Agree (u v : Row) (a b : Int) := ∀ i, a ≤ i → i ≤ b → u i = v i
def pair (u : Row) (i : Int) : Pair := (u i, u (i+1))

private def back (bit : Bool) (z : Pair) : Pair := (xor bit (z.1 || z.2), z.1)
private def scan (v : Row) (i : Int) : Nat → Pair → Pair
  | 0, z => z
  | n+1, z => scan v i n (back (v (i+n+2)) z)

private theorem back_rule (a b c : Bool) : back (rule a b c) (b,c) = (a,b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem scan_pair {u U v : Row} (step : Step u U) (i : Int) (n : Nat)
    (obs : Agree U v (i+2) (i+n+1)) :
    scan v i n (pair u (i+n)) = pair u i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, ← obs (i+n+2) (by omega) (by omega), step (i+n)]
    rw [show i+(↑(n+1) : Int)=i+n+1 by omega]
    simp only [pair, show i+n+1+1=i+n+2 by omega, back_rule]
    exact ih (fun k hl hr => obs k hl (by omega))

private theorem scan_shift {v : Row} {p : Nat} (per : ∀ i, v (i+p) = v i)
    (i : Int) (n : Nat) (z : Pair) : scan v (i+p) n z = scan v i n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [scan, show i+p+n+2=i+n+2+p by omega, per, ih]

private instance pairForall (P : Pair → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P (false,false) ∧ P (false,true) ∧ P (true,false) ∧ P (true,true)) (by
    constructor
    · intro h ⟨a,b⟩
      cases a <;> cases b <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
    · intro h; exact ⟨h _, h _, h _, h _⟩)

/-- A four-state map reaching a fixed point on its fourth step reaches it by its third. -/
private theorem four (f : Pair → Pair) (z h : Pair) (fixed : f h=h)
    (hit : f (f (f (f z))) = h) : f (f (f z)) = h := by
  let tab (a b c d x : Pair) := if x.1 then (if x.2 then d else c) else (if x.2 then b else a)
  have finite : ∀ (a b c d x y : Pair), let g := tab a b c d
      g y=y → g (g (g (g x)))=y → g (g (g x))=y := by decide
  have eqf : tab (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) = f := by
    funext ⟨a,b⟩; cases a <;> cases b <;> rfl
  have th := finite (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) z h
  rw [eqf] at th
  exact th fixed hit

private theorem extend_pair {u v U V : Row} (su : Step u U) (sv : Step v V)
    {p : Nat} (hp : 0 < p) (pv : ∀ i, v (i+p)=v i) (pV : ∀ i, V (i+p)=V i)
    {i : Int} (hit : pair u i=pair v i) (obs : Agree U V (i+2) (i+4*p+1)) :
    pair u (i+1)=pair v (i+1) := by
  let f := scan V i p
  have vp (j : Int) : pair v (j+p)=pair v j := by
    simp [pair, show j+p+1=j+1+p by omega, pv]
  have fixed : f (pair v i) = pair v i := by
    have h := scan_pair sv i p (fun _ _ _ => rfl)
    rwa [vp] at h
  have step (j : Int) (lo : i ≤ j) (hi : j ≤ i+3*p) :
      scan V j p (pair u (j+p)) = pair u j :=
    scan_pair su j p (fun k h1 h2 => obs k (by omega) (by omega))
  let j1 := i+(p:Int)
  let j2 := j1+(p:Int)
  let j3 := j2+(p:Int)
  have s1 := step i (by omega) (by omega)
  have s2 := step j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
  have s3 := step j2 (by dsimp [j1,j2]; omega) (by dsimp [j1,j2]; omega)
  have s4 := step j3 (by dsimp [j1,j2,j3]; omega) (by dsimp [j1,j2,j3]; omega)
  dsimp [j3,j2,j1] at s2 s3 s4
  simp only [scan_shift pV] at s2 s3 s4
  have h := four f (pair u (j3+p)) (pair v i) fixed (by
    dsimp [f,j3,j2,j1]; rw [s4,s3,s2,s1,hit])
  dsimp [f,j3,j2,j1] at h
  rw [s4,s3,s2, ← vp i] at h
  have last : i+1+↑(p-1) = i+p := by omega
  have a := scan_pair su (i+1) (p-1) (fun k hl hr => obs k (by omega) (by omega))
  have b := scan_pair sv (i+1) (p-1) (fun _ _ _ => rfl)
  rw [last,h] at a
  rw [last] at b
  exact a.symm.trans b

/-- One black predecessor cell shared at j+2 recovers a long predecessor
interval, including the part east of the anchor, at spatial cost 4p. -/
theorem reusable_step {u v U V : Row} (su : Step u U) (sv : Step v V)
    {p : Nat} (hp : 0<p) (pv : ∀ i, v (i+p)=v i) (pV : ∀ i, V (i+p)=V i)
    {A B j : Int} (lo : A ≤ j) (hi : j+3+4*p ≤ B) (obs : Agree U V A B)
    (bu : u (j+2)=true) (bv : v (j+2)=true) : Agree u v (A-2) (B-4*p) := by
  have h := obs (j+3) (by omega) (by omega)
  have ax := su (j+1)
  have ay := sv (j+1)
  simp only [show j+1+2=j+3 by omega, show j+1+1=j+2 by omega, bu,bv,rule,
    Bool.true_or, Bool.xor_true] at ax ay
  have seed : pair u (j+1)=pair v (j+1) := by
    simp only [pair, show j+1+1=j+2 by omega, bu,bv]
    rw [ax,ay] at h
    simpa using h
  have up (n : Nat) (room : j+1+n ≤ B-4*p) :
      pair u (j+1+n)=pair v (j+1+n) := by
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      have e := extend_pair su sv hp pv pV (ih (by omega))
        (fun k hl hr => obs k (by omega) (by omega))
      simpa [Int.add_assoc] using e
  intro k hl hr
  by_cases below : k ≤ j+1
  · let n := (j+1-k).toNat
    have en : k+n=j+1 := by dsimp [n]; omega
    have a := scan_pair su k n (fun i l r => obs i (by omega) (by omega))
    have b := scan_pair sv k n (fun _ _ _ => rfl)
    rw [en,seed] at a
    rw [en] at b
    exact congrArg Prod.fst (a.symm.trans b)
  · let n := (k-(j+1)).toNat
    have e : j+1+n=k := by dsimp [n]; omega
    exact congrArg Prod.fst (e ▸ up n (by omega))

/-- Reuse the same black column for n steps. The western end gains 2n cells
and the eastern end pays at most 4pn cells. The comparison needs only
spatial periodicity on the rows used in the reconstruction. -/
theorem iterate_one_anchor {X Y : Nat → Row} (sx : ∀ t, Step (X t) (X (t+1)))
    (sy : ∀ t, Step (Y t) (Y (t+1))) {p : Nat} (hp : 0<p)
    (per : ∀ t i, Y t (i+p)=Y t i) {A B j : Int} (n : Nat)
    (left : A+2*n ≤ j) (right : j+3 ≤ B)
    (black : ∀ t < n, X t (j+2)=true ∧ Y t (j+2)=true)
    (out : Agree (X n) (Y n) (A+2*n) (B+4*(p:Int)*n)) : Agree (X 0) (Y 0) A B := by
  induction n with
  | zero => simpa using out
  | succ n ih =>
    have pos : 0 ≤ 4*(p:Int)*n := Int.mul_nonneg (by omega) (by omega)
    have step := reusable_step (sx n) (sy n) hp (per n) (per (n+1)) left
      (j := j) (B := B+4*(p:Int)*(n+1 : Nat)) (by push_cast; rw [Int.mul_add]; omega)
      out (black n (by omega)).1 (black n (by omega)).2
    apply ih (by omega) (fun t h => black t (by omega))
    intro i hl hr
    apply step i (by omega)
    push_cast
    rw [Int.mul_add]
    omega

end Rule30Submission.Rule30ReusableWire

/- Rule30EffectiveCyclicStrips (Molina and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30EffectiveCyclicStrips

open Rule30Jen (cell rule cell_left_edge cell_eq_false_of_lt)
open Rule30Diagonals (D)
open Rule30FrontLaw (frontBound exists_least)
open Rule30LeftReset (EvWhite whiteCount)
open Rule30LeftUnbounded (whiteCount_mono whiteCount_two_pow_lower_bound D_no_two_white D_black_after_white)
open Rule30WhiteSpacing (white_spacing whiteCount_bound)
open Rule30SettledBarrierEffective (frontBound_le_of_whiteCount_le white_from_frontBound D_settled_from_frontBound)
abbrev Field := Int → Bool
abbrev History := Nat → Field

/-- Moving-frame Rule 30 evolution law satisfied by `edge t i = cell t (i - t)`. -/
def Law (x : History) : Prop :=
  ∀ t i, x (t + 1) i = rule (x t (i - 2)) (x t (i - 1)) (x t i)

/-- Pointwise agreement of two rows on the closed integer interval `[l, r]`. -/
def Match (l r : Int) (x y : Field) : Prop :=
  ∀ i, l ≤ i → i ≤ r → x i = y i

end Rule30Submission.Rule30EffectiveCyclicStrips

/- Rule30DrivenWest (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenWest
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Rule30Submission.Rule30EffectiveCyclicStrips (History Match Law)
open Ruliology.CellularAutomata.Rule30LeftReset (EvPer EvWhite periodic_iter)
open Ruliology.CellularAutomata.Rule30LeftUnbounded (Trunc zero win B Bpow pairCode pairCode_inj pairCode_lt pigeonhole Bpow_zero win_trunc zero_trunc xor_cancel)
structure West (x : History) : Prop where
  step : ∀ (t : Nat) (i : Int), i ≤ (t : Int) + 1 →
    x (t + 1) i = rule (x t (i - 2)) (x t (i - 1)) (x t i)
  dark : ∀ t i, i < 0 → x t i = false
  edge : ∀ t, x t 0 = true

variable {x : History}
open Ruliology.CellularAutomata.Rule30WhiteSpacing (EvBlack not_white_black)
theorem copy_forward (x y : History) (vx : West x) (vy : Law y) (A n : Nat) (l r : Int)
    (west : r ≤ (A : Int)) (initial : Match l r (x A) (y A)) : Match (l + 2 * n) r (x (A + n)) (y (A + n)) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    intro i lo hi
    rw [Nat.add_succ, vx.step _ _ (by omega), vy, ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega),
      ih i (by omega) hi]

end Rule30Submission.Rule30DrivenWest

/- Rule30DrivenCarpet (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenWindow.Carpet

open Ruliology.CellularAutomata.Rule30Jen (rule pigeonhole)
abbrev History := Nat → Int → Bool

def West (h : History) : Prop :=
  ∀ t i, i ≤ 0 → h (t+1) i = rule (h t (i-1)) (h t i) (h t (i+1))

def Window (h : History) (i : Int) (a b p : Nat) : Prop :=
  ∀ t, a ≤ t → t+p < b → h (t+p) i = h t i

private def columns {p : Nat} (hp : 0 < p) (east centre : Fin p → Bool) :
    Nat → Fin p → Bool
  | 0 => east
  | 1 => centre
  | d+2 => fun r => xor (columns hp east centre (d+1) ⟨(r.val+1)%p,Nat.mod_lt _ hp⟩)
               (columns hp east centre (d+1) r || columns hp east centre d r)

private theorem residual {h : History} {i : Int} {a b p : Nat} (hp : 0 < p)
    (hw : Window h i a b p) (u : Nat) (hu : a+u < b) :
    h (a+u%p) i = h (a+u) i := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases small : u < p
    · rw [Nat.mod_eq_of_lt small]
    · have back := ih (u-p) (by omega) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ u), back]
      exact (by simpa [show a+(u-p)+p = a+u by omega] using
        (hw (a+(u-p)) (by omega) (by omega)).symm)

private theorem agrees {h : History} (west : West h) {a b p : Nat} (hp : 0 < p)
    (e : Window h 1 a b p) (c : Window h 0 a b p) :
    let f := columns hp (fun r => h (a+r.val) 1) (fun r => h (a+r.val) 0)
    ∀ d u : Nat, a+u+d < b → f d ⟨u%p,Nat.mod_lt _ hp⟩ = h (a+u) (1-(d : Int)) := by
  dsimp only
  intro d
  induction d using Nat.strongRecOn with
  | ind d ind =>
   match d with
   | 0 => intro u hu; simpa [columns] using residual hp e u (by omega)
   | 1 => intro u hu; simpa [columns] using residual hp c u (by omega)
   | d+2 =>
    have ih := ind d (by omega)
    have jh := ind (d+1) (by omega)
    intro u hu
    dsimp only [columns]
    have shift : (u%p+1)%p = (u+1)%p := Nat.mod_add_mod _ _ _
    simp only [shift, jh (u+1) (by omega), jh u (by omega), ih u (by omega)]
    have step := west (a+u) (1-((d+1 : Nat) : Int)) (by omega)
    rw [show a+(u+1) = a+u+1 by omega, step]
    have e1 : 1-((d+1 : Nat) : Int)-1 = 1-((d+2 : Nat) : Int) := by omega
    have e2 : 1-((d+1 : Nat) : Int)+1 = 1-(d : Int) := by omega
    simp only [e1,e2,rule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem cycle {p : Nat} (hp : 0 < p) (east centre : Fin p → Bool) :
    let f := columns hp east centre
    ∃ m q : Nat, 0 < q ∧ m+q ≤ 2^(2*p) ∧ ∀ n, f (m+n+q) = f (m+n) := by
  let f := columns hp east centre
  let word (d : Nat) := List.ofFn fun r : Fin (2*p) =>
    if h : r.val < p then f d ⟨r.val,h⟩ else f (d+1) ⟨r.val-p,by omega⟩
  obtain ⟨m,n,lt,le,eq⟩ := pigeonhole (2*p) word (by simp [word])
  have e0 : f m = f n := by
    funext r
    have hh := congrArg (fun l : List Bool => l[r.val]?) eq
    simpa [word,List.getElem?_ofFn, r.isLt, show r.val < 2*p by omega] using hh
  have e1 : f (m+1) = f (n+1) := by
    funext r
    have hh := congrArg (fun l : List Bool => l[p+r.val]?) eq
    simpa [word,List.getElem?_ofFn,show p+r.val < 2*p by omega,
      show ¬p+r.val < p by omega] using hh
  have onward (u : Nat) : f (m+u) = f (n+u) ∧ f (m+u+1) = f (n+u+1) := by
    induction u with
    | zero => simpa using And.intro e0 e1
    | succ u ih =>
      refine ⟨by simpa [Nat.add_assoc] using ih.2, ?_⟩
      change f (m+u+2) = f (n+u+2)
      funext r
      change xor (f (m+u+1) _) (f (m+u+1) r || f (m+u) r) =
        xor (f (n+u+1) _) (f (n+u+1) r || f (n+u) r)
      rw [ih.1,ih.2]
  exact ⟨m,n-m,by omega,by omega,fun u => by
    simpa [show m+u+(n-m) = n+u by omega] using (onward u).1.symm⟩




private def depth (m q : Nat) (i : Int) : Nat := m+((i-m)%q).toNat

private def phase (p : Nat) (hp : 0<p) (v : Int) : Fin p :=
  ⟨(v%p).toNat,by have := Int.emod_lt_of_pos v (show 0 < (p : Int) by omega); omega⟩

private theorem phase_succ (p : Nat) (hp : 0<p) (v : Int) :
    phase p hp (v+1) = ⟨((phase p hp v).val+1)%p,Nat.mod_lt _ hp⟩ := by
  apply Fin.ext
  change ((v+1)%(p : Int)).toNat = ((v%(p : Int)).toNat+1)%p
  rw [← Int.emod_add_emod]
  have nv := Int.emod_nonneg v (by omega : (p : Int) ≠ 0)
  rw [← Int.toNat_of_nonneg nv]
  rfl

private theorem fold {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (n : Nat) :
    f (m+n%q) = f (m+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<q
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ n),ih (n-q) (by omega)]
      have eq := per (n-q)
      rw [show m+(n-q)+q = m+n by omega] at eq
      exact eq.symm

private theorem fold_lift {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (i : Int) (k : Nat) :
    f (depth m q (i+k)) = f (depth m q i+k) := by
  have r := Int.emod_nonneg (i-(m:Int)) (show (q:Int) ≠ 0 by omega)
  let u := ((i-(m:Int))%q).toNat
  have cast : (u:Int) = (i-m)%q := Int.toNat_of_nonneg r
  have off : ((i+(k:Int)-m)%q).toNat = (u+k)%q := by
    rw [show i+(k:Int)-m = (i-m)+k by omega,← Int.emod_add_emod,← cast]
    rfl
  simpa only [depth,off,← Nat.add_assoc] using fold hq per (u+k)

private theorem fold_nat {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (d : Nat) (ge : m≤d) :
    f (depth m q d) = f d := by
  have := fold hq per (d-m)
  have sub : (d:Int)-m = ((d-m : Nat):Int) := by omega
  unfold depth
  rw [sub]
  change f (m + (d-m)%q) = f d
  simpa [Nat.add_sub_cancel' ge] using this

/-- A west governed by Rule 30 reconstructs a periodic carpet when the centre
and its east neighbour share a period on a finite time interval. The global
coordinate of the first row is the given age, even when the window starts far
from age zero. -/
theorem periodic_carpet {h : History} (west : West h) {a b p : Nat} (hp : 0 < p)
    (e : Window h 1 a b p) (c : Window h 0 a b p) :
    ∃ q : Nat, 0 < q ∧ q ≤ 2^(2*p) ∧ ∃ y : History,
      (∀ t i, y (t+1) i = rule (y t (i-2)) (y t (i-1)) (y t i)) ∧
      (∀ t i, y t (i+q) = y t i) ∧ (∀ t i, y (t+p*q) i = y t i) ∧
      (∀ i : Int, 2*(a:Int)+2-b ≤ i → i ≤ (a:Int)+1-(2^(2*p) : Nat) →
        h a (i-a) = y a i) := by
  let east (r : Fin p) := h (a+r.val) 1
  let centre (r : Fin p) := h (a+r.val) 0
  let f := columns hp east centre
  obtain ⟨m,q,hq,bound,per⟩ := cycle hp east centre
  change ∀ n, f (m+n+q) = f (m+n) at per
  let z (d v : Int) := f (depth m q d) (phase p hp v)
  have step (d v : Int) : z (d+1) (v+1) = rule (z (d+2) v) (z (d+1) v) (z d v) := by
    have l1 : f (depth m q (d+1)) = f (depth m q d+1) := fold_lift hq per d 1
    have l2 : f (depth m q (d+2)) = f (depth m q d+2) := fold_lift hq per d 2
    simp only [z,l1,l2,phase_succ]
    change _ = xor (xor _ _) _
    rw [Bool.xor_assoc, Bool.xor_self,Bool.xor_false]
  let y (t : Nat) (i : Int) := z (1+t-i) ((t:Int)-a)
  refine ⟨q,hq,by omega,y,?_,?_,?_,?_⟩
  · intro t i
    dsimp only [y]
    rw [show 1+((t+1:Nat):Int)-i = (1+t-i)+1 by omega,
      show ((t+1:Nat):Int)-a = ((t:Int)-a)+1 by omega,
      show 1+(t:Int)-(i-2) = (1+t-i)+2 by omega,
      show 1+(t:Int)-(i-1) = (1+t-i)+1 by omega]
    exact step _ _
  · intro t i
    dsimp [y,z,depth]
    rw [show 1+(t:Int)-(i+q)-m = (1+t-i-m)-q by omega, Int.sub_emod_right]
  · intro t i
    dsimp [y,z,depth,phase]
    change f (m+((1+((t:Int)+p*q)-i-m)%q).toNat) (phase p hp ((t:Int)+p*q-a)) = _
    unfold phase
    rw [show 1+((t:Int)+p*q)-i-m = (1+t-i-m)+p*q by omega,
      show (t:Int)+p*q-a = (t-a)+p*q by omega]
    simp
  · intro i lo hi
    let d := (1+(a:Int)-i).toNat
    have nz : 0 ≤ 1+(a:Int)-i := by omega
    have de : (d:Int) = 1+a-i := Int.toNat_of_nonneg nz
    have ge : m ≤ d := by omega
    have room : a+0+d < b := by omega
    have he := agrees west hp e c d 0 room
    have fdep := fold_nat hq per d ge
    change h a (i-a) = f (depth m q (1+(a:Int)-i)) (phase p hp ((a:Int)-a))
    rw [← de,fdep]
    simpa [f,east,centre,phase,show 1-(d:Int)=i-a by omega] using he.symm

end Rule30Submission.Rule30DrivenWindow.Carpet

/- Rule30DrivenWindow (Herbert and collaborators), kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenWindow

open Rule30Submission.Rule30EffectiveCyclicStrips (History Law Match)
open Carpet (West Window)
def moving (h : History) (t : Nat) (i : Int) := h t (i - t)

theorem movingWest {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0)) :
    Rule30DrivenWest.West (moving h) := by
  have step (t : Nat) (i : Int) (hi : i ≤ (t : Int) + 1) :
      moving h (t+1) i = Ruliology.CellularAutomata.Rule30Jen.rule
        (moving h t (i-2)) (moving h t (i-1)) (moving h t i) := by
    unfold moving
    rw [law _ _ (by omega)]
    congr 1 <;> congr 1 <;> omega
  have dark (t : Nat) : ∀ i : Int, i < 0 → moving h t i = false := by
    induction t with
    | zero => intro i hi; simpa [moving, show i ≠ 0 by omega] using seed i (by omega)
    | succ t ih =>
      intro i hi
      rw [step _ _ (by omega), ih _ (by omega), ih _ (by omega), ih i hi]
      rfl
  refine ⟨step, dark, ?_⟩
  intro t
  induction t with
  | zero => simpa [moving] using seed 0 (by omega)
  | succ t ih =>
    rw [step _ _ (by omega), dark _ _ (by decide), dark _ _ (by decide), ih]
    rfl

open Ruliology.CellularAutomata.Rule30Jen (cell)
end Rule30Submission.Rule30DrivenWindow

/- Rule30DrivenWireRate (Herbert and collaborators), kit ef77d0f, revised. The declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenWindow.WireLog
open Ruliology.CellularAutomata Rule30EffectiveCyclicStrips
variable {x y : History}

private def evolve (u : Int → Bool) : History
  | 0 => u
  | n+1 => fun i => Rule30Jen.rule (evolve u n (i-2)) (evolve u n (i-1)) (evolve u n i)

/-- Up to the western clipping line at the initial age, every future step
agrees with the unrestricted continuation of that row: moving updates read
only to their west. -/
private theorem continuation (hx : Rule30DrivenWest.West x) (t m : Nat) (i : Int) (hi : i≤(t:Int)+1) :
    evolve (x t) m i = x (t+m) i := by
  induction m generalizing i with
  | zero => simp [evolve]
  | succ m ih =>
    change Rule30Jen.rule _ _ _ = x (t+m+1) i
    rw [hx.step _ _ (by omega), ih _ (by omega), ih _ (by omega), ih _ hi]

/-- A permanently black moving wire in the clipped physical west suffices
for Galindo's backwards iteration. -/
theorem driven_wire (hx : Rule30DrivenWest.West x) (hy : Law y) {q P : Nat}
    (hq : 0<q) (hP : 0<P) (sp : ∀ t i, y t (i+q)=y t i) (tm : ∀ t i, y (t+P) i=y t i)
    (t n : Nat) (j : Nat) {K H : Int} (black : ∀ u≥t, x u ((j:Int)+2)=true)
    (near : K+2*(P:Int) ≤ j) (far : j+3+4*(q:Int)*n ≤ H)
    (clip : H ≤ (t:Int)) (out : Match K H (x (t+n)) (y (t+n))) : 2*(n:Int)-q < K := by
  let X := evolve (x t)
  let Z := fun (m : Nat) => y (t+m)
  have sx (m : Nat) : Rule30ReusableWire.Step (X m) (X (m+1)) := by
    intro i
    simp only [X,evolve,show i+2-2=i by omega,show i+2-1=i+1 by omega]
  have sy (m : Nat) : Rule30ReusableWire.Step (Z m) (Z (m+1)) := by
    intro i
    simp only [Z,Nat.add_succ,hy (t+m) (i+2),show i+2-2=i by omega,show i+2-1=i+1 by omega]
  have out' : Rule30ReusableWire.Agree (X n) (Z n) K H :=
    fun i lo hi => (continuation hx t n i (by omega)).trans (out i lo hi)
  have nonneg := Int.mul_nonneg (show 0 ≤ 4*(q:Int) by omega) (show 0 ≤ (n:Int) by omega)
  have cone (k : Nat) := Rule30DrivenWest.copy_forward x y hx hy (t+n) k K H
    (by omega) out
  have common (m : Nat) (hm : m<n) : X m ((j:Int)+2)=true ∧ Z m ((j:Int)+2)=true := by
    refine ⟨(continuation hx t m _ (by omega)).trans (black _ (by omega)),?_⟩
    let k := (m+P-n%P)%P
    have hk : k<P := Nat.mod_lt _ hP
    have modEq : (n+k)%P=m%P := by
      dsimp [k]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod, show n%P+(m+P-n%P)=m+P by have := Nat.mod_lt n hP; omega]
      simp
    have phase (v : Nat) : Z v ((j:Int)+2) = Z (v%P) ((j:Int)+2) := by
      have h := Rule30LeftReset.periodic_iter (f:=fun a=>Z a ((j:Int)+2)) (s:=0) (L:=P)
        (fun a _ => by simpa [Z,Nat.add_assoc] using tm (t+a) ((j:Int)+2)) (v/P) (v%P) (by omega)
      rwa [Nat.mul_comm (v/P) P, Nat.mod_add_div] at h
    have e := cone k ((j:Int)+2) (by omega) (by omega)
    rw [phase m,←modEq,←phase (n+k)]
    simpa [Z,Nat.add_assoc] using e.symm.trans (black (t+n+k) (by omega))
  have backwards := Rule30ReusableWire.iterate_one_anchor sx sy hq (fun m => sp (t+m))
    (A:=K-2*n) (B:=H-4*(q:Int)*n) (j:=(j:Int)) n (by omega) (by omega) common
    (by simpa using out')
  apply Classical.byContradiction
  intro bad
  have a := backwards (-(q:Int)) (by omega) (by omega)
  have b := backwards 0 (by omega) (by omega)
  change x t (-(q:Int)) = y (t+0) (-(q:Int)) at a
  change x t 0 = y (t+0) 0 at b
  rw [hx.dark t _ (by omega)] at a
  rw [hx.edge] at b
  have e := sp (t+0) (-(q:Int))
  rw [show -(q:Int)+q=0 by omega,←a,←b] at e
  contradiction

end Rule30Submission.Rule30DrivenWindow.WireLog

/- Rule30DrivenLogWindow (Herbert and collaborators), kit ef77d0f, revised. The declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenLogWindow
open Rule30DrivenWindow
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Rule30Submission.Rule30DrivenWindow.Carpet (History West Window)
/-- A black site with only white sites strictly to its west. -/
def LeftmostAt (h : History) (t : Nat) (z : Int) : Prop :=
  h t z = true ∧ ∀ i, i < z → h t i = false

private theorem recover_west {h : History} (west : West h)
    (t : Nat) (i : Int) (hi : i ≤ 0) :
    h t (i-1) = xor (h (t+1) i) (h t i || h t (i+1)) := by
  rw [west t i hi]
  simp [rule]

/-- Each step west preserves the observed period at the cost of one tick
from the right endpoint. Both columns refer to the same shortened window. -/
private theorem shift_pair {h : History} (west : West h) {a b p : Nat}
    (centre : Window h 0 a b p) (east : Window h 1 a b p) (d : Nat) :
    Window h (-(d:Int)) a (b-d) p ∧ Window h (1-(d:Int)) a (b-d) p := by
  induction d with
  | zero => simpa using And.intro centre east
  | succ d ih =>
    let i : Int := -(d:Int)
    have right : i+1 = 1-(d:Int) := by dsimp [i]; omega
    have here : i ≤ 0 := by dsimp [i]; omega
    constructor
    · intro t ht ht'
      rw [show (-((d+1:Nat):Int)) = i-1 by dsimp [i]; omega]
      rw [recover_west west (t+p) i here, recover_west west t i here,
        show t+p+1 = (t+1)+p by omega, ih.1 (t+1) (by omega) (by omega),
        ih.1 t ht (by omega), right, ih.2 t ht (by omega)]
    · intro t ht ht'
      rw [show 1-((d+1:Nat):Int) = -(d:Int) by omega]
      exact ih.1 t ht (by omega)

/-- Turn the masked pair into two periodic columns at the initial left edge. -/
theorem shift_to_edge {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d:Int))) {p a b : Nat} (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    ∃ f : History, West f ∧ (∀ i ≤ (0:Int), f 0 i = decide (i=0)) ∧
      Window f 1 a (b-d) p ∧ Window f 0 a (b-d) p := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i; simp [g, west t 0 (by decide), rule]
    · have hr : i+1 ≤ 0 := by omega
      have hl : i-1 ≤ 0 := by omega
      simpa [g, hi, hl, hr] using west t i hi
  obtain ⟨c,e⟩ := shift_pair gw (by simpa [g,Carpet.Window] using centre)
    (by simpa [g,Carpet.Window] using mask) d
  let f : History := fun t i => g t (i-d)
  have fw : West f := by
    intro t i hi
    simpa only [f, show i-1-d=i-d-1 by omega, show i+1-d=i-d+1 by omega] using
      gw t (i-d) (by omega)
  have fs (i : Int) (hi : i ≤ 0) : f 0 i = decide (i = 0) := by
    dsimp [f,g]
    simp only [ite_eq_left (show i-d ≤ 0 by omega)]
    by_cases eq : i = 0
    · simpa [eq] using edge.1
    · simpa [eq] using edge.2 (i-d) (by omega)
  exact ⟨f,fw,fs,by simpa only [f,Window] using e,by simpa [f,Window] using c⟩

end Rule30Submission.Rule30DrivenLogWindow

/- Rule30PeriodThreeCoupledEntry (bair82), kit ef77d0f, revised. The declarations this proof uses. -/
namespace Rule30Submission
namespace Rule30PeriodThreeCoupledEntry

open Rule30Jen Rule30Diagonals Rule30Ether Rule30EtherThree Rule30Realization
theorem evol_add (c : Int → Bool) (s : Nat) : ∀ (t : Nat) (p : Int),
    evol (evol c s) t p = evol c (s + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (evol c s) t (p - 1)) (evol (evol c s) t p) (evol (evol c s) t (p + 1)) =
      evol c (s + (t + 1)) p
    rw [evol_add c s t (p - 1), evol_add c s t p, evol_add c s t (p + 1),
      show s + (t + 1) = (s + t) + 1 by omega]
    rfl

/-- Left permutivity of bi-infinite Rule 30. -/
theorem evol_left (c : Int → Bool) (t : Nat) (p : Int) :
    evol c t (p - 1) = xor (evol c (t + 1) p) (evol c t p || evol c t (p + 1)) := by
  show evol c t (p - 1) =
    xor (xor (evol c t (p - 1)) (evol c t p || evol c t (p + 1))) (evol c t p || evol c t (p + 1))
  exact (xor_xor_cancel _ _).symm

/-- **Sideways prefix uniqueness.** If two bi-infinite Rule 30 evolutions agree on column `0` for
`0 ≤ t ≤ H` and on column `-1` for `0 ≤ t < H`, then they agree on the entire west causal triangle
`t + d ≤ H` (in particular, their initial rows agree on `-1, ..., -H`). -/
theorem evol_west_eq_of_col0_colM1 {c1 c2 : Int → Bool} {H : Nat}
    (h0 : ∀ t, t ≤ H → evol c1 t 0 = evol c2 t 0)
    (h1 : ∀ t, t < H → evol c1 t (-1) = evol c2 t (-1)) :
    ∀ (d t : Nat), t + d ≤ H → evol c1 t (-(d : Int)) = evol c2 t (-(d : Int)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t htd
    match d with
    | 0 =>
      simpa using h0 t (by omega)
    | 1 =>
      simpa using h1 t (by omega)
    | m + 2 =>
      have e : -((m + 2 : Nat) : Int) = -((m + 1 : Nat) : Int) - 1 := by omega
      have ep : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by omega
      rw [e, evol_left, evol_left, ep]
      rw [ih (m + 1) (by omega) (t + 1) (by omega),
        ih (m + 1) (by omega) t (by omega),
        ih m (by omega) t (by omega)]

/-- Column `-1` under a `011` center column on `0 .. 3 r` is uniquely fixed by the gate
`evol c (3 k) 1` on `0 ≤ k < r`. -/
theorem evol_colM1_of_011 {c : Int → Bool} {r : Nat}
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t) :
    ∀ t, t < 3 * r →
      (t % 3 = 0 → evol c t (-1) = !evol c t 1) ∧
      (t % 3 = 1 → evol c t (-1) = false) ∧
      (t % 3 = 2 → evol c t (-1) = true) := by
  intro t ht
  have c0 := h0 t (by omega)
  have c1 := h0 (t + 1) (by omega)
  rw [wordAt3_011] at c0 c1
  have hl := evol_left c t 0
  rw [show (0 : Int) - 1 = -1 by rfl, show (0 : Int) + 1 = 1 by rfl, c0, c1] at hl
  refine ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩
  · rw [hl, hφ, show (t + 1) % 3 = 1 by omega]; cases evol c t 1 <;> rfl
  · rw [hl, hφ, show (t + 1) % 3 = 2 by omega]; rfl
  · rw [hl, hφ, show (t + 1) % 3 = 0 by omega]; rfl

/-- Bi-infinite initial row of the period-3 ether aligned so column `0` is ether column `j0`. -/
def etherConf (j0 : Nat) (p : Int) : Bool :=
  ether3 (((p + (j0 : Int)) % 12).toNat) 0

theorem evol_etherConf (j0 : Nat) : ∀ (t : Nat) (p : Int),
    evol (etherConf j0) t p = ether3 (((p + (j0 : Int)) % 12).toNat) t
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (etherConf j0) t (p - 1)) (evol (etherConf j0) t p)
      (evol (etherConf j0) t (p + 1)) = ether3 (((p + (j0 : Int)) % 12).toNat) (t + 1)
    rw [evol_etherConf j0 t (p - 1), evol_etherConf j0 t p, evol_etherConf j0 t (p + 1),
      ether3_rule]
    congr 1
    · exact ether3_congr (by omega) rfl
    · exact ether3_congr (by omega) rfl

/-- The `011` ether alignment corresponding to constant gate value `b`:
`11` for the white gate (`false`) and `2` for the black gate (`true`). -/
def gateEther (b : Bool) : Nat := if b then 2 else 11

theorem etherConf_col0_011 (b : Bool) (t : Nat) :
    evol (etherConf (gateEther b)) t 0 = wordAt3 w011 t := by
  rw [evol_etherConf]
  cases b
  · have h := aligned3_spec (w := w011) (j0 := 11) (s := 0) (by decide) t
    simpa [gateEther, show ((0 : Int) + 11) % 12 = 11 by decide] using h
  · have h := aligned3_spec (w := w011) (j0 := 2) (s := 0) (by decide) t
    simpa [gateEther, show ((0 : Int) + 2) % 12 = 2 by decide] using h

theorem etherConf_gate_011 (b : Bool) (k : Nat) :
    evol (etherConf (gateEther b)) (3 * k) 1 = b := by
  rw [evol_etherConf]
  cases b
  · exact (ether3_congr (j' := 0) (φ' := 0) (by decide) (by omega)).trans rfl
  · exact (ether3_congr (j' := 3) (φ' := 0) (by decide) (by omega)).trans rfl

/-- **Constant-gate west prefix forcing.** Under a `011` center on `0 .. 3 r`, keeping the gate
equal to `b` for `r` consecutive periods forces the initial west strip `c (-1), ..., c (-3 r)` to
agree with `etherConf (gateEther b)`. -/
theorem constant_gate_forces_west_ether {c : Int → Bool} {b : Bool} {r : Nat}
    (h0 : ∀ t, t ≤ 3 * r → evol c t 0 = wordAt3 w011 t)
    (hg : ∀ k, k < r → evol c (3 * k) 1 = b) :
    ∀ d, d ≤ 3 * r → c (-(d : Int)) = etherConf (gateEther b) (-(d : Int)) := by
  have h0e : ∀ t, t ≤ 3 * r → evol c t 0 = evol (etherConf (gateEther b)) t 0 := by
    intro t ht
    rw [h0 t ht, etherConf_col0_011]
  have h1e : ∀ t, t < 3 * r → evol c t (-1) = evol (etherConf (gateEther b)) t (-1) := by
    intro t ht
    have mc := evol_colM1_of_011 h0 t ht
    have me := evol_colM1_of_011 (r := r) (fun s _ => etherConf_col0_011 b s) t ht
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · rw [mc.1 h, me.1 h]
      have ht3 : t = 3 * (t / 3) := by omega
      rw [ht3, hg (t / 3) (by omega), etherConf_gate_011]
    · rw [mc.2.1 h, me.2.1 h]
    · rw [mc.2.2 h, me.2.2 h]
  intro d hd
  exact evol_west_eq_of_col0_colM1 h0e h1e d 0 (by omega)

end Rule30PeriodThreeCoupledEntry
end Rule30Submission

/- Rule30PeriodFourCoupled0011, kit ef77d0f. The declarations this proof uses. -/
namespace Rule30Submission.Rule30PeriodFourCoupled0011

open Rule30Jen Rule30Realization Rule30Ether
open Rule30PeriodThreeCoupledEntry (evol_left evol_west_eq_of_col0_colM1)
open Rule30WhiteTenWall (evol_step)
open Rule30PeriodFourSkeleton (K0011 wAt_0011)
def Clock (c : Int → Bool) (N : Nat) : Prop :=
  ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4)

def gate (c : Int → Bool) (t : Nat) : Bool := evol c t 1 || evol c t 2

private theorem white_step {c : Int → Bool} {t : Nat} (h : evol c t 0 = false) :
    evol c (t+1) 1 = gate c t := by
  rw [evol_step c t 0 1 2 (by decide) (by decide), h] <;>
    unfold gate rule <;> cases evol c t 1 <;> cases evol c t 2 <;> rfl

private theorem first_two {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (hit : gate c t = true) :
    evol c (t+1) 1 = true ∧ evol c (t+2) 1 = true := by
  have one := (white_step h0).trans hit
  refine ⟨one, ?_⟩
  show evol c (t+1+1) 1 = true
  rw [white_step h1, gate, one] <;> rfl

/-- A hit yields the three fixed phases of column 1. -/
theorem response_0011 {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (h2 : evol c (t+2) 0 = true) (hit : gate c t = true) :
    evol c (t+1) 1 = true ∧ evol c (t+2) 1 = true ∧ evol c (t+3) 1 = false := by
  obtain ⟨one, two⟩ := first_two h0 h1 hit
  refine ⟨one, two, ?_⟩
  show evol c (t+2+1) 1 = false
  rw [evol_step c (t+2) 0 1 2 (by decide) (by decide), h2, two] <;> rfl

/-- A true OR at the start of a block survives its two whites and two blacks. -/
theorem persists_0011 {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (h2 : evol c (t+2) 0 = true) (h3 : evol c (t+3) 0 = true)
    (hit : gate c t = true) : gate c (t+4) = true := by
  have off := (response_0011 h0 h1 h2 hit).2.2
  show (evol c (t+3+1) 1 || evol c (t+3+1) 2) = true
  rw [evol_step c (t+3) 0 1 2 (by decide) (by decide),
      evol_step c (t+3) 1 2 3 (by decide) (by decide), h3, off]
  cases evol c (t+3) 2 <;> cases evol c (t+3) 3 <;> rfl

private theorem block {c : Int → Bool} {N t : Nat}
    (clk : Clock c N) (phase : t % 4 = 0) (endIn : t+3 ≤ N) :
    evol c t 0 = false ∧ evol c (t+1) 0 = false ∧
    evol c (t+2) 0 = true ∧ evol c (t+3) 0 = true := by
  rw [clk t (by omega), clk (t+1) (by omega), clk (t+2) (by omega), clk (t+3) endIn,
      phase, show (t+1)%4 = 1 by omega, show (t+2)%4 = 2 by omega,
      show (t+3)%4 = 3 by omega]
  decide

theorem earlier_miss {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ t, t ≤ N → t % 4 = 0 → gate c t = false := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro t ht ht0
    by_cases eq : t = N
    · subst t
      exact miss
    have prev : (N-4)%4 = 0 := by omega
    obtain ⟨h0,h1,h2,h3⟩ := block clk prev (by omega)
    have old : gate c (N-4) = false := by
      cases h : gate c (N-4) with
      | false => rfl
      | true =>
        have a := persists_0011 h0 h1 h2 h3 h
        rw [show N-4+4 = N by omega, miss] at a
        contradiction
    exact ih (N-4) (by omega) (fun j hj => clk j (by omega)) prev old t (by omega) ht0

/-- A missed block start forces the entire preceding west neighbor trace. -/
theorem backward_0011 {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ t, t < N → evol c t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  intro t ht
  have left := evol_left c t 0
  rw [show (0 : Int)-1 = -1 by decide, show (0 : Int)+1 = 1 by decide,
      clk t (by omega), clk (t+1) (by omega)] at left
  rw [left]
  have prior := earlier_miss clk phase miss
  rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with p|p|p|p
  · have a := prior t (by omega) p
    have off : evol c t 1 = false := by
      unfold gate at a
      cases h : evol c t 1 <;> simp [h] at a ⊢
    rw [p, show (t+1)%4 = 1 by omega, off] <;> decide
  · have a := prior (t-1) (by omega) (by omega)
    have z : evol c (t-1) 0 = false := by
      rw [clk (t-1) (by omega), show (t-1)%4 = 0 by omega] <;> rfl
    have off := (white_step z).trans a
    rw [show t-1+1 = t by omega] at off
    rw [p, show (t+1)%4 = 2 by omega, off] <;> decide
  · rw [p, show (t+1)%4 = 3 by omega] <;> cases evol c t 1 <;> rfl
  · rw [p, show (t+1)%4 = 0 by omega] <;> cases evol c t 1 <;> rfl

/-- Ether column 4 at the center, with neighboring columns 3 and 5. -/
def reference (p : Int) : Bool := ether ((p+4)%7).toNat 0

theorem evol_reference : ∀ (t : Nat) (p : Int),
    evol reference t p = ether ((p+4)%7).toNat t
  | 0, _ => rfl
  | t+1, p => by
    show rule (evol reference t (p-1)) (evol reference t p) (evol reference t (p+1)) =
      ether ((p+4)%7).toNat (t+1)
    rw [evol_reference t (p-1), evol_reference t p, evol_reference t (p+1), ether_rule]
    congr 1
    · exact ether_congr (by omega) rfl
    · exact ether_congr (by omega) rfl

theorem reference_center (t : Nat) : evol reference t 0 = decide (2 ≤ t%4) := by
  rw [evol_reference]
  change ether 4 t = _
  exact (aligned_spec aligned_0011_4 t).trans (Rule30PeriodFourSkeleton.wordAt_0011 t)

theorem reference_left (t : Nat) :
    evol reference t (-1) = decide (t%4 = 1 ∨ t%4 = 3) := by
  rw [evol_reference]
  change ether 3 t = _
  unfold ether
  rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with p|p|p|p <;>
    rw [p] <;> decide

/-- A miss determines the initial west through depth N. -/
theorem miss_forces_ether {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ j : Nat, j ≤ N → c (-(j : Int)) = reference (-(j : Int)) := by
  have h0 : ∀ t, t ≤ N → evol c t 0 = evol reference t 0 :=
    fun t ht => (clk t ht).trans (reference_center t).symm
  have h1 : ∀ t, t < N → evol c t (-1) = evol reference t (-1) :=
    fun t ht => (backward_0011 clk phase miss t ht).trans (reference_left t).symm
  intro j hj
  exact evol_west_eq_of_col0_colM1 h0 h1 j 0 (by omega)

end Rule30Submission.Rule30PeriodFourCoupled0011

/- Rule30ClockReach (Herbert and collaborators), kit pull request 802, revised. The declarations this proof uses. -/
namespace Rule30Submission.Rule30ClockReach
set_option autoImplicit false

section
open Rule30CenterRuns Rule30Jen
open Rule30AgedLeftDiagonals Rule30EdgeLocation
variable {b : Nat → Nat → Bool}

def Pair (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  PeriodFrom (b (k-1)) T p ∧ PeriodFrom (b k) T p

private def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T+t)

private theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using Rule30ForcingSets.wheel_zero_const law root T,
   fun i hi => by simp [view,hi]⟩

private theorem view_law (law : Recurrence b) (T : Nat) : Law (view b T) := by
  intro t i
  unfold view
  by_cases neg : i < 0
  · simp [neg, show i-1<0 by omega,show i-2<0 by omega,rule]
  rw [←Nat.add_assoc]
  by_cases zero : i=0
  · subst i
    simp [law.1, rule]
  by_cases one : i=1
  · subst i
    simp [law.2.1, rule]
  have eq := law.2.2 (i-2).toNat (T+t)
  rw [show (i-2).toNat+2=i.toNat by omega,show (i-2).toNat+1=(i-1).toNat by omega] at eq
  simp only [neg, show ¬i-1<0 by omega, show ¬i-2<0 by omega, ite_false]
  exact eq

private theorem atFrame {k T p : Nat} (pair : Pair b k T p) (hk : 1 ≤ k) :
    Cycles (view b T) k p := by
  intro t
  have h := pair.1 (T+t) (by omega)
  have g := pair.2 (T+t) (by omega)
  unfold view
  rw [←Nat.add_assoc, ←show ((k-1:Nat):Int)=(k:Int)-1 by omega]
  simp only [show ¬(k:Int)<0 by omega,show ¬(((k-1:Nat):Int)<0) by omega,
    ite_false,Int.toNat_natCast]
  exact ⟨g,h⟩

/-- Two pairs q wheels apart that both keep the p-clock from a cannot end at equal words of 2p cells. -/
theorem settled_tile (law : Recurrence b) (root : b 0 0 = true) {j a p q : Nat}
    (wide : 2*p ≤ j) (hp : 0 < p) (hq : 0 < q) (lower : Pair b j a p) (upper : Pair b (j+q) a p)
    (tile : ∀ i, i ≤ j → j < i+2*p → b i a = b (i+q) a) : False := by
  have edge : Edge (view b a) := view_edge law root a
  have words : SameWord (view b a) (view b a) (j+q:Nat) (j:Nat) (2*p) := by
    intro i hi
    have e := tile (j-i) (by omega) (by omega)
    unfold view
    rw [Nat.add_zero, show ((j+q:Nat):Int)-i=((j-i+q:Nat):Int) by omega,
        show ((j:Nat):Int)-i=((j-i:Nat):Int) by omega]
    simp only [show ¬(((j-i:Nat):Int)<0) by omega, show ¬(((j-i+q:Nat):Int)<0) by omega,
      ite_false, Int.toNat_natCast]
    exact e.symm
  have := locate (view_law law a) (view_law law a) edge edge (by omega) hp
    (atFrame upper (by omega)) (atFrame lower (by omega)) words
  omega

/-- One lap of the clock may cross many wheels. If wheels i, i+1, …, i+q−1 are black at strictly
increasing dates from A on, the p-clock settled at wheel i by U ≤ A reaches wheel i+q by U+p+y, where
A+y is the date after the last of them. `P v y` records what is known of the date A+y on arrival at
wheel i+v. -/
theorem lap (law : Recurrence b) {i U A p q : Nat} (hi : 1 ≤ i) (hp : 0 < p)
    (start : Pair b i U p) (old : U ≤ A) {P : Nat → Nat → Prop} (P0 : P 0 0)
    (step : ∀ v y, v < q → P v y → ∃ t, y ≤ t ∧ b (i+v) (A+t) = true ∧ P (v+1) (t+1)) :
    ∃ y, P q y ∧ Pair b (i+q) (U+p+y) p := by
  obtain ⟨D,lo,hi',m,back⟩ : ∃ D, U ≤ D ∧ D < U+p ∧ ∃ m, D+m*p = A := by
    have small := Nat.mod_lt (A-U) hp
    have split := Nat.mod_add_div (A-U) p
    rw [Nat.mul_comm p] at split
    exact ⟨U+(A-U)%p,by omega,by omega,(A-U)/p,by omega⟩
  suffices h : ∀ v, v ≤ q → ∃ y, P v y ∧ Pair b (i+v) (D+y) p by
    obtain ⟨y,py,pair⟩ := h q (Nat.le_refl q)
    exact ⟨y,py,period_mono pair.1 (by omega),period_mono pair.2 (by omega)⟩
  intro v
  induction v with
  | zero => exact fun _ => ⟨0,P0,period_mono start.1 lo,period_mono start.2 lo⟩
  | succ v ih =>
    intro hv
    obtain ⟨y,py,l,r⟩ := ih (by omega)
    obtain ⟨t,ht,black,pt⟩ := step v y (by omega) py
    have now : b (i+v) (D+t)=true := by
      have h := period_mul r m (D+t) (Nat.add_le_add_left ht D)
      rw [←h, ←black]
      congr 1; omega
    have h := law.2.2 (i+v-1)
    rw [show i+v-1+1=i+v by omega, show i+v-1+2=i+(v+1) by omega] at h
    refine ⟨t+1,pt,?_,
      Rule30FrontLaw.reset_periodic h l r (Nat.add_le_add_left ht D) now⟩
    rw [show i+(v+1)-1=i+v by omega]
    exact period_mono r (by omega)

/-- If one lap from wheel k+j can cross any q ≤ 1+j/g wheels at c ticks each, the crossed distance
doubles every g laps, and wheel k+J is reached within g*E+1 laps when J ≤ 2^E. -/
theorem climb {k T p c g E A J : Nat} (hg : 0 < g) (start : Pair b k T p) (size : J ≤ 2^E)
    (age : T+(g*E+1)*p+c*J ≤ A)
    (hop : ∀ j q U, q ≤ 1+j/g → j+q ≤ J → U ≤ A → Pair b (k+j) U p →
      Pair b (k+j+q) (U+p+c*q) p) : Pair b (k+J) A p := by
  have date {n j : Nat} (hn : n ≤ g*E+1) (hj : j ≤ J) : T+n*p+c*j ≤ A := by
    have := Nat.mul_le_mul_right p hn
    have := Nat.mul_le_mul_left c hj
    omega
  have more {n j q : Nat} (hn : n ≤ g*E) (hq : q ≤ 1+j/g) (fit : j+q ≤ J)
      (h : Pair b (k+j) (T+n*p+c*j) p) : Pair b (k+(j+q)) (T+(n+1)*p+c*(j+q)) p := by
    have z := hop j q _ hq fit (date (by omega) (by omega)) h
    rwa [Nat.add_assoc k j q, show T+n*p+c*j+p+c*q=T+(n+1)*p+c*(j+q) by
      rw [Nat.succ_mul,Nat.mul_add]; omega] at z
  suffices h : ∀ E', E' ≤ E → ∃ j, j ≤ J ∧ (j=J ∨ 2^E' ≤ j) ∧
      Pair b (k+j) (T+(g*E'+1)*p+c*j) p by
    obtain ⟨j,hj,far,pair⟩ := h E (Nat.le_refl E)
    obtain rfl : j=J := by omega
    exact ⟨period_mono pair.1 age,period_mono pair.2 age⟩
  intro E'
  induction E' with
  | zero =>
    intro _
    refine ⟨0+min 1 J,by omega,by simp only [Nat.pow_zero]; omega,?_⟩
    simpa using more (n:=0) (j:=0) (q:=min 1 J) (Nat.zero_le _)
      (Nat.le_trans (Nat.min_le_left 1 J) (Nat.le_add_right 1 _)) (by omega) (by simpa using start)
  | succ E' ih =>
    intro hE
    obtain ⟨j0,h0,far,pair⟩ := ih (by omega)
    have laps : g*E'+g ≤ g*E := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left g hE
    have run : ∀ r, r ≤ g → ∃ j, j0 ≤ j ∧ j ≤ J ∧ (j=J ∨ (g+r)*j0 ≤ g*j) ∧
        Pair b (k+j) (T+(g*E'+1+r)*p+c*j) p := by
      intro r
      induction r with
      | zero => exact fun _ => ⟨j0,Nat.le_refl _,h0,Or.inr (Nat.le_refl _),pair⟩
      | succ r ih' =>
        intro hr
        obtain ⟨j,l,hj,grow,pj⟩ := ih' (by omega)
        have fall := Nat.lt_mul_div_succ j hg
        have hop' (q : Nat) := more (n:=g*E'+1+r) (j:=j) (q:=q)
        generalize j/g=w at fall hop'
        by_cases last : J ≤ j+(1+w)
        · refine ⟨j+(J-j),by omega,by omega,Or.inl (by omega),?_⟩
          exact hop' (J-j) (by omega) (by omega) (by omega) pj
        · refine ⟨j+(1+w),by omega,by omega,Or.inr ?_,
            hop' (1+w) (by omega) (Nat.le_refl _) (by omega) pj⟩
          have old := grow.resolve_left (by omega)
          rw [Nat.mul_succ] at fall
          rw [show g+(r+1)=(g+r)+1 by omega,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
          omega
    obtain ⟨j,l,hj,grow,pj⟩ := run g (Nat.le_refl g)
    refine ⟨j,hj,?_,?_⟩
    · rcases grow with h | h
      · exact Or.inl h
      · rcases far with e | e
        · omega
        · right
          have twice : 2*j0 ≤ j := by
            rw [←Nat.two_mul,Nat.mul_assoc,Nat.mul_left_comm] at h
            exact Nat.le_of_mul_le_mul_left h hg
          rw [Nat.pow_succ]; omega
    · rwa [show g*E'+1+g=g*(E'+1)+1 by rw [Nat.mul_succ]; omega] at pj

/-- An equality of two finite western prefixes certifies the onset. -/
theorem pair_of_return (law : Recurrence b) {k T p : Nat}
    (eq : ∀ j, j ≤ k → b j (T+p)=b j T) : Pair b k T p := by
  let c := fun i t => b i (t+p)
  have hc : Recurrence c := by
    unfold Recurrence c
    simp only [show ∀ t : Nat, t+1+p=t+p+1 by intro t; omega]
    exact ⟨fun t => law.1 _,fun t => law.2.1 _,fun i t => law.2.2 i _⟩
  have prior : Rule30ErrorEdge.Agree c b (k+1) T := fun j hj => eq j (by omega)
  have clock (j : Nat) (hj : j ≤ k) : PeriodFrom (b j) T p := by
    intro t ht
    have good := Rule30ErrorEdge.agree_after hc law prior (t-T) j (by omega)
    rwa [Nat.add_sub_of_le ht] at good
  exact ⟨clock _ (by omega),clock _ (by omega)⟩

end

section
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30RecurrentStrip (Clock dyadic_prefix_clock)
open Rule30RootedWhiteReturns (first_clock_loss)
open Rule30FirstLossBounds
def Prefix (b : Nat → Nat → Bool) (k T p : Nat) :=
  ∀ i, i ≤ k → PeriodFrom (b i) T p

private theorem liftClock {f : Nat → Bool} {T n m : Nat} (h : PeriodFrom f T (2^n))
    (le : n ≤ m) : PeriodFrom f T (2^m) := by
  intro t ht
  have c := period_mul h (2^(m-n)) t ht
  rwa [←Nat.pow_add,show m-n+n=m by omega] at c

private theorem pullClock {f : Nat → Bool} {p q T : Nat} (hq : 0 < q)
    (base : PeriodFrom f 0 q) (late : PeriodFrom f T p) : PeriodFrom f 0 p := by
  intro t _
  have h := Nat.le_mul_of_pos_right T hq
  rw [←period_mul base T (t+p) (by omega),show t+p+T*q=t+T*q+p by omega,
      late _ (by omega),period_mul base _ _ (by omega)]

/-- The recurrent copy. Delaying diagonal i by 2^i gives a solution of the same recurrence that is
periodic from tick 0 and agrees with diagonal i from tick 2^i on. -/
theorem recurrent_copy {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    ∃ d, Recurrence d ∧ d 0 0 = true ∧ PrefixClocks d ∧
      ∀ i, PeriodFrom (d i) 0 (2^i) ∧ ∀ t, 2^i ≤ t → d i t = b i t := by
  let d := fun i t => b i (t+2^i)
  have shifted (i t m : Nat) (fit : i ≤ m) : d i t = b i (t+2^m) := by
    have pos := Nat.two_pow_pos i
    have c := liftClock (uniform_period law i) fit (t+2^i) (by omega)
    have h := uniform_period law i (t+2^m)
      (by have := Nat.pow_le_pow_right (by decide : 0<2) fit; omega)
    rw [show t+2^m+2^i=t+2^i+2^m by omega,c] at h
    exact h
  have cycle (i : Nat) : PeriodFrom (d i) 0 (2^i) :=
    fun t _ => uniform_period law i (t+2^i) (by have := Nat.two_pow_pos i; omega)
  refine ⟨d, ⟨?_,?_,?_⟩,?_,?_,
    fun i => ⟨cycle i,fun t ht => uniform_period law i t (by omega)⟩⟩
  · intro t
    simp only [d,law.1]
  · intro t
    rw [shifted 1 _ 1 (by omega),shifted 0 _ 1 (by omega),shifted 1 t 1 (by omega),
      show t+1+2^1=t+2^1+1 by omega,law.2.1]
  · intro i t
    rw [shifted (i+2) (t+1) (i+2) (by omega),shifted i t (i+2) (by omega),
        shifted (i+1) t (i+2) (by omega),shifted (i+2) t (i+2) (by omega),
        show t+1+2^(i+2)=t+2^(i+2)+1 by omega,law.2.2]
  · exact (law.1 0).trans root
  · exact fun m => ⟨2^m,Nat.two_pow_pos _,fun i hi => liftClock (cycle i) hi⟩

/-- Gain g wheels if all first losses at this exponent have gap at least g. -/
def Gap (e g : Nat) : Prop :=
  ∀ {d : Nat → Nat → Bool} {a b : Nat}, Recurrence d → PrefixClocks d →
    FirstLoss d a e → NextWhite d a b → a+g ≤ b

theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 :=
  fun law clocks loss next => firstLoss_gap_ge_28_of_twelve_le law clocks he loss next

private theorem nextClock {d : Nat → Nat → Bool} {k e g : Nat}
    (law : Recurrence d) (root : d 0 0 = true) (clocks : PrefixClocks d)
    (hk : 1 ≤ k) (start : Clock d k (2^e)) (gap : Gap e g) :
    Clock d (k+g) (2^(e+1)) := by
  have each (i : Nat) : ∃ p, 0<p ∧ PeriodFrom (d i) 0 p := by
    obtain ⟨p,h,c⟩ := clocks i
    exact ⟨p,h,c i (by omega)⟩
  obtain ⟨a,low,_,prior,white,flip⟩ := first_clock_loss law root each (Nat.two_pow_pos e) hk start
  have loss : FirstLoss d a e := by
    refine ⟨prior,?_,white,flip⟩
    obtain ⟨u,c,minimal⟩ := dyadic_prefix_clock law root each a
    have ue : e ≤ u := by
      apply Nat.le_of_not_gt
      intro less
      have h := law.2.2 (a-1)
      rw [show a-1+2=a+1 by omega, show a-1+1=a by omega] at h
      have w : PeriodFrom (d (a+1)) 0 (2^(u+1)) := by
        rw [Nat.pow_succ,Nat.mul_comm]
        exact Rule30LeftReset.white_double h (c (a-1) (by omega)) (fun t _ => white t)
      have bad := liftClock w (show u+1 ≤ e by omega) 0 (by omega)
      rw [flip] at bad
      cases x : d (a+1) 0 <;> rw [x] at bad <;> contradiction
    exact fun q hq ok => Nat.le_trans (Nat.pow_le_pow_right (by decide) ue) (minimal q hq ok)
  obtain ⟨b,nxt⟩ := exists_next_white law root clocks a
  have fit := gap law clocks loss nxt
  have child : PeriodFrom (d (a+1)) 0 (2^(e+1)) := by
    intro t _
    rw [Nat.pow_succ,show t+2^e*2=t+2^e+2^e by omega,flip,flip,Bool.not_not]
  intro i hi
  by_cases small : i ≤ a
  · exact liftClock (prior i small) (by omega)
  · exact Rule30DoublingLanes.period_between_whites law clocks loss.white child nxt i
      (by omega) (by omega)

/-- A nonwhite driver resets within p. A white driver consumes no time. -/
private theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (later : ∃ s, PeriodFrom (b (k+1)) s p) : Prefix b (k+1) (T+p) p := by
  intro i hi
  by_cases small : i ≤ k
  · exact period_mono (start i small) (by omega)
  rw [show i=k+1 by omega]
  have h := law.2.2 (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at h
  by_cases black : ∃ t, T ≤ t ∧ b k t=true
  · obtain ⟨t,ht,bt⟩ := black
    exact reset_first_period h (start _ (by omega)) (start _ (by omega)) hp ht bt
  · obtain ⟨s,late⟩ := later
    have white (t : Nat) (ht : T ≤ t) : b k t=false := by
      cases c : b k t
      · rfl
      · exact False.elim (black ⟨t,ht,c⟩)
    have dbl : PeriodFrom (b (k+1)) T (2*p) :=
      Rule30LeftReset.white_double h (start _ (by omega)) white
    intro t ht
    have bound := Nat.le_mul_of_pos_right s (show 0<2*p by omega)
    rw [←period_mul dbl s (t+p) (by omega),show t+p+s*(2*p)=t+s*(2*p)+p by omega,
        late _ (by omega),period_mul dbl _ _ (by omega)]

/-- If every wheel to k+n eventually keeps the p-clock, the prefix reaches it at p ticks a wheel. -/
private theorem carryClock {b : Nat → Nat → Bool} (law : Recurrence b) {k T p n : Nat} (hk : 1 ≤ k)
    (hp : 0 < p) (start : Prefix b k T p) (final : ∀ i, i ≤ k+n → ∃ s, PeriodFrom (b i) s p) :
    Prefix b (k+n) (T+n*p) p := by
  suffices h : ∀ m, m ≤ n → Prefix b (k+m) (T+m*p) p from h n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; simpa using start
  | succ m ih =>
    intro hm
    rw [Nat.succ_mul,←Nat.add_assoc T]
    exact periodStep (k:=k+m) law (by omega) hp (ih (by omega)) (final _ (by omega))

/-- Every wheel of a recurrent copy inherits the clock of a settled prefix. -/
private theorem copyClock {b d : Nat → Nat → Bool} {k T p : Nat}
    (matchD : ∀ i, PeriodFrom (d i) 0 (2^i) ∧ ∀ t, 2^i ≤ t → d i t=b i t)
    (start : Prefix b k T p) (i : Nat) (hi : i ≤ k) : PeriodFrom (d i) 0 p := by
  apply pullClock (T:=T+2^i) (Nat.two_pow_pos i) (matchD i).1
  intro t ht
  have := Nat.two_pow_pos i
  rw [(matchD i).2 _ (by omega),(matchD i).2 t (by omega),start i hi t (by omega)]

private theorem backClock {b d : Nat → Nat → Bool} {i p : Nat}
    (matchD : ∀ t, 2^i ≤ t → d i t=b i t) (per : PeriodFrom (d i) 0 p) :
    ∃ s, PeriodFrom (b i) s p :=
  ⟨2^i,fun t ht => by rw [←matchD _ (by omega),←matchD t ht,per t (by omega)]⟩

/-- Either the p-clock crosses the next n wheels at p ticks each, or one of those wheels turns white
for good and the wheel two above it turns black for good. No dyadic assumption on p is needed. -/
theorem prefix_or_anchor {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p) (n : Nat) :
    Prefix b (k+n) (T+n*p) p ∨ ∃ w, k ≤ w ∧ w < k+n ∧
      (∀ t, T+(w-k)*p ≤ t → b w t=false) ∧ (∀ t, T+(w-k+4)*p ≤ t → b (w+2) t=true) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent_copy law root
  have each (i : Nat) : ∃ q, 0 < q ∧ PeriodFrom (d i) 0 q := by
    obtain ⟨q,hq,c⟩ := clocks i
    exact ⟨q,hq,c i (by omega)⟩
  have settle {i U q : Nat} {c : Bool} (hq : 0 < q) (per : PeriodFrom (b i) U q)
      (dc : ∀ t, d i t=c) (t : Nat) (ht : U ≤ t) : b i t=c := by
    have le : 2^i ≤ 2^i*q := Nat.le_mul_of_pos_right _ hq
    rw [←period_mul per (2^i) t ht,←(matchD i).2 (t+2^i*q) (by omega),dc]
  obtain ⟨w,lo,_,prior,white,anti⟩ :=
    first_clock_loss hd h0 each hp hk (copyClock matchD start)
  by_cases far : k+n ≤ w
  · exact Or.inl (carryClock law hk hp start
      (fun i hi => backClock (matchD i).2 (prior i (by omega))))
  obtain ⟨v,rfl⟩ : ∃ v, w=k+v := ⟨w-k,by omega⟩
  have pw := carryClock (n:=v) law hk hp start (fun i hi => backClock (matchD i).2 (prior i hi))
  obtain ⟨u,hu⟩ : ∃ u, d (k+v+1) u=true := by
    cases h : d (k+v+1) 0 with
    | true => exact ⟨0,h⟩
    | false => exact ⟨0+p,by rw [anti 0,h]; rfl⟩
  have latch (r : Nat) : d (k+v+2) (u+1+r)=true := by
    induction r with
    | zero => rw [Nat.add_zero,hd.2.2,white,hu]; rfl
    | succ r ih => rw [←Nat.add_assoc,hd.2.2,white,ih]; simp
  obtain ⟨q,hq,cycle⟩ := each (k+v+2)
  have black (t : Nat) : d (k+v+2) t=true := by
    have le : u+1 ≤ (u+1)*q := Nat.le_mul_of_pos_right _ hq
    rw [←period_mul cycle (u+1) t (Nat.zero_le _),←latch (t+(u+1)*q-(u+1))]
    congr 1; omega
  have twice := carryClock (n:=2) law (by omega : 1 ≤ k+v) (by omega : 0 < 2*p)
    (fun i hi => period_double (pw i hi)) (fun i hi => backClock (matchD i).2 (by
      by_cases small : i ≤ k+v
      · exact period_double (prior i small)
      by_cases one : i=k+v+1
      · intro t _
        rw [one,show t+2*p=t+p+p by omega,anti,anti,Bool.not_not]
      · intro t _
        rw [show i=k+v+2 by omega,black,black]))
  refine Or.inr ⟨k+v,lo,by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨settle hp (pw _ (Nat.le_refl _)) white,?_⟩
  rw [show T+(v+4)*p=T+v*p+2*(2*p) by rw [Nat.add_mul]; omega]
  exact settle (by omega) (twice _ (Nat.le_refl _)) black

theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2^e)) (gap : Gap e g) :
    Prefix b (k+g) (T+g*2^(e+1)) (2^(e+1)) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent_copy law root
  have c := nextClock hd h0 clocks hk (copyClock matchD start) gap
  exact carryClock law hk (Nat.two_pow_pos _) (fun i hi => liftClock (start i hi) (by omega))
    (fun i hi => backClock (matchD i).2 (c i hi))
end

section
open Rule30Diagonals Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30FourFrontsBase Rule30FourFronts
open Rule30FourLeftSides Rule30Prize
def depth (n : Nat) : Nat := 87866+23*n+5*(n-8)
def onset (p : Nat) : Nat := 176679+56*p

variable {b : Nat → Nat → Bool}

private theorem initialClock (law : Recurrence b) (root : b 0 0=true) :
    Prefix b 87866 177575 16 := by
  obtain ⟨s,hs,h⟩ := forced_front_four_uniform law root
  have useStrip (v : Nat) (returns : Rule30UniversalLeftSide.rowAt 87867 v 16=v)
      (eq : OnStrip b v s 177560 87866) : Prefix b 87866 177575 16 := by
    intro i hi t ht
    have u := eq i hi (t-s) (by omega)
    have w := eq i hi (t-s+16) (by omega)
    rw [show t-s+16+s=t+16 by omega,Sp_add_mul returns i (t-s) 1] at w
    rw [show t-s+s=t by omega] at u
    exact w.trans u.symm
  rcases h with h|h|h|h
  · exact useStrip _ A0_return h
  · exact useStrip _ A1_return h
  · exact useStrip _ B0_return h
  · exact useStrip _ B1_return h

/-- Settling from the moving edge at every clock scale. -/
theorem boundary (law : Recurrence b) (root : b 0 0=true) (n : Nat) :
    Prefix b (depth n) (onset (2^(4+n))) (2^(4+n)) := by
  induction n with
  | zero => exact initialClock law root
  | succ n ih =>
    have bound : 1 ≤ depth n := by unfold depth; omega
    have step (g : Nat) (size : g ≤ 28) (de : depth (n+1)=depth n+g)
        (h : Gap (4+n) g) : Prefix b (depth (n+1)) (onset (2^(4+(n+1)))) (2^(4+(n+1))) := by
      have z := advance law root bound ih h
      intro i hi
      rw [de] at hi
      apply period_mono (z i hi)
      have mul := Nat.mul_le_mul_right (2^(4+n+1)) size
      unfold onset
      rw [show 4+(n+1)=4+n+1 by omega,Nat.pow_succ]
      rw [Nat.pow_succ] at mul
      omega
    by_cases large : 8 ≤ n
    · exact step 28 (by omega) (by unfold depth; omega) (gap28 (by omega))
    · apply step 23 (by omega) (by unfold depth; omega)
      intro d a b hd clocks loss next
      exact Rule30FirstLossBounds.firstLoss_gap_ge_23_of_two_le hd clocks (by omega) loss next

/-- Every rung of the ladder as a pair. -/
theorem boundary_pair (law : Recurrence b) (root : b 0 0=true) (n : Nat) :
    Pair b (depth n) (onset (2^(4+n))) (2^(4+n)) :=
  ⟨boundary law root n _ (Nat.sub_le _ _),boundary law root n _ (Nat.le_refl _)⟩

/-- With l = ⌊log₂ ⌊log₂ a⌋⌋, the rung n = ⌊log₂ a⌋−l−5−c leaves room in a for 2^c log₂ a periods. -/
theorem log_rung {a c : Nat} (large : 131072 ≤ a) (hc : c ≤ 8) :
    ∃ n, n+a.log2.log2+5+c=a.log2 ∧ 4 ≤ a.log2.log2 ∧ a.log2.log2+13 ≤ a.log2 ∧
      2^c*((a.log2+1)*2^(4+n)) ≤ a ∧ 2^c*(32*2^(4+n)) ≤ a := by
  have hM : 17 ≤ a.log2 := (Nat.le_log2 (by omega)).2 large
  have below : 2^a.log2 ≤ a := Nat.log2_self_le (by omega)
  generalize a.log2=M at *
  have hl : 4 ≤ M.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have lower : 2^M.log2 ≤ M := Nat.log2_self_le (by omega)
  have upper : M < 2^(M.log2+1) := Nat.lt_log2_self
  generalize M.log2=l at *
  have room : l+13 ≤ M := by
    by_cases four : l=4
    · omega
    · have := Nat.lt_two_pow_self (n:=l-5)
      have e : 2^l=2^(l-5)*32 := by rw [show l=l-5+5 by omega,Nat.pow_add]; simp
      omega
  refine ⟨M-l-5-c,by omega,hl,room,?_,?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ upper)) (Nat.le_trans ?_ below)
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine Nat.le_trans ?_ below
    rw [show 32=2^5 by rfl,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end

end Rule30Submission.Rule30ClockReach

/- Rule30BlackClockReach, new. -/
namespace Rule30Submission.Rule30BlackClockReach
set_option autoImplicit false

open Rule30Realization Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach
open Rule30AlternatingPreimageSync (alternate black_tail_sync)
variable {b : Nat → Nat → Bool}

/-- Before a black run the row alternates. s rows before the run starts at distance m from the edge,
the cells at distances m−s−d with 4s ≤ d < s+L read black exactly for even d. -/
theorem black_tail (law : Recurrence b) {a m L s d : Nat} (hs : s ≤ a) (near : 4*s ≤ d)
    (far : d < s+L) (fit : s+d ≤ m) (run : ∀ t, t < L → b (m+t) (a+t)=true) :
    b (m-s-d) (a-s) = alternate true d := by
  obtain ⟨x,left,row⟩ := Rule30ErrorEdge.exists_configuration law (a-s)
  have h := black_tail_sync (fun q => evol x 0 (q+(m-s:Nat))) s L d (by
    intro t lo hi
    have e := row (m-s+t) t
    unfold Ld at e
    rw [Rule30SuperluminalWaves.evol_shift, show (0:Int)+(m-s:Nat)=0-t+(m-s+t:Nat) by omega]
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · rw [show m-s+t=m+(t-s) by omega,show a-s+t=a+(t-s) by omega]
      exact run _ (by omega)) near far
  have e := row (m-s-d) 0
  unfold Ld at e
  rw [show -(d:Int)+(m-s:Nat)=0-(0:Nat)+(m-s-d:Nat) by omega,e] at h
  exact h

private theorem alternate_congr {d e : Nat} (h : d%2=e%2) : alternate true d=alternate true e := by
  unfold alternate; rw [h]

/-- If wheels k−1 and k repeat with period p ≤ 2^e from T, a long black run at distance m reads out
an alternating stripe that carries the p-clock 4p wheels further, faster at each lap. -/
theorem black_run_of_pair (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e) (start : Pair b k T p)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) : 5*L+3*k ≤ 3*m+23 := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨s,r,hr,hm⟩ : ∃ s r, r < 5 ∧ m=k+5*s+r := ⟨(m-k)/5,(m-k)%5,by omega,by omega⟩
  obtain ⟨A,ha⟩ : ∃ A, a=A+s := ⟨a-s,by omega⟩
  have stripe (j x : Nat) (h1 : j ≤ 5*x) (h2 : 2*x ≤ j+3) (h3 : x ≤ s) :
      b (k+j) (A+x)=alternate true (m-(s-x)-(k+j)) := by
    have h := black_tail law (s:=s-x) (d:=m-(s-x)-(k+j)) (by omega : s-x ≤ a)
      (by omega) (by omega) (by omega) run
    rwa [show m-(s-x)-(m-(s-x)-(k+j))=k+j by omega,show a-(s-x)=A+x by omega] at h
  have carried (J : Nat) (hJ : J ≤ 4*p) : Pair b (k+J) A p := by
    apply climb (g:=2) (c:=1) (E:=e+2) (by decide) start
    · rw [Nat.pow_add]; omega
    · rw [show 2*(e+2)+1=2*e+5 by omega]
      have : (2*e+9)*p=(2*e+5)*p+4*p := by rw [←Nat.add_mul]
      omega
    intro j q U hq fit old pair
    obtain ⟨x,h1,h2,h3⟩ : ∃ x, j ≤ 5*x ∧ 2*(x+q) ≤ j+q+4 ∧ (m-(s-x)-(k+j))%2=0 := by
      by_cases even : (m-(s-(j+4)/5)-(k+j))%2=0
      · exact ⟨(j+4)/5,by omega,by omega,even⟩
      · exact ⟨(j+4)/5+1,by omega,by omega,by omega⟩
    obtain ⟨y,hy,h⟩ := lap law (A:=A+x) (q:=q) (P:=fun v y => y=v) (by omega : 1 ≤ k+j) hp pair
      (by omega) rfl (by
        intro v y hv hy
        refine ⟨v,Nat.le_of_eq hy,?_,rfl⟩
        rw [Nat.add_assoc k,Nat.add_assoc A,stripe (j+v) (x+v) (by omega) (by omega) (by omega),
          alternate_congr (e:=0) (by omega)]
        rfl)
    rwa [hy,show U+p+q=U+p+1*q by omega] at h
  have hi := carried (4*p) (Nat.le_refl _)
  have lo := carried (4*p-2) (by omega)
  refine settled_tile law root (j:=k+(4*p-2)) (a:=A+p) (p:=p) (q:=2) (by omega) hp (by decide)
    ⟨period_mono lo.1 (by omega),period_mono lo.2 (by omega)⟩ ?_ ?_
  · rw [show k+(4*p-2)+2=k+4*p by omega]
    exact ⟨period_mono hi.1 (by omega),period_mono hi.2 (by omega)⟩
  · intro i l h
    obtain ⟨j,rfl⟩ : ∃ j, i=k+j := ⟨i-k,by omega⟩
    rw [Nat.add_assoc,stripe j p (by omega) (by omega) (by omega),
      stripe (j+2) p (by omega) (by omega) (by omega)]
    exact alternate_congr (by omega)

/-- Two equal western prefixes, one period apart, suffice. -/
theorem black_run_of_return (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e) (eq : ∀ j, j ≤ k → b j (T+p)=b j T)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) : 5*L+3*k ≤ 3*m+23 :=
  black_run_of_pair law root hk hp hpe (pair_of_return law eq) age width run

/-- A black run longer than that forces the two prefixes to differ. -/
theorem black_forced_disagreement (law : Recurrence b) (root : b 0 0=true) {k T p e a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (hpe : p ≤ 2^e)
    (age : 5*(T+(2*e+9)*p)+m ≤ 5*a+k) (width : k+10*p+10 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) (long : 3*m+23 < 5*L+3*k) :
    ∃ j, j ≤ k ∧ b j (T+p) ≠ b j T := by
  apply Classical.byContradiction
  intro no
  have := black_run_of_return law root hk hp hpe
    (fun j hj => Classical.byContradiction fun bad => no ⟨j,hj,bad⟩) age width run
  omega

/-- Black runs between half and twice the age inside the moving edge. -/
theorem black_run_log (law : Recurrence b) (root : b 0 0=true) {a m L : Nat}
    (lo : a ≤ 2*m) (hi : m ≤ 2*a) (old : m+1048576 ≤ 5*a)
    (run : ∀ t, t < L → b (m+t) (a+t)=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*m := by
  obtain ⟨n,hn,hl,hM,room,most⟩ := log_rung (a:=a) (c:=4) (by omega) (by decide)
  have h (age : 5*(onset (2^(4+n))+(2*(4+n)+9)*2^(4+n))+m ≤ 5*a+depth n)
      (width : depth n+10*2^(4+n)+10 ≤ m) := black_run_of_pair law root
    (by unfold depth; omega) (Nat.two_pow_pos _) (Nat.le_refl _) (boundary_pair law root n)
    age width run
  suffices fits : 5*(onset (2^(4+n))+(2*(4+n)+9)*2^(4+n))+m ≤ 5*a+depth n ∧
      depth n+10*2^(4+n)+10 ≤ m by
    have := h fits.1 fits.2
    unfold depth at this
    omega
  clear h run
  have small : a.log2=17 ∨ a.log2=18 ∨ 524288 ≤ a := by
    by_cases big : 19 ≤ a.log2
    · exact Or.inr (Or.inr ((Nat.le_log2 (by omega)).1 big))
    · omega
  rcases small with e | e | big
  · rw [e] at hn
    obtain rfl : n=4 := by rw [show Nat.log2 17=4 by decide +kernel] at hn; omega
    unfold onset depth; omega
  · rw [e] at hn
    obtain rfl : n=5 := by rw [show Nat.log2 18=4 by decide +kernel] at hn; omega
    unfold onset depth; omega
  · have pn : 2^8 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
    generalize 2^(4+n)=p at *
    have scale : a.log2*256 ≤ a.log2*p := Nat.mul_le_mul_left _ pn
    have cost : (2*(4+n)+9)*p ≤ (2*a.log2)*p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.mul_assoc] at cost
    rw [Nat.add_mul,Nat.one_mul] at room
    unfold onset depth
    omega

/-- Every column of every configuration with a leftmost black cell. -/
theorem every_column_black {x : Int → Bool} {lo i : Int} (left : ∀ j, j < lo → x j=false)
    (black : x lo=true) {a m L : Nat} (whereAt : (m:Int)=a+i-lo)
    (near : a ≤ 2*m) (far : m ≤ 2*a) (old : m+1048576 ≤ 5*a)
    (run : ∀ t, t < L → evol x (a+t) i=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*m := by
  have root : Ld x lo 0 0=true := by simpa [Ld,evol] using black
  apply black_run_log (Ld_recurrence left) root near far old
  intro t ht
  unfold Ld
  rw [show lo-↑(a+t:Nat)+↑(m+t:Nat)=i by omega]
  exact run t ht

/-- The single-seed centre. -/
theorem seed_black_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=true) :
    5*L+84*(a.log2-a.log2.log2)+262699 ≤ 3*a := by
  refine every_column_black (x:=seed) (lo:=0) (i:=0) (fun j hj => ?_) rfl (by omega)
    (by omega) (by omega) (by omega) (fun t ht => ?_)
  · simp [seed,show j ≠ 0 by omega]
  · rw [evol_seed]; exact run t ht

end Rule30Submission.Rule30BlackClockReach

/- Rule30CoupledClockEntry, new. -/
namespace Rule30Submission.Rule30CoupledClockEntry
set_option autoImplicit false

open Rule30Jen Rule30Realization Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach
/-- Along every leftward diagonal the evolution of `e` waits at most w ticks for a black cell. -/
def Waits (e : Int → Bool) (w : Nat) : Prop :=
  ∀ (t : Nat) (p : Int), ∃ r, r ≤ w ∧ evol e (t+r) (p-r)=true

section
variable {c e : Int → Bool} {W S H : Nat}

/-- Suppose c is white left of −W, its left diagonals k−1 and k repeat with period p from T, and at
date S its cells at depths 0 to H are those of a q-periodic row e whose diagonals wait at most w
ticks. Then H + k < W + S + 2w: the match stops at most 2w cells beyond diagonal k. -/
theorem periodic_row_of_pair {k T p q w E : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true)
    (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) (pair : Pair (Ld c (-(W:Int))) k T p)
    (size : 2*p+q-1 ≤ 2^E) (age : T+((2*w+1)*E+1)*p+(w+1)*(2*p+q-1) ≤ S)
    (inside : k+(2*p+q-1) ≤ W+S) (period : ∀ p : Int, e (p+q)=e p) (wait : Waits e w)
    (row : ∀ d : Nat, d ≤ H → evol c S (-(d:Int))=e (-(d:Int))) : H+k < W+S+2*w := by
  apply Nat.lt_of_not_ge
  intro deep
  have law := Ld_recurrence white
  have root : Ld c (-(W:Int)) 0 0=true := by simpa [Ld,evol] using black
  have cone (j x : Nat) (h1 : 2*x ≤ j+2*w) (h2 : k+j ≤ W+S) :
      Ld c (-(W:Int)) (k+j) (S+x)=evol e x ((k+j:Nat)-(W:Int)-S-x) := by
    unfold Ld
    rw [show -(W:Int)-(S+x:Nat)+(k+j:Nat)=(k+j:Nat)-(W:Int)-S-x by omega,
      ←Rule30PeriodThreeCoupledEntry.evol_add]
    apply Rule30EvasivenessCertificate.evol_cone
    intro z l r
    have h := row (-z).toNat (by omega)
    rwa [show -((-z).toNat:Int)=z by omega] at h
  have carried (J : Nat) (hJ : J ≤ 2*p+q-1) : Pair (Ld c (-(W:Int))) (k+J) S p := by
    apply climb (g:=2*w+1) (c:=w+1) (E:=E) (by omega) pair (Nat.le_trans hJ size)
      (by have := Nat.mul_le_mul_left (w+1) hJ; omega)
    intro j n U hn fit old start
    obtain ⟨y,hy,h⟩ := lap law (q:=n) (P:=fun v y => y ≤ v*(w+1)) (by omega : 1 ≤ k+j) hp start old
      (Nat.zero_le _) (by
        intro v y hv hy
        obtain ⟨r,hr,hit⟩ := wait y ((k+j+v:Nat)-(W:Int)-S-y)
        have far : v*(2*w+1) ≤ j := Nat.le_trans
          (Nat.mul_le_mul_right _ (by omega : v ≤ j/(2*w+1))) (Nat.div_mul_le_self _ _)
        rw [Nat.mul_add,Nat.mul_left_comm] at far
        have next : (v+1)*(w+1)=v*w+v+(w+1) := by rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_add,Nat.mul_one] at hy
        refine ⟨y+r,Nat.le_add_right _ _,?_,by omega⟩
        rw [Nat.add_assoc k j v,cone _ _ (by omega) (by omega),←hit]
        congr 1; omega)
    have cost : n*(w+1)=(w+1)*n := Nat.mul_comm _ _
    exact ⟨period_mono h.1 (by omega),period_mono h.2 (by omega)⟩
  refine settled_tile law root (j:=k+(2*p-1)) (a:=S) (p:=p) (q:=q) (by omega) hp hq
    (carried _ (by omega)) ?_ ?_
  · rw [show k+(2*p-1)+q=k+(2*p+q-1) by omega]
    exact carried _ (Nat.le_refl _)
  · intro i l h
    obtain ⟨j,rfl⟩ : ∃ j, i=k+j := ⟨i-k,by omega⟩
    have a := cone j 0 (by omega) (by omega)
    have b := cone (j+q) 0 (by omega) (by omega)
    rw [Nat.add_zero] at a b
    rw [Nat.add_assoc,a,b]
    refine (period _).symm.trans ?_
    show e _=e _
    congr 1; omega

/-- For a leftmost black cell at −W and date S ≥ T ≥ 262144, a row that repeats with period at most
12 and waits at most 5 ticks on its diagonals cannot be matched further than this. -/
theorem periodic_row_stop {T q w : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true)
    (old : 262144 ≤ T) (since : T ≤ S) (hq : 0 < q) (hq' : q ≤ 12) (hw : w ≤ 5)
    (period : ∀ p : Int, e (p+q)=e p) (wait : Waits e w)
    (row : ∀ d : Nat, d ≤ H → evol c S (-(d:Int))=e (-(d:Int))) :
    H+28*(T.log2-T.log2.log2)+87546 < W+S+2*w := by
  obtain ⟨n,hn,hl,hM,room,most⟩ := log_rung (a:=T) (c:=5) (by omega) (by decide)
  have law := Ld_recurrence white
  have root : Ld c (-(W:Int)) 0 0=true := by simpa [Ld,evol] using black
  have reach : depth n+(2*2^(4+n)+q-1) ≤ T ∧
      onset (2^(4+n))+(11*(n+6)+1)*2^(4+n)+6*(2*2^(4+n)+q-1) ≤ T := by
    by_cases first : T.log2=18
    · rw [first] at hn
      obtain rfl : n=4 := by rw [show Nat.log2 18=4 by decide +kernel] at hn; omega
      unfold onset depth; omega
    · have big : 524288 ≤ T := by
        have : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 old
        exact (Nat.le_log2 (by omega)).1 (by omega : 19 ≤ T.log2)
      have pn : 2^7 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
      generalize 2^(4+n)=p at *
      have scale : T.log2*128 ≤ T.log2*p := Nat.mul_le_mul_left _ pn
      have cost : (11*(n+6)+1)*p ≤ (11*T.log2)*p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_assoc] at cost
      rw [Nat.add_mul,Nat.one_mul] at room
      unfold onset depth
      omega
  have h := periodic_row_of_pair (E:=n+6) white black (by unfold depth; omega) (Nat.two_pow_pos _) hq
    (boundary_pair law root n)
    (by
      have : 2^(n+6)=4*2^(4+n) := by rw [show n+6=2+(4+n) by omega,Nat.pow_add]
      have : 2^4 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    (by
      have a : ((2*w+1)*(n+6)+1)*2^(4+n) ≤ (11*(n+6)+1)*2^(4+n) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
      have b : (w+1)*(2*2^(4+n)+q-1) ≤ 6*(2*2^(4+n)+q-1) := Nat.mul_le_mul_right _ (by omega)
      omega)
    (by omega) period wait row
  unfold depth at h
  omega
end

/-- The logarithmic budget is smaller than the date. -/
private theorem budget_small {T : Nat} (old : 262144 ≤ T) :
    28*(T.log2-T.log2.log2)+88000 ≤ T := by
  have hM : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 old
  have below : 2^T.log2 ≤ T := Nat.log2_self_le (by omega)
  have grow := Nat.lt_two_pow_self (n:=T.log2-18)
  have split : 2^T.log2=2^(T.log2-18)*262144 := by
    conv => lhs; rw [show T.log2=T.log2-18+18 by omega,Nat.pow_add]
  omega

private theorem seed_white (p : Int) (hp : p < -((0:Nat):Int)) : seed p=false := by
  simp [seed,show p ≠ 0 by omega]

private theorem seed_black : seed (-((0:Nat):Int))=true := by simp [seed]

section
open Rule30Ether Rule30PeriodFourSkeleton Rule30PeriodFourCoupled0011
theorem reference_period (p : Int) : reference (p+(7:Nat))=reference p :=
  ether_congr (by omega) rfl

private theorem ether_wait : ∀ (j : Fin 7) (u : Fin 4),
    ∃ r : Fin 6, ether (j.val+7-r.val) (u.val+r.val)=true := by decide +kernel

theorem reference_waits : Waits reference 5 := by
  intro t p
  obtain ⟨r,hr⟩ := ether_wait ⟨((p+4)%7).toNat,by omega⟩ ⟨t%4,by omega⟩
  refine ⟨r.val,by omega,?_⟩
  rw [evol_reference,←hr]
  have := r.isLt
  exact ether_congr (by dsimp only; omega) (by dsimp only; omega)

/-- If the centre follows `0011` on [T,T+N] with T ≥ 262144 and N is a multiple of four at least the
western depth minus the logarithmic budget, then column 1 or column 2 is black at T+N. -/
theorem coupled_enters_0011_log {c : Int → Bool} {W T N : Nat}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (phase : N%4=0) (late : W+T ≤ N+28*(T.log2-T.log2.log2)+87536)
    (clk : ∀ j, j ≤ N → evol c (T+j) 0=decide (2 ≤ j%4)) : gate c (T+N)=true := by
  cases h : gate c (T+N) with
  | true => rfl
  | false =>
    have row := miss_forces_ether (c:=evol c T) (N:=N)
      (fun j hj => by rw [Rule30PeriodThreeCoupledEntry.evol_add]; exact clk j hj) phase
      (by unfold gate at h ⊢; rwa [Rule30PeriodThreeCoupledEntry.evol_add,
            Rule30PeriodThreeCoupledEntry.evol_add])
    have := periodic_row_stop white black old (Nat.le_refl T) (q:=7) (w:=5) (by decide) (by decide)
      (by decide) reference_period reference_waits row
    omega

theorem centre_0011_coupled_log {T N : Nat} (old : 262144 ≤ T) (phase : N%4=0)
    (late : T ≤ N+28*(T.log2-T.log2.log2)+87536)
    (clk : ∀ j, j ≤ N → cell (T+j) 0=decide (2 ≤ j%4)) :
    (cell (T+N) 1 || cell (T+N) 2)=true := by
  have h := coupled_enters_0011_log (c:=seed) (W:=0) seed_white seed_black old phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj)
  unfold gate at h
  rwa [evol_seed,evol_seed] at h

/-- `Rule30PeriodFourSkeleton.skeleton_0011` from an explicit age below 2T. -/
theorem skeleton_0011_coupled_log {T : Nat} (old : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0=K0011.wAt ((t-T)%4)) :
    ∀ t, 2*T ≤ t+28*(T.log2-T.log2.log2)+87533 →
      ((t-T)%4=1 → cell t 1=true) ∧ ((t-T)%4=2 → cell t 1=true) ∧
      ((t-T)%4=3 → cell t 1=false) := by
  intro t ht
  have small := budget_small old
  obtain ⟨n,hn,le,near⟩ : ∃ n, n%4=0 ∧ T+n ≤ t ∧ t < T+n+4 :=
    ⟨t-T-(t-T)%4,by omega,by omega,by omega⟩
  have clk (j : Nat) : evol seed (T+j) 0=decide (2 ≤ j%4) := by
    rw [evol_seed,h (T+j) (by omega),Nat.add_sub_cancel_left,wAt_0011 _ (Nat.mod_lt _ (by decide))]
  have hit := coupled_enters_0011_log (c:=seed) (W:=0) seed_white seed_black old hn (by omega)
    (fun j _ => clk j)
  obtain ⟨one,two,off⟩ := response_0011 (c:=seed) (t:=T+n)
    ((clk n).trans (decide_eq_false (by omega)))
    ((clk (n+1)).trans (decide_eq_false (by omega)))
    ((clk (n+2)).trans (decide_eq_true (by omega))) hit
  rw [evol_seed] at one two off
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_⟩
  · rwa [show t=T+n+1 by omega]
  · rwa [show t=T+n+2 by omega]
  · rwa [show t=T+n+3 by omega]
end

section
open Rule30Ether Rule30EtherThree
open Rule30PeriodThreeCoupledEntry
private theorem ether3_wait : ∀ (j : Fin 12) (u : Fin 3),
    ∃ r : Fin 4, ether3 (j.val+12-r.val) (u.val+r.val)=true := by decide +kernel

theorem etherConf_period (j s : Nat) (p : Int) :
    evol (etherConf j) s (p+(12:Nat))=evol (etherConf j) s p := by
  rw [evol_etherConf,evol_etherConf]
  exact ether3_congr (by omega) rfl

theorem etherConf_waits (j : Nat) : Waits (etherConf j) 3 := by
  intro t p
  obtain ⟨r,hr⟩ := ether3_wait ⟨((p+(j:Int))%12).toNat,by omega⟩ ⟨t%3,by omega⟩
  refine ⟨r.val,by omega,?_⟩
  rw [evol_etherConf,←hr]
  have := r.isLt
  exact ether3_congr (by dsimp only; omega) (by dsimp only; omega)

/-- A gate beside `011` cannot stay constant for r periods from age T ≥ 262144 unless 3r falls short
of the depth of the western edge by the logarithmic budget. -/
theorem constant_gate_011_log {c : Int → Bool} {W T r : Nat} {g : Bool}
    (white : ∀ p, p < -(W:Int) → c p=false) (black : c (-(W:Int))=true) (old : 262144 ≤ T)
    (clk : ∀ j, j ≤ 3*r → evol c (T+j) 0=wordAt3 w011 j)
    (same : ∀ k, k < r → evol c (T+3*k) 1=g) :
    3*r+28*(T.log2-T.log2.log2)+87541 ≤ W+T := by
  have row := constant_gate_forces_west_ether (c:=evol c T) (b:=g) (r:=r)
    (fun j hj => by rw [evol_add]; exact clk j hj) (fun k hk => by rw [evol_add]; exact same k hk)
  have := periodic_row_stop white black old (Nat.le_refl T) (q:=12) (w:=3) (by decide) (by decide)
    (by decide) (etherConf_period _ 0) (etherConf_waits _) row
  omega

end

end Rule30Submission.Rule30CoupledClockEntry

/- Rule30DrivenClockWindow, new. -/
namespace Rule30Submission.Rule30DrivenClockWindow
set_option autoImplicit false

open Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ClockReach
open Rule30DrivenWindow (moving movingWest)
open Rule30DrivenWindow.Carpet (History Window periodic_carpet)
open Rule30DrivenLogWindow (LeftmostAt shift_to_edge)
/-- From any date S on, the wheels up to S+1 of a driven west are the wheels of a free one. -/
theorem free_wheels {x : History} (hx : Rule30DrivenWest.West x) (S : Nat) :
    ∃ b, Recurrence b ∧ b 0 0=true ∧ ∀ t i, i ≤ S+1 → b i t=x (S+t) i := by
  let z := fun p : Int => if p ≤ (S:Int)+1 then x S p else false
  have left (p : Int) (hp : p < 0) : z p=false := by simp [z,hx.dark S p hp]
  have start (i : Nat) (hi : i ≤ S+1) : Ld z 0 i 0=x S i := by
    simp [Ld,Rule30Realization.evol,z,show (i:Int) ≤ S+1 by omega]
  have law := Ld_recurrence left
  refine ⟨Ld z 0,law,by rw [start 0 (by omega)]; exact hx.edge S,fun t => ?_⟩
  induction t with
  | zero => exact start
  | succ t ih =>
    intro i hi
    match i with
    | 0 => exact (law.1 t).trans ((ih 0 hi).trans ((hx.edge _).trans (hx.edge _).symm))
    | 1 =>
      rw [law.2.1,ih 0 (by omega),ih 1 hi,←Nat.add_assoc,hx.step _ _ (by omega),
        hx.dark _ ((1:Nat)-2) (by omega)]
      exact (Bool.false_xor _).symm
    | i+2 =>
      rw [law.2.2,ih i (by omega),ih (i+1) (by omega),ih (i+2) hi,←Nat.add_assoc,
        hx.step _ _ (by omega),show ((i+2:Nat):Int)-2=i by omega,
        show ((i+2:Nat):Int)-1=(i+1:Nat) by omega]
      rfl

/-- A rung n of the ladder that fits age a ≥ 2^(2p+18) together with a carpet of width at most 4^p. -/
private theorem window_rung {p a : Nat} (hp : 0 < p) (large : 2^(2*p+18) ≤ a) :
    ∃ n B Q, B=2^(4+n) ∧ Q=2^(2*p) ∧ a.log2 ≤ 2*p+19+2*n ∧
      2*depth n+2*B+2*Q+onset B+(2*B+Q+3)*B ≤ a ∧
      (2*(p*Q) ≤ depth n+Q → depth n+2*B+2*Q+3+(4*Q+1)*((depth n+Q)/2) ≤ a) := by
  have pos : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have hC : 2*p+18 ≤ a.log2 := (Nat.le_log2 pos).2 large
  refine ⟨(a.log2-(2*p+18))/2,_,_,rfl,rfl,by omega,?_⟩
  have fit : 2^(10+(2*p+(4+(a.log2-(2*p+18))/2+(4+(a.log2-(2*p+18))/2)))) ≤ a :=
    (Nat.le_log2 pos).1 (by omega)
  generalize (a.log2-(2*p+18))/2=n at *
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add 2 (4+n)] at fit
  have small : n < 2^(4+n) := Nat.lt_of_le_of_lt (Nat.le_add_left n 4) Nat.lt_two_pow_self
  have b16 : 2^4 ≤ 2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have q4 : 2^(2*1) ≤ 2^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
  have q16 : 2 ≤ p → 2^(2*2) ≤ 2^(2*p) := fun h => Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2^(4+n)=B at *
  have hk : depth n ≤ 87866+28*B := by unfold depth; omega
  generalize depth n=k at *
  have bb : 16*B ≤ B*B := Nat.mul_le_mul_right B b16
  have qb : 2^(2*p)*(16*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_left _ bb
  have qbb : 4*(B*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_right _ q4
  have q1 : 2^(2*p)*(16*16) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul b16 b16)
  rw [Nat.mul_left_comm] at qb
  constructor
  · unfold onset
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 B B]
    omega
  · intro short
    have qk : 2^(2*p)*k ≤ 2^(2*p)*(87866+28*B) := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_add,Nat.mul_left_comm _ 28 B] at qk
    have half := Nat.mul_le_mul_left (2^(2*p)) (Nat.mul_div_le (k+2^(2*p)) 2)
    rw [Nat.mul_add,Nat.mul_left_comm] at half
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4]
    by_cases one : p=1
    · subst p; omega
    · have three : 4*2^(2*p) ≤ 2*(p*2^(2*p)) := by
        rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have qq : 2^(2*p)*(3*2^(2*p)) ≤ 2^(2*p)*k := Nat.mul_le_mul_left _ (by omega)
      have := q16 (by omega)
      have : 16*(B*B) ≤ 2^(2*p)*(B*B) := Nat.mul_le_mul_right _ this
      rw [Nat.mul_left_comm] at qq
      omega

/-- If column 0 and its OR with column 1 repeat with period p on [a,b), and the leftmost black cell
starts d cells west of column 0, then b falls short of 2a by 14⌊log₂ a⌋ up to a constant in p. -/
theorem leftmost_masked_margin_log_fourteen {h : History} (west : Rule30DrivenWindow.Carpet.West h)
    {d : Nat} (edge : LeftmostAt h 0 (-(d:Int))) {p a b : Nat} (hp : 0 < p)
    (large : 2^(2*p+18) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1)=(h t 0 || h t 1)) :
    b+14*a.log2+87558 ≤ 2*a+28*p+2*(p*4^p)+d := by
  obtain ⟨f,fw,fs,east,mid⟩ := shift_to_edge west edge centre mask
  have hx := movingWest fw fs
  obtain ⟨n,B,Q,hB,hQ,hn,room,wide⟩ := window_rung hp large
  have Bpos : 0 < B := by rw [hB]; exact Nat.two_pow_pos _
  rw [show 4^p=Q by rw [hQ,Nat.pow_mul]]
  have hk : 87826+28*n ≤ depth n := by unfold depth; omega
  suffices main : b-d+depth n ≤ 2*a+2*(p*Q)+2 by omega
  apply Nat.le_of_not_gt
  intro near
  obtain ⟨q,hq,qQ,y,hy,sp,tm,agree⟩ := periodic_carpet fw hp east mid
  rw [←hQ] at qQ agree
  have pq : p*q ≤ p*Q := Nat.mul_le_mul_left p qQ
  have cells (i : Int) (l : 2*(a:Int)+2-(b-d:Nat) ≤ i) (r : i ≤ (a:Int)+1-Q) :
      moving f a i=y a i := agree i l r
  obtain ⟨g,law,root,free⟩ := free_wheels hx (depth n+2*B+Q)
  have ladder := boundary law root n
  rw [←hB] at ladder
  have step := Nat.mul_le_mul_right B (show 2*B+q-1 ≤ 2*B+Q+3 by omega)
  rcases prefix_or_anchor law root (by omega) Bpos ladder (2*B+q-1) with all | ⟨w,lo,hi,_,wire⟩
  · refine settled_tile law root (j:=depth n+2*B-1) (a:=a-(depth n+2*B+Q)) (p:=B) (q:=q)
      (by omega) Bpos hq ?_ ?_ ?_
    · exact ⟨period_mono (all _ (by omega)) (by omega),period_mono (all _ (by omega)) (by omega)⟩
    · exact ⟨period_mono (all _ (by omega)) (by omega),period_mono (all _ (by omega)) (by omega)⟩
    · intro i l r
      rw [free _ _ (by omega),free _ _ (by omega),Nat.add_sub_of_le (by omega),
        cells _ (by omega) (by omega),cells _ (by omega) (by omega)]
      exact (sp a i).symm
  by_cases long : 2*(p*Q) ≤ depth n+Q
  · have short : 2*(p*q) ≤ depth n+q := by
      have less := Nat.mul_le_mul_left (p-1) qQ
      have split (z : Nat) : p*z=(p-1)*z+z := by
        conv => lhs; rw [show p=p-1+1 by omega,Nat.succ_mul]
      rw [split] at long ⊢
      omega
    obtain ⟨m,m1,m2⟩ : ∃ m, 2*m+2*(p*q) ≤ depth n+q ∧ depth n+q ≤ 2*m+2*(p*q)+1 :=
      ⟨(depth n+q-2*(p*q))/2,by omega,by omega⟩
    have roomy := wide long
    have fit : 4*q*m ≤ 4*Q*((depth n+Q)/2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 qQ) (by omega)
    rw [Nat.add_mul,Nat.one_mul] at roomy
    have cost := Nat.mul_le_mul_right B (show w-depth n+4 ≤ 2*B+Q+3 by omega)
    have black (u : Nat) (hu : a-m ≤ u) : moving f u ((w:Int)+2)=true := by
      have e := wire (u-(depth n+2*B+Q)) (by omega)
      rw [free _ _ (by omega),Nat.add_sub_of_le (by omega)] at e
      exact e
    have := Rule30DrivenWindow.WireLog.driven_wire hx hy hq (Nat.mul_pos hp hq) sp tm (a-m) m w
      (K:=2*(m:Int)-q) (H:=(a-m-Q:Nat)) black (by omega)
      (by rw [show 4*(q:Int)*m=(4*q*m:Nat) by simp]; omega) (by omega)
      (by
        rw [Nat.sub_add_cancel (by omega)]
        exact fun i l r => cells i (by omega) (by omega))
    omega
  · have dark := (hx.dark a (-(q:Int)) (by omega)).symm.trans (cells _ (by omega) (by omega))
    have bright := (hx.edge a).symm.trans (cells 0 (by omega) (by omega))
    have e := sp a (-(q:Int))
    rw [show -(q:Int)+q=0 by omega,←dark,←bright] at e
    exact Bool.noConfusion e

/-- The single-seed case. -/
theorem free_masked_margin_log_fourteen {p a b : Nat} (hp : 0 < p) (large : 2^(2*p+18) ≤ a)
    (centre : Window Rule30Jen.cell 0 a b p)
    (mask : ∀ t, a ≤ t → t+p < b →
      (Rule30Jen.cell (t+p) 0 || Rule30Jen.cell (t+p) 1)=
        (Rule30Jen.cell t 0 || Rule30Jen.cell t 1)) :
    b+14*a.log2+87558 ≤ 2*a+28*p+2*(p*4^p) :=
  leftmost_masked_margin_log_fourteen (d:=0) (fun _ _ _ => rfl)
    ⟨rfl,fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩ hp large centre mask

end Rule30Submission.Rule30DrivenClockWindow
