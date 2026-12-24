import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30FourFronts
import Ruliology.CellularAutomata.Rule30FrontLaw
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
import Ruliology.CellularAutomata.Rule30LeftReset
import Ruliology.CellularAutomata.Rule30Prize

/-! How far the settled western edge reaches into a white run. Compatibility version for the
verifier's kit. The named kit excerpts below supply the declarations the proof uses from seven
modules that the verifier's kit predates, copied from kit a7c9e3c. The new results start in
namespace Rule30Submission.Rule30ClockReach. -/
open Ruliology.CellularAutomata

/- Rule30ErrorEdge (Herbert and collaborators), kit a7c9e3c, the declarations this proof uses. -/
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

end Rule30Submission.Rule30ErrorEdge

/- Rule30EdgeLocation (Cappallo), kit a7c9e3c, the declarations this proof uses. -/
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

/- Rule30RootedWhiteReturns (Herbert and collaborators), kit a7c9e3c, the declarations this proof uses. -/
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

/- Rule30RecurrentStrip (Herbert and collaborators), kit a7c9e3c, the declarations this proof uses. -/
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

/- Rule30RelaxedWindows (Herbert and collaborators), kit a7c9e3c, the declarations this proof uses. -/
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

/- Rule30DoublingLanes (Quint and Gemini), kit a7c9e3c, the declarations this proof uses. -/
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace Rule30Submission.Rule30DoublingLanes

open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals
open Rule30Submission.Rule30RecurrentStrip (Clock Reset)
open Rule30Submission.Rule30RootedWhiteReturns (Column)
open Rule30Submission.Rule30RelaxedWindows
open Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
  (band pat yFree pat_spec pats_getD pack testBit_pack pack_lt getD_tail headD_eq)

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

/- Rule30FirstLossBounds (Quint and Gemini), kit a7c9e3c, the declarations this proof uses. -/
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

end Rule30Submission.Rule30FirstLossBounds

namespace Rule30Submission.Rule30ClockReach
set_option autoImplicit false

section
open Rule30CenterRuns Rule30Jen
open Rule30AgedLeftDiagonals Rule30EdgeLocation

variable {b : Nat → Nat → Bool}

def Pair (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  PeriodFrom (b (k-1)) T p ∧ PeriodFrom (b k) T p

/-- Each black witness after the budget date buys a step even if the
next witness is earlier. There is no assumption about the consuming cell. -/
theorem cross (law : Recurrence b) {k T p U : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (n : Nat) (old : T+n*p ≤ U)
    (hits : ∀ i, k ≤ i → i < k+n → ∃ t, U ≤ t ∧ b i t = true) :
    Pair b (k+n) U p := by
  suffices h : Pair b (k+n) (T+n*p) p from
    ⟨period_mono h.1 old, period_mono h.2 old⟩
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.succ_mul] at old ⊢
    obtain ⟨l,r⟩ := ih (by omega) (fun i hi hj => hits i hi (by omega))
    obtain ⟨t,ht,black⟩ := hits (k+n) (by omega) (by omega)
    have h := law.2.2 (k+n-1)
    rw [show k+n-1+1=k+n by omega, show k+n-1+2=k+n.succ by omega] at h
    refine ⟨?_,?_⟩
    · rw [show k+n.succ-1=k+n by omega]
      exact period_mono r (by omega)
    · rw [←Nat.add_assoc T]
      exact reset_first_period h l r hp (by omega) black

private def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T+t)

private theorem edgeAt (law : Recurrence b) (root : b 0 0 = true) (t : Nat) : b 0 t=true := by
  induction t with
  | zero => exact root
  | succ t ih => exact (law.1 t).trans ih

private theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using edgeAt law root T,fun i hi => by simp [view,hi]⟩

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

/-- A stripe cannot continue for two overlapping 2p-word readings
after it has itself transported the p-clock to their endpoints. -/
theorem stripe_stop (law : Recurrence b) (root : b 0 0 = true) {k T p a : Nat}
    (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (old : T+(2*p+1)*p ≤ a)
    (hits : ∀ i, k ≤ i → i < k+2*p+1 → ∃ t, a ≤ t ∧ b i t = true)
    (stripe : ∀ i, k ≤ i → i+2 ≤ k+2*p+1 → b i a = b (i+2) a) : False := by
  have get (n : Nat) (fit : n ≤ 2*p+1) : Cycles (view b a) (k+n:Nat) p :=
    atFrame (cross law hk hp start n
      (by have := Nat.mul_le_mul_right p fit; omega)
      (fun i l r => hits i l (by omega))) (by omega)
  have edge : Edge (view b a) := view_edge law root a
  have eq := locate (view_law law a) (view_law law a) edge edge
    (by omega) hp (get (2*p+1) (by omega)) (get (2*p-1) (by omega))
  have words : SameWord (view b a) (view b a) (k+(2*p+1):Nat) (k+(2*p-1):Nat) (2*p) := by
    intro i hi
    let j := k+(2*p-1)-i
    have e := stripe j (by dsimp [j]; omega) (by dsimp [j]; omega)
    unfold view
    rw [Nat.add_zero, show ((k+(2*p+1):Nat):Int)-i=((j+2:Nat):Int) by dsimp [j]; omega,
        show ((k+(2*p-1):Nat):Int)-i=(j:Int) by dsimp [j]; omega]
    simp only [show ¬(j:Int)<0 by omega,show ¬(((j+2:Nat):Int)<0) by omega,
      ite_false,Int.toNat_natCast]
    exact e.symm
  have := eq words
  omega

private theorem solid_stop (law : Recurrence b) {k T p s z : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (lo : k ≤ z) (hi : z ≤ k+2*p+1)
    (old : T+(4*p+1)*p ≤ s)
    (hits : ∀ i, k ≤ i → i < z → ∃ t, s ≤ t ∧ b i t = true)
    (solid : ∀ i, z ≤ i → i ≤ z+2*p → b i s = true) : False := by
  have moved := cross law hk hp start (U:=s) (z+2*p-k)
    (by have := Nat.mul_le_mul_right p (show z+2*p-k ≤ 4*p+1 by omega); omega)
    (by
      intro i l r
      by_cases h : i < z
      · exact hits i l h
      · exact ⟨s,Nat.le_refl _,solid i (by omega) (by omega)⟩)
  rw [show k+(z+2*p-k)=z+2*p by omega] at moved
  have erased := black_erodes law solid (p-1) (z+2*p) (by omega) (by omega)
  rw [show p-1+1=p by omega, moved.2 s (by omega), solid _ (by omega) (by omega)] at erased
  contradiction


/-- A white interval has either a solid black predecessor or a wider
white predecessor. Coordinates here are distances from the moving edge. -/
private theorem back (law : Recurrence b) {l m t : Nat} (lo : 2 ≤ l) (fit : l ≤ m)
    (gap : ∀ i, l ≤ i → i ≤ m → b i (t+1)=false) :
    (∀ i, l-2 ≤ i → i ≤ m-2 → b i t=true) ∨
    (∀ i, l-2 ≤ i → i ≤ m → b i t=false) := by
  have rel (i : Nat) (left : l-2 ≤ i) (right : i ≤ m-2) :
      b i t = (b (i+1) t || b (i+2) t) := by
    have h := law.2.2 i t
    rw [gap _ (by omega) (by omega)] at h
    cases x : b i t <;> cases y : (b (i+1) t || b (i+2) t) <;>
      rw [x,y] at h <;> first | rfl | contradiction
  have flat (i : Nat) (left : l-2 ≤ i) (right : i < m-2) : b i t=b (i+1) t := by
    rw [rel i left (by omega)]
    have := rel (i+1) (by omega) (by omega)
    rw [this]
    cases b (i+2) t <;> cases b (i+1+2) t <;> rfl
  have same (n i : Nat) (left : l-2 ≤ i) (r : i+n=m-2) : b i t=b (m-2) t := by
    induction n generalizing i with
    | zero => rw [show i=m-2 by omega]
    | succ n ih => exact (flat i left (by omega)).trans (ih (i+1) (by omega) (by omega))
  cases color : b (m-2) t
  · right
    have h := rel (m-2) (by omega) (by omega)
    rw [color,show m-2+1=m-1 by omega,show m-2+2=m by omega] at h
    have endBits : b (m-1) t = false ∧ b m t = false := by simpa using h.symm
    intro i hl hr
    by_cases r : i ≤ m-2
    · exact (same (m-2-i) i hl (by omega)).trans color
    · rcases (show i=m-1 ∨ i=m by omega) with h1|h1
      · exact h1.symm ▸ endBits.1
      · rw [h1]; exact endBits.2
  · exact Or.inl fun i hl hr => (same (m-2-i) i hl (by omega)).trans color

private theorem no_blank (law : Recurrence b) (root : b 0 0=true)
    (j t : Nat) (zero : ∀ u, t ≤ u → b j u=false ∧ b (j+1) u=false) : False := by
  induction j with
  | zero =>
    have h := (zero t (by omega)).1
    rw [edgeAt law root] at h
    contradiction
  | succ j ih =>
    apply ih
    intro u hu
    have h := law.2.2 j u
    rw [(zero _ (by omega : t ≤ u+1)).2, (zero u hu).2, (zero u hu).1] at h
    exact ⟨by simpa using h.symm, (zero u hu).1⟩

private theorem whiteForever {f : Nat → Bool} {T p s : Nat} (hp : 0 < p)
    (cycle : PeriodFrom f T p) (age : T ≤ s)
    (zeros : ∀ t, s ≤ t → t < s+p → f t=false) : ∀ t, s ≤ t → f t=false := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < s+p
    · exact zeros t ht h
    · have e := cycle (t-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ t)] at e
      exact e.trans (ih (t-p) (by omega) (by omega))

/-- An earlier black row must appear quickly. Otherwise both input
diagonals run white throughout one period. -/
theorem quick_slab (law : Recurrence b) (root : b 0 0=true) {k T p a z m : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p) (age : T+2*p+1 ≤ a)
    (lo : k ≤ z) (hi : z ≤ k+2*p+1) (width : z+2 ≤ m)
    (vac : ∀ i, z+2 ≤ i → i ≤ m → b i a=false) :
    ∃ s, s < a ∧ a ≤ s+2*p+1 ∧ ∀ i, z ≤ i → i ≤ m-2 → b i s=true := by
  apply Classical.byContradiction
  intro bad
  have rewind (n : Nat) (hn : n ≤ 2*p+1) :
      ∀ i, k-1 ≤ i → z+2 ≤ i+2*n → i ≤ m → b i (a-n)=false := by
    induction n with
    | zero => intro i _ l r; exact vac i (by omega) r
    | succ n ih =>
      let l := max (k-1) (z+2-2*n)
      have out (i : Nat) (hl : l ≤ i) (hr : i ≤ m) : b i (a-(n+1)+1)=false := by
        rw [show a-(n+1)+1=a-n by omega]
        exact ih (by omega) i (by dsimp [l] at hl; omega) (by dsimp [l] at hl; omega) hr
      rcases back law (by dsimp [l]; omega) (by dsimp [l]; omega) out with blk | white
      · exact False.elim (bad ⟨a-(n+1),by omega,by omega,fun i a1 a2 =>
          blk i (by dsimp [l]; omega) a2⟩)
      · intro i left right top
        exact white i (by dsimp [l]; omega) top
  let s := a-(2*p+1)
  have both (i : Nat) (l : k-1 ≤ i) (r : i ≤ k) (h : PeriodFrom (b i) T p) :
      ∀ t, s ≤ t → b i t=false := by
    apply whiteForever hp h (by dsimp [s]; omega)
    intro t ht hu
    dsimp [s] at ht hu
    have w := rewind (a-t) (by omega) i l (by omega) (by omega)
    rwa [show a-(a-t)=t by omega] at w
  apply no_blank law root (k-1) s
  rw [show k-1+1=k by omega]
  exact fun t ht =>
    ⟨both _ (by omega) (by omega) start.1 t ht,both _ (by omega) (by omega) start.2 t ht⟩

/-- At the moving boundary an alternating interval cannot end in a
long enough white interval. The two join cells are unrestricted.
Either part may be empty. The bound allows a single horizontal test. -/
theorem forbidden_row (law : Recurrence b) (root : b 0 0=true) {k T p a z m : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (lo : k ≤ z)
    (alt : ∀ i, k ≤ i → i < z → b (i-2) a=b i a ∧ b (i-1) a= !(b i a))
    (vac : ∀ i, z+2 ≤ i → i ≤ m → b i a=false) : False := by
  have hits (i : Nat) (hl : k ≤ i) (hr : i < z) : ∃ t, a ≤ t ∧ b i t=true := by
    have step := rec_at law i a (by omega)
    rw [(alt i hl hr).1,(alt i hl hr).2] at step
    cases h : b i a
    · rw [h] at step
      exact ⟨a+1,by omega,step⟩
    · exact ⟨a,by omega,h⟩
  have hi : z ≤ k+2*p+1 := by
    apply Nat.le_of_not_gt
    intro long
    have fit := Nat.mul_le_mul_right p (show 2*p+1 ≤ 4*p+1 by omega)
    apply stripe_stop law root (by omega : 1 ≤ k) hp start (a:=a) (by omega)
    · exact fun i l r => hits i l (by omega)
    · intro i l r
      simpa using (alt (i+2) (by omega) (by omega)).1
  obtain ⟨s,t1,t2,blk⟩ := quick_slab law root hk hp start (m:=m) (by omega) lo hi (by omega) vac
  apply solid_stop law (by omega : 1 ≤ k) hp start (s:=s) lo hi (by omega)
  · intro i l r
    obtain ⟨t,ht,h⟩ := hits i l r
    exact ⟨t,by omega,h⟩
  · exact fun i l r => blk i l (by omega)

/-- In the moving frame the observed column advances one index each tick.
Its first eastern neighbour stays black once it becomes black. -/
private theorem east_cut (law : Recurrence b) {a m L : Nat}
    (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    ∃ v, ∀ t, t < L → b (m+t+1) (a+t) = decide (v ≤ t) := by
  let f := fun t => b (m+t+1) (a+t)
  obtain ⟨v,hv,least⟩ := Rule30FrontLaw.exists_least (P:=fun i => i=L ∨ f i=true)
    ⟨L,Or.inl rfl⟩
  have keep (t : Nat) (l : v ≤ t) (r : t < L) : f t=true := by
    induction t with
    | zero => rw [←show v=0 by omega]; exact hv.resolve_left (by omega)
    | succ t ih =>
      by_cases eq : v=t+1
      · rw [←eq]; exact hv.resolve_left (by omega)
      have step := law.2.2 (m+t) (a+t)
      have u := ih (by omega) (by omega)
      unfold f at u ⊢
      rw [run _ (by omega),u] at step
      exact step
  refine ⟨v,fun t ht => ?_⟩
  by_cases l : v ≤ t
  · rw [decide_eq_true l]; exact keep t l ht
  · rw [decide_eq_false l]
    cases c : b (m+t+1) (a+t)
    · rfl
    · exact False.elim (least t (by omega) (Or.inr c))

/-- Recover the part of the starting row inside the edge directly from
the time cut, using the kit's preRow recurrence. No right endpoint needed. -/
private theorem row (law : Recurrence b) {a m L v : Nat}
    (run : ∀ t, t < L → b (m+t) (a+t)=false)
    (cut : ∀ t, t < L → b (m+t+1) (a+t) = decide (v ≤ t)) :
    ∀ j t, t+j < L → j ≤ m+t → b (m+t-j) (a+t) = preRow j (v-t) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro t room left
    rcases j with _|_|j
    · simp [preRow, run t room]
    · have h := law.2.2 (m+t-1) (a+t)
      rw [show m+t-1+2=m+(t+1) by omega,show m+t-1+1=m+t by omega,←Nat.add_assoc m t 1,
          show a+t+1=a+(t+1) by omega,show m+t+1=m+(t+1) by omega,
          run (t+1) (by omega),run t (by omega),←Nat.add_assoc m t 1,cut t (by omega)] at h
      have same : preRow 1 (v-t)=decide (v≤t) := by
        unfold preRow
        by_cases small : v≤t
        · rw [decide_eq_true small,decide_eq_true (by omega)]
        · rw [decide_eq_false small,decide_eq_false (by omega)]
      rw [same]
      cases c : b (m+t-1) (a+t) <;> cases q : decide (v≤t) <;>
        rw [c,q] at h <;> first | rfl | contradiction
    · have h := law.2.2 (m+t-(j+2)) (a+t)
      rw [show m+t-(j+2)+2=m+t-j by omega,show m+t-(j+2)+1=m+t-(j+1) by omega,
        show a+t+1=a+(t+1) by omega] at h
      have next := ih (j+1) (by omega) (t+1) (by omega) (by omega)
      rw [show m+(t+1)-(j+1)=m+t-j by omega, show v-(t+1)=v-t-1 by omega] at next
      rw [next,ih (j+1) (by omega) t (by omega) (by omega),
        ih j (by omega) t (by omega) (by omega)] at h
      rw [preRow_step,h]
      cases b (m+t-(j+2)) (a+t) <;> cases (preRow (j+1) (v-t) || preRow j (v-t)) <;> rfl

/-- At a white run the alternating part itself carries the p-clock.
The same pair rules out both a long stripe and an early end to it. -/
theorem white_run_of_pair (law : Recurrence b) (root : b 0 0=true) {k T p a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (start : Pair b k T p)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+k ≤ m+2 := by
  apply Nat.le_of_not_gt
  intro near
  obtain ⟨v,cut⟩ := east_cut law run
  have read (i : Nat) (l : k-2 ≤ i) (r : i ≤ m) : b i a=preRow (m-i) v := by
    have h := row law run cut (m-i) 0 (by omega) (by omega)
    simpa [show m-(m-i)=i by omega] using h
  apply forbidden_row law root hk hp start age width (Nat.le_max_left k (m-v-2))
  · intro i l r
    rw [read _ (by omega) (by omega),read _ (by omega) (by omega),read _ (by omega) (by omega)]
    have q (j : Nat) (j1 : i-2 ≤ j) (j2 : j ≤ i) :
        preRow (m-j) v=decide ((m-j)%2=1) := by
      have h1 : v < m-j := by omega
      have h2 : m-j ≠ v+1 := by omega
      simp [preRow,h1,h2]
    rw [q _ (by omega) (by omega),q _ (by omega) (by omega),q _ (by omega) (by omega)]
    by_cases h : (m-i)%2=1
    · rw [decide_eq_true h,decide_eq_true (by omega),decide_eq_false (by omega)]
      exact ⟨rfl,rfl⟩
    · rw [decide_eq_false h,decide_eq_false (by omega),decide_eq_true (by omega)]
      exact ⟨rfl,rfl⟩
  · intro i l r
    rw [read i (by omega) r]
    exact decide_eq_false (by omega : ¬(v<m-i ∧ ((m-i)%2=1 ∨ m-i=v+1)))


/-- An equality of two finite western prefixes certifies the onset.
The prefix includes k. Nothing to its east is compared. -/
theorem white_run_of_return (law : Recurrence b) (root : b 0 0=true) {k T p a m L : Nat}
    (hk : 3 ≤ k) (hp : 0 < p) (eq : ∀ j, j ≤ k → b j (T+p)=b j T)
    (age : T+(4*p+1)*p+2*p+1 ≤ a) (width : k+4*p+3 ≤ m)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+k ≤ m+2 := by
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
  exact white_run_of_pair law root hk hp ⟨clock _ (by omega),clock _ (by omega)⟩ age width run

/-- A long white run leaves an unavoidable disagreement with *each*
short proposed clock on *every* sufficiently early row. -/
theorem forced_disagreement (law : Recurrence b) (root : b 0 0=true) {T p a m L : Nat}
    (hp : 0 < p) (age : T+(4*p+1)*p+2*p+1 ≤ a)
    (width : 4*p+6 ≤ m) (length : 4*p+6 ≤ L)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    ∃ j, j ≤ m-L+3 ∧ b j (T+p) ≠ b j T := by
  apply Classical.byContradiction
  intro no
  have eq : ∀ j, j ≤ m-L+3 → b j (T+p)=b j T := by
    intro j hj
    exact Classical.byContradiction (fun bad => no ⟨j,hj,bad⟩)
  have := white_run_of_return law root (by omega) hp eq age (by omega) run
  omega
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

private theorem recurrent {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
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

theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2^e)) (gap : Gap e g) :
    Prefix b (k+g) (T+g*2^(e+1)) (2^(e+1)) := by
  obtain ⟨d,hd,h0,clocks,matchD⟩ := recurrent law root
  have init : Clock d k (2^e) := by
    intro i hi
    apply pullClock (T:=T+2^i) (Nat.two_pow_pos i) (matchD i).1
    intro t ht
    have := Nat.two_pow_pos i
    have pe := Nat.two_pow_pos e
    rw [(matchD i).2 _ (by omega),(matchD i).2 t (by omega),start i hi t (by omega)]
  have c := nextClock hd h0 clocks hk init gap
  have final (i : Nat) (hi : i ≤ k+g) : ∃ s, PeriodFrom (b i) s (2^(e+1)) := by
    refine ⟨2^i,fun t ht => ?_⟩
    have := Nat.two_pow_pos (e+1)
    rw [←(matchD i).2 _ (by omega),←(matchD i).2 t ht,c i hi t (by omega)]
  suffices h : ∀ n, n ≤ g → Prefix b (k+n) (T+n*2^(e+1)) (2^(e+1)) from h g (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    simpa using (show Prefix b k T (2^(e+1)) from fun i hi => liftClock (start i hi) (by omega))
  | succ n ih =>
    intro hn
    rw [Nat.succ_mul,←Nat.add_assoc T]
    exact periodStep (k:=k+n) law (by omega) (Nat.two_pow_pos _) (ih (by omega)) (final _ (by omega))
end

section
/-! Gap certificates at widths 24 and 26 for `pairedGapExclude`, checked by the kernel. The first
plane is packed by halving and every stage is evaluated before the final loops, which keeps the
kernel's recursion shallow enough for an in-process check. -/

open Rule30FirstLossBounds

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

set_option maxRecDepth 250000
set_option maxHeartbeats 3200000
set_option Elab.async false

private theorem gap24 : pairedGapExclude 24 12 5 0 0 = true := exclude_of_staged (by decide +kernel)
private theorem gap26 : pairedGapExclude 26 10 2 2 0 = true := exclude_of_staged (by decide +kernel)

theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 := by
  intro d a b law clocks loss next
  have h := firstLoss_gap_ge_23_of_two_le law clocks (by omega) loss next
  have h24 := pairedGapExclude_sound law clocks gap24 (Nat.zero_le _) loss next
  have h26 := pairedGapExclude_sound law clocks gap26 (Nat.zero_le _) loss next
  by_cases odd : (b-a)%2=1
  · have := odd_gap_ge_two_mul_add_five law clocks loss next odd
    omega
  · omega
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

/-- Apply the prefix at any available exponent. -/
theorem run_at (law : Recurrence b) (root : b 0 0=true) {a m L n p : Nat} (hp : p=2^(4+n))
    (width : depth n+4*p+3 ≤ m)
    (age : onset p+(4*p+1)*p+2*p+1 ≤ a)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+depth n ≤ m+2 := by
  have h := boundary law root n
  rw [←hp] at h
  have pair : Pair b (depth n) (onset p) p := ⟨h _ (by omega), h _ (by omega)⟩
  exact white_run_of_pair law root (by unfold depth; omega)
    (by rw [hp]; exact Nat.two_pow_pos _) pair age width run

/-- The width and time thresholds both hold if the target has at least
half its age in western reach. -/
theorem geometric (law : Recurrence b) (root : b 0 0=true) {a m L n : Nat}
    (hn : 3 ≤ n) (ha : 262144 ≤ a) (hm : a ≤ 2*m) (budget : 2^(11+(n+n)) ≤ a)
    (run : ∀ t, t < L → b (m+t) (a+t)=false) : L+depth n ≤ m+2 := by
  by_cases low : n=3
  · subst n
    exact run_at (n:=3) (p:=128) law root rfl
      (by change 87935+4*128+3 ≤ m; omega) (by change 249768 ≤ a; omega) run
  have ps : 256 ≤ 2^(4+n) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ 4+n)
  let p := 2^(4+n)
  have ns : n ≤ p := by
    have := Nat.lt_two_pow_self (n:=4+n)
    dsimp [p]; omega
  have budget' : 8*(p*p) ≤ a := by
    change 2^3*(2^(4+n)*2^(4+n)) ≤ a
    rw [←Nat.pow_add,←Nat.pow_add,show 3+(4+n+(4+n))=11+(n+n) by omega]
    exact budget
  have sq : 256*p ≤ p*p := Nat.mul_le_mul_right p ps
  change 256 ≤ p at ps
  apply run_at (n:=n) (p:=p) law root rfl _ _ run
  · unfold depth
    omega
  · unfold onset
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega

theorem run_log (law : Recurrence b) (root : b 0 0=true) {a m L : Nat}
    (ha : 262144 ≤ a) (hm : a ≤ 2*m) (run : ∀ t, t < L → b (m+t) (a+t)=false) :
    L+14*a.log2+87656 ≤ m := by
  let n := (a.log2-11)/2
  have old : 18 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha
  have pn : 11+(n+n) ≤ a.log2 := by dsimp [n]; omega
  have h := geometric (n:=n) law root (by dsimp [n]; omega) ha hm
    ((Nat.le_log2 (by omega)).1 pn) run
  dsimp [depth,n] at h
  omega

/-- Every configuration with a leftmost black site, including targets
west of its original position provided they are far enough inside. -/
theorem every_column {x : Int → Bool} {lo i : Int} (left : ∀ j, j<lo → x j=false)
    (black : x lo=true) {a m L : Nat} (whereAt : (m:Int)=a+i-lo)
    (ha : 262144 ≤ a) (hm : a ≤ 2*m)
    (run : ∀ t, t < L → Rule30Realization.evol x (a+t) i=false) :
    L+14*a.log2+87656 ≤ m := by
  have root : Ld x lo 0 0=true := by
    simpa [Ld, Rule30Realization.evol] using black
  apply run_log (Ld_recurrence left) root ha hm
  intro t ht
  unfold Ld
  rw [show lo-↑(a+t:Nat)+↑(m+t:Nat)=i by omega]
  exact run t ht

/-- The single-seed centre. -/
theorem seed_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → center (a+i)=false) :
    L+14*a.log2+87656 ≤ a := by
  have law : Recurrence D :=
    ⟨by intro t; rw [D_zero,D_zero],by intro t; rw [D_one,D_zero]; rfl,D_step⟩
  apply run_log law (D_zero 0) ha (by omega : a ≤ 2*a)
  intro i hi
  unfold D
  rw [Int.sub_self]
  exact run i hi
end

end Rule30Submission.Rule30ClockReach
