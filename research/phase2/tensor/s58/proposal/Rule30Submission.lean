import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30FourFronts
import Ruliology.CellularAutomata.Rule30FrontLaw
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
import Ruliology.CellularAutomata.Rule30LeftReset
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Ether
import Ruliology.CellularAutomata.Rule30EtherThree
import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-! Logarithmic black-run margins and coupled periodic window deficits from the western clock.
Compatibility version for the verifier's kit (5fb5915). The named kit excerpts below supply the
declarations the proof uses from nine modules that the verifier's kit predates, copied from kit
ef77d0f. The new results start in namespace Rule30Submission.Rule30BlackClockReach. -/
open Ruliology.CellularAutomata

/- Rule30EdgeLocation (Cappallo), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30RootedWhiteReturns (Herbert and collaborators), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30RecurrentStrip (Herbert and collaborators), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30RelaxedWindows (Herbert and collaborators), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30DoublingLanes (Quint and Gemini), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30FirstLossBounds (Quint and Gemini), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30ReusableWire (Galindo), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30DrivenCarpet (Herbert and collaborators), kit ef77d0f, the declarations this proof uses. -/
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

/- Rule30DrivenLogWindow (Herbert and collaborators), kit ef77d0f, the declarations this proof uses. -/
namespace Rule30Submission.Rule30DrivenLogWindow
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Rule30Submission.Rule30DrivenWindow.Carpet (History West Window)

/-- A black site with only white sites strictly to its west. -/
def LeftmostAt (h : History) (t : Nat) (z : Int) : Prop :=
  h t z = true ∧ ∀ i, i < z → h t i = false

end Rule30Submission.Rule30DrivenLogWindow

namespace Rule30Submission.Rule30BlackClockReach
set_option autoImplicit false

section
open Rule30CenterRuns Rule30Jen
open Rule30AgedLeftDiagonals Rule30EdgeLocation

variable {b : Nat → Nat → Bool}

def Pair (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  PeriodFrom (b (k - 1)) T p ∧ PeriodFrom (b k) T p

def Prefix (b : Nat → Nat → Bool) (k T p : Nat) : Prop :=
  ∀ i, i ≤ k → PeriodFrom (b i) T p

/-- Each black witness after the budget date carries the `p`-clock one wheel east. -/
private theorem cross (law : Recurrence b) {k T p U : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (start : Pair b k T p) (n : Nat) (old : T + n * p ≤ U)
    (hits : ∀ i, k ≤ i → i < k + n → ∃ t, U ≤ t ∧ b i t = true) :
    Pair b (k + n) U p := by
  suffices h : Pair b (k + n) (T + n * p) p from
    ⟨period_mono h.1 old, period_mono h.2 old⟩
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.succ_mul] at old ⊢
    obtain ⟨l, r⟩ := ih (by omega) (fun i hi hj => hits i hi (by omega))
    obtain ⟨t, ht, black⟩ := hits (k + n) (by omega) (by omega)
    have h := law.2.2 (k + n - 1)
    rw [show k + n - 1 + 1 = k + n by omega, show k + n - 1 + 2 = k + n.succ by omega] at h
    refine ⟨?_, ?_⟩
    · rw [show k + n.succ - 1 = k + n by omega]
      exact period_mono r (by omega)
    · rw [← Nat.add_assoc T]
      exact reset_first_period h l r hp (by omega) black

private def view (b : Nat → Nat → Bool) (T : Nat) : Diagram :=
  fun t i => if i < 0 then false else b i.toNat (T + t)

private theorem edgeAt (law : Recurrence b) (root : b 0 0 = true) (t : Nat) : b 0 t = true := by
  induction t with
  | zero => exact root
  | succ t ih => exact (law.1 t).trans ih

private theorem view_edge (law : Recurrence b) (root : b 0 0 = true) (T : Nat) : Edge (view b T) :=
  ⟨by simpa [view] using edgeAt law root T, fun i hi => by simp [view, hi]⟩

private theorem view_law (law : Recurrence b) (T : Nat) : Law (view b T) := by
  intro t i
  unfold view
  by_cases neg : i < 0
  · simp [neg, show i - 1 < 0 by omega, show i - 2 < 0 by omega, rule]
  rw [← Nat.add_assoc]
  by_cases zero : i = 0
  · subst i
    simp [law.1, rule]
  by_cases one : i = 1
  · subst i
    simp [law.2.1, rule]
  have eq := law.2.2 (i - 2).toNat (T + t)
  rw [show (i - 2).toNat + 2 = i.toNat by omega, show (i - 2).toNat + 1 = (i - 1).toNat by omega] at eq
  simp only [neg, show ¬i - 1 < 0 by omega, show ¬i - 2 < 0 by omega, ite_false]
  exact eq

private theorem atFrame {k T p : Nat} (pair : Pair b k T p) (hk : 1 ≤ k) :
    Cycles (view b T) k p := by
  intro t
  have h := pair.1 (T + t) (by omega)
  have g := pair.2 (T + t) (by omega)
  unfold view
  rw [← Nat.add_assoc, ← show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega]
  simp only [show ¬(k : Int) < 0 by omega, show ¬(((k - 1 : Nat) : Int) < 0) by omega,
    ite_false, Int.toNat_natCast]
  exact ⟨g, h⟩

/-- A row tile of spatial period `q ≥ 1` cannot persist across two overlapping `2p`-words once
recurring black cells on every intermediate wheel carry the `p`-clock to both endpoints. -/
theorem tile_stop (law : Recurrence b) (root : b 0 0 = true) {k T p q a : Nat}
    (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (start : Pair b k T p) (old : T + (2 * p + q - 1) * p ≤ a)
    (hits : ∀ i, k ≤ i → i < k + 2 * p + q - 1 → ∃ t, a ≤ t ∧ b i t = true)
    (tile : ∀ i, k ≤ i → i + q ≤ k + 2 * p + q - 1 → b i a = b (i + q) a) : False := by
  have get (n : Nat) (fit : n ≤ 2 * p + q - 1) : Cycles (view b a) (k + n : Nat) p :=
    atFrame (cross law hk hp start n
      (by have := Nat.mul_le_mul_right p fit; omega)
      (fun i l r => hits i l (by omega))) (by omega)
  have edge : Edge (view b a) := view_edge law root a
  have eq := locate (view_law law a) (view_law law a) edge edge
    (by omega) hp (get (2 * p + q - 1) (by omega)) (get (2 * p - 1) (by omega))
  have words : SameWord (view b a) (view b a)
      (k + (2 * p + q - 1) : Nat) (k + (2 * p - 1) : Nat) (2 * p) := by
    intro i hi
    let j := k + (2 * p - 1) - i
    have e := tile j (by dsimp [j]; omega) (by dsimp [j]; omega)
    unfold view
    rw [Nat.add_zero,
        show ((k + (2 * p + q - 1) : Nat) : Int) - i = ((j + q : Nat) : Int) by dsimp [j]; omega,
        show ((k + (2 * p - 1) : Nat) : Int) - i = (j : Int) by dsimp [j]; omega]
    simp only [show ¬(j : Int) < 0 by omega, show ¬(((j + q : Nat) : Int) < 0) by omega,
      ite_false, Int.toNat_natCast]
    exact e.symm
  have same := eq words
  omega
end

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30LeftReset
open Rule30RecurrentStrip Rule30RelaxedWindows Rule30RootedWhiteReturns

private theorem liftClock {f : Nat → Bool} {T n m : Nat} (h : PeriodFrom f T (2 ^ n))
    (le : n ≤ m) : PeriodFrom f T (2 ^ m) := by
  intro t ht
  have c := period_mul h (2 ^ (m - n)) t ht
  rwa [← Nat.pow_add, show m - n + n = m by omega] at c

private theorem pullClock {f : Nat → Bool} {p q T : Nat} (hq : 0 < q)
    (base : PeriodFrom f 0 q) (late : PeriodFrom f T p) : PeriodFrom f 0 p := by
  intro t _
  have h := Nat.le_mul_of_pos_right T hq
  rw [← period_mul base T (t + p) (by omega), show t + p + T * q = t + T * q + p by omega,
      late _ (by omega), period_mul base _ _ (by omega)]

private theorem recurrent {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    ∃ d, Recurrence d ∧ d 0 0 = true ∧ PrefixClocks d ∧
      ∀ i, PeriodFrom (d i) 0 (2 ^ i) ∧ ∀ t, 2 ^ i ≤ t → d i t = b i t := by
  let d := fun i t => b i (t + 2 ^ i)
  have shifted (i t m : Nat) (fit : i ≤ m) : d i t = b i (t + 2 ^ m) := by
    have pos := Nat.two_pow_pos i
    have c := liftClock (uniform_period law i) fit (t + 2 ^ i) (by omega)
    have h := uniform_period law i (t + 2 ^ m)
      (by have := Nat.pow_le_pow_right (by decide : 0 < 2) fit; omega)
    rw [show t + 2 ^ m + 2 ^ i = t + 2 ^ i + 2 ^ m by omega, c] at h
    exact h
  have cycle (i : Nat) : PeriodFrom (d i) 0 (2 ^ i) :=
    fun t _ => uniform_period law i (t + 2 ^ i) (by have := Nat.two_pow_pos i; omega)
  refine ⟨d, ⟨?_, ?_, ?_⟩, ?_, ?_,
    fun i => ⟨cycle i, fun t ht => uniform_period law i t (by omega)⟩⟩
  · intro t
    simp only [d, law.1]
  · intro t
    rw [shifted 1 _ 1 (by omega), shifted 0 _ 1 (by omega), shifted 1 t 1 (by omega),
      show t + 1 + 2 ^ 1 = t + 2 ^ 1 + 1 by omega, law.2.1]
  · intro i t
    rw [shifted (i + 2) (t + 1) (i + 2) (by omega), shifted i t (i + 2) (by omega),
        shifted (i + 1) t (i + 2) (by omega), shifted (i + 2) t (i + 2) (by omega),
        show t + 1 + 2 ^ (i + 2) = t + 2 ^ (i + 2) + 1 by omega, law.2.2]
  · exact (law.1 0).trans root
  · exact fun m => ⟨2 ^ m, Nat.two_pow_pos _, fun i hi => liftClock (cycle i) hi⟩

/-- A nonwhite driver resets within `p`. A white driver doubles and pulls back from any eventual `p`-clock. -/
private theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (later : ∃ s, PeriodFrom (b (k + 1)) s p) : Prefix b (k + 1) (T + p) p := by
  intro i hi
  by_cases small : i ≤ k
  · exact period_mono (start i small) (by omega)
  rw [show i = k + 1 by omega]
  have h := law.2.2 (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
  by_cases black : ∃ t, T ≤ t ∧ b k t = true
  · obtain ⟨t, ht, bt⟩ := black
    exact reset_first_period h (start _ (by omega)) (start _ (by omega)) hp ht bt
  · obtain ⟨s, late⟩ := later
    have white (t : Nat) (ht : T ≤ t) : b k t = false := by
      cases c : b k t
      · rfl
      · exact False.elim (black ⟨t, ht, c⟩)
    have dbl : PeriodFrom (b (k + 1)) T (2 * p) :=
      Rule30LeftReset.white_double h (start _ (by omega)) white
    intro t ht
    have bound := Nat.le_mul_of_pos_right s (show 0 < 2 * p by omega)
    rw [← period_mul dbl s (t + p) (by omega), show t + p + s * (2 * p) = t + s * (2 * p) + p by omega,
        late _ (by omega), period_mul dbl _ _ (by omega)]

/-- Either the `p`-clock advances across `n` wheels in `n * p` ticks, or it hits a first clock loss
`w ∈ [k, k + n)` that settles to `false` by `T + (w - k) * p` while `w + 2` settles to `true` by
`T + (w - k + 4) * p`. No dyadic assumption on `p` is required. -/
theorem prefix_or_anchor {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p) (n : Nat) :
    Prefix b (k + n) (T + n * p) p ∨
    ∃ w, k ≤ w ∧ w < k + n ∧
      (∀ t, T + (w - k) * p ≤ t → b w t = false) ∧
      (∀ t, T + (w - k + 4) * p ≤ t → b (w + 2) t = true) := by
  obtain ⟨d, hd, h0, clocks, matchD⟩ := recurrent law root
  have each (i : Nat) : ∃ q, 0 < q ∧ PeriodFrom (d i) 0 q := by
    obtain ⟨q, hq, c⟩ := clocks i
    exact ⟨q, hq, c i (by omega)⟩
  have init (i : Nat) (hi : i ≤ k) : PeriodFrom (d i) 0 p := by
    have hpos := Nat.two_pow_pos i
    apply pullClock (T := T + 2 ^ i) hpos (matchD i).1
    intro t ht
    rw [(matchD i).2 _ (by omega), (matchD i).2 t (by omega), start i hi t (by omega)]
  have carry (m : Nat) (hper : ∀ i, i ≤ k + m → PeriodFrom (d i) 0 p) :
      Prefix b (k + m) (T + m * p) p := by
    have ev (i : Nat) (hi : i ≤ k + m) : ∃ s, PeriodFrom (b i) s p := by
      have hpos := Nat.two_pow_pos i
      refine ⟨2 ^ i, fun t ht => ?_⟩
      rw [← (matchD i).2 _ (by omega), ← (matchD i).2 t ht, hper i hi t (by omega)]
    suffices h : ∀ r, r ≤ m → Prefix b (k + r) (T + r * p) p from h m (Nat.le_refl _)
    intro r
    induction r with
    | zero => intro _; simpa using start
    | succ r ih =>
      intro hr
      rw [Nat.succ_mul, ← Nat.add_assoc T]
      exact periodStep (k := k + r) law (by omega) hp (ih (by omega)) (ev _ (by omega))
  have settle {i U q : Nat} {c : Bool} (hq : 0 < q)
      (per : PeriodFrom (b i) U q) (dc : ∀ t, d i t = c) : ∀ t, U ≤ t → b i t = c := by
    intro t ht
    have le : 2 ^ i ≤ 2 ^ i * q := Nat.le_mul_of_pos_right _ hq
    rw [← period_mul per (2 ^ i) t ht, ← (matchD i).2 (t + 2 ^ i * q) (by omega), dc]
  obtain ⟨w, hw_lo, _, prior, white, anti⟩ := first_clock_loss hd h0 each hp hk init
  by_cases hfar : k + n ≤ w
  · exact Or.inl (carry n (fun i hi => prior i (by omega)))
  · have pw : Prefix b w (T + (w - k) * p) p := by
      have h := carry (w - k) (fun i hi => prior i (by omega))
      rwa [show k + (w - k) = w by omega] at h
    have hw_false : ∀ t, T + (w - k) * p ≤ t → b w t = false :=
      settle hp (pw w (Nat.le_refl _)) white
    have pw2 : Prefix b w (T + (w - k) * p) (2 * p) := by
      intro i hi t ht
      rw [show t + 2 * p = (t + p) + p by omega, pw i hi (t + p) (by omega), pw i hi t ht]
    have ev1 : ∃ s, PeriodFrom (b (w + 1)) s (2 * p) := by
      refine ⟨2 ^ (w + 1), fun t ht => ?_⟩
      rw [← (matchD (w + 1)).2 _ (by omega), ← (matchD (w + 1)).2 t ht,
          show t + 2 * p = (t + p) + p by omega, anti (t + p), anti t, Bool.not_not]
    have blackTick : ∃ t0, d (w + 1) t0 = true := by
      cases h : d (w + 1) 0 with
      | true => exact ⟨0, h⟩
      | false => exact ⟨0 + p, by rw [anti 0, h]; rfl⟩
    obtain ⟨t0, ht0⟩ := blackTick
    have latch : ∀ r, d (w + 2) (t0 + 1 + r) = true := by
      intro r
      induction r with
      | zero => simp [hd.2.2, white, ht0]
      | succ r ih =>
        rw [show t0 + 1 + (r + 1) = (t0 + 1 + r) + 1 by omega, hd.2.2, white, ih]
        simp
    obtain ⟨q2, hq2, hper2⟩ := each (w + 2)
    have d2_true : ∀ u, d (w + 2) u = true := by
      intro u
      have le : t0 + 1 ≤ (t0 + 1) * q2 := Nat.le_mul_of_pos_right _ hq2
      have e := latch (u + (t0 + 1) * q2 - (t0 + 1))
      rwa [show t0 + 1 + (u + (t0 + 1) * q2 - (t0 + 1)) = u + (t0 + 1) * q2 by omega,
           period_mul hper2 _ u (Nat.zero_le _)] at e
    have ev2 : ∃ s, PeriodFrom (b (w + 2)) s (2 * p) := by
      refine ⟨2 ^ (w + 2), fun t ht => ?_⟩
      rw [← (matchD (w + 2)).2 _ (by omega), ← (matchD (w + 2)).2 t ht, d2_true, d2_true]
    have p1 := periodStep law (by omega : 1 ≤ w) (by omega : 0 < 2 * p) pw2 ev1
    have p2 := periodStep law (by omega : 1 ≤ w + 1) (by omega : 0 < 2 * p) p1 ev2
    have hw_true : ∀ t, T + (w - k + 4) * p ≤ t → b (w + 2) t = true := by
      have p2' : PeriodFrom (b (w + 2)) (T + (w - k + 4) * p) (2 * p) := by
        have h := p2 (w + 2) (Nat.le_refl _)
        rwa [show T + (w - k) * p + 2 * p + 2 * p = T + (w - k + 4) * p by
          rw [Nat.add_mul]; omega] at h
      exact settle (by omega : 0 < 2 * p) p2' d2_true
    exact Or.inr ⟨w, hw_lo, by omega, hw_false, hw_true⟩

/-- Gain `g` wheels if all first losses at exponent `e` have gap at least `g`. -/
private def Gap (e g : Nat) : Prop :=
  ∀ {d : Nat → Nat → Bool} {a b : Nat}, Recurrence d → PrefixClocks d →
    FirstLoss d a e → NextWhite d a b → a + g ≤ b

private theorem nextClock {d : Nat → Nat → Bool} {k e g : Nat}
    (law : Recurrence d) (root : d 0 0 = true) (clocks : PrefixClocks d)
    (hk : 1 ≤ k) (start : Clock d k (2 ^ e)) (gap : Gap e g) :
    Clock d (k + g) (2 ^ (e + 1)) := by
  have each (i : Nat) : ∃ p, 0 < p ∧ PeriodFrom (d i) 0 p := by
    obtain ⟨p, h, c⟩ := clocks i
    exact ⟨p, h, c i (by omega)⟩
  obtain ⟨a, _, _, prior, white, flip⟩ := first_clock_loss law root each (Nat.two_pow_pos e) hk start
  have loss : FirstLoss d a e := by
    refine ⟨prior, ?_, white, flip⟩
    obtain ⟨u, c, minimal⟩ := dyadic_prefix_clock law root each a
    have ue : e ≤ u := by
      apply Nat.le_of_not_gt
      intro less
      have h := law.2.2 (a - 1)
      rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at h
      have w : PeriodFrom (d (a + 1)) 0 (2 ^ (u + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Rule30LeftReset.white_double h (c (a - 1) (by omega)) (fun t _ => white t)
      have bad := liftClock w (show u + 1 ≤ e by omega) 0 (by omega)
      rw [flip] at bad
      cases x : d (a + 1) 0 <;> rw [x] at bad <;> contradiction
    exact fun q hq ok => Nat.le_trans (Nat.pow_le_pow_right (by decide) ue) (minimal q hq ok)
  obtain ⟨b, nxt⟩ := exists_next_white law root clocks a
  have fit := gap law clocks loss nxt
  have child : PeriodFrom (d (a + 1)) 0 (2 ^ (e + 1)) := by
    intro t _
    rw [Nat.pow_succ, show t + 2 ^ e * 2 = t + 2 ^ e + 2 ^ e by omega, flip, flip, Bool.not_not]
  intro i hi
  by_cases small : i ≤ a
  · exact liftClock (prior i small) (by omega)
  · exact Rule30DoublingLanes.period_between_whites law clocks loss.white child nxt i
      (by omega) (by omega)

private theorem advance {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T e g : Nat} (hk : 1 ≤ k) (start : Prefix b k T (2 ^ e)) (gap : Gap e g) :
    Prefix b (k + g) (T + g * 2 ^ (e + 1)) (2 ^ (e + 1)) := by
  obtain ⟨d, hd, h0, clocks, matchD⟩ := recurrent law root
  have init : Clock d k (2 ^ e) := by
    intro i hi
    apply pullClock (T := T + 2 ^ i) (Nat.two_pow_pos i) (matchD i).1
    intro t ht
    have := Nat.two_pow_pos i
    have := Nat.two_pow_pos e
    rw [(matchD i).2 _ (by omega), (matchD i).2 t (by omega), start i hi t (by omega)]
  have c := nextClock hd h0 clocks hk init gap
  have final (i : Nat) (hi : i ≤ k + g) : ∃ s, PeriodFrom (b i) s (2 ^ (e + 1)) := by
    refine ⟨2 ^ i, fun t ht => ?_⟩
    have := Nat.two_pow_pos (e + 1)
    rw [← (matchD i).2 _ (by omega), ← (matchD i).2 t ht, c i hi t (by omega)]
  suffices h : ∀ n, n ≤ g → Prefix b (k + n) (T + n * 2 ^ (e + 1)) (2 ^ (e + 1)) from h g (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    simpa using (show Prefix b k T (2 ^ (e + 1)) from fun i hi => liftClock (start i hi) (by omega))
  | succ n ih =>
    intro hn
    rw [Nat.succ_mul, ← Nat.add_assoc T]
    exact periodStep (k := k + n) law (by omega) (Nat.two_pow_pos _) (ih (by omega)) (final _ (by omega))
end

section
/-! Gap certificates at widths 24 and 26 for `pairedGapExclude`, checked by the kernel with
shallow halving so in-process verification stays within a 4 MB thread stack. -/
open Rule30FirstLossBounds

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
    · simp [hj, show j < n by omega, show ¬(n / 2 ≤ j) by omega]
    · have h1 : n / 2 ≤ j := by omega
      have h2 : n / 2 + (j - n / 2) = j := by omega
      by_cases hjn : j < n
      · have h3 : j - n / 2 < n - n / 2 := by omega
        simp [hj, h1, h2, h3, hjn]
      · have h3 : ¬(j - n / 2 < n - n / 2) := by omega
        simp [hj, h1, h2, h3, hjn]

private noncomputable def halvingPlanes (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := halvingPack 16 (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B) (fun _ st => stepPlanesNat nw B allB st) k

private theorem halvingPlanes_eq : @halvingPlanes = @runPlanesNat := by
  funext R k
  simp only [halvingPlanes, runPlanesNat, halvingPack_eq]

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

private theorem gap28 {e : Nat} (he : 12 ≤ e) : Gap e 28 := by
  intro d a b law clocks loss next
  have h := firstLoss_gap_ge_23_of_two_le law clocks (by omega) loss next
  have h24 := pairedGapExclude_sound law clocks gap24 (Nat.zero_le _) loss next
  have h26 := pairedGapExclude_sound law clocks gap26 (Nat.zero_le _) loss next
  by_cases odd : (b - a) % 2 = 1
  · have := odd_gap_ge_two_mul_add_five law clocks loss next odd
    omega
  · omega
end

section
open Rule30Diagonals Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30FourFrontsBase Rule30FourFronts
open Rule30FourLeftSides Rule30Prize

def depth (n : Nat) : Nat := 87866 + 23 * n + 5 * (n - 8)
def onset (p : Nat) : Nat := 176679 + 56 * p

private theorem initialClock {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    Prefix b 87866 177575 16 := by
  obtain ⟨s, hs, h⟩ := forced_front_four_uniform law root
  have useStrip (v : Nat) (returns : Rule30UniversalLeftSide.rowAt 87867 v 16 = v)
      (eq : OnStrip b v s 177560 87866) : Prefix b 87866 177575 16 := by
    intro i hi t ht
    have u := eq i hi (t - s) (by omega)
    have w := eq i hi (t - s + 16) (by omega)
    rw [show t - s + 16 + s = t + 16 by omega, Sp_add_mul returns i (t - s) 1] at w
    rw [show t - s + s = t by omega] at u
    exact w.trans u.symm
  rcases h with h | h | h | h
  · exact useStrip _ A0_return h
  · exact useStrip _ A1_return h
  · exact useStrip _ B0_return h
  · exact useStrip _ B1_return h

private theorem boundary {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) (n : Nat) :
    Prefix b (depth n) (onset (2 ^ (4 + n))) (2 ^ (4 + n)) := by
  induction n with
  | zero => exact initialClock law root
  | succ n ih =>
    have bound : 1 ≤ depth n := by unfold depth; omega
    have step (g : Nat) (size : g ≤ 28) (de : depth (n + 1) = depth n + g)
        (h : Gap (4 + n) g) : Prefix b (depth (n + 1)) (onset (2 ^ (4 + (n + 1)))) (2 ^ (4 + (n + 1))) := by
      have z := advance law root bound ih h
      intro i hi
      rw [de] at hi
      apply period_mono (z i hi)
      have mul := Nat.mul_le_mul_right (2 ^ (4 + n + 1)) size
      unfold onset
      rw [show 4 + (n + 1) = 4 + n + 1 by omega, Nat.pow_succ]
      rw [Nat.pow_succ] at mul
      omega
    by_cases large : 8 ≤ n
    · exact step 28 (by omega) (by unfold depth; omega) (gap28 (by omega))
    · apply step 23 (by omega) (by unfold depth; omega)
      intro d a b' hd clocks loss next
      exact Rule30FirstLossBounds.firstLoss_gap_ge_23_of_two_le hd clocks (by omega) loss next
end

/-! ### Moving-edge backward alternating erosion and logarithmic black-run bounds -/

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30EdgeLocation
open Rule30Diagonals Rule30FiniteDiagonals Rule30Prize

private def altAt (p u t : Nat) : Bool := decide ((u + t) % 2 = p % 2)

private theorem altAt_self (m a r : Nat) : altAt (m + a) (m + r) (a + r) = true := by
  unfold altAt
  exact decide_eq_true (by omega)

private theorem altAt_two_u (p u t : Nat) : altAt p (u + 2) t = altAt p u t := by
  unfold altAt
  rw [show (u + 2 + t) % 2 = (u + t) % 2 by omega]

private theorem altAt_flip (p u1 t1 u2 t2 : Nat) (h : (u1 + t1) % 2 ≠ (u2 + t2) % 2) :
    altAt p u1 t1 = !altAt p u2 t2 := by
  unfold altAt
  by_cases h2 : (u2 + t2) % 2 = p % 2
  · rw [decide_eq_true h2, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h2, decide_eq_true (by omega)]; rfl

private theorem altAt_same (p u1 t1 u2 t2 : Nat) (h : (u1 + t1) % 2 = (u2 + t2) % 2) :
    altAt p u1 t1 = altAt p u2 t2 := by
  unfold altAt; rw [h]

private theorem black_row_at_a {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L : Nat} (hLm : L ≤ m + 1) (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    ∀ u, m + 1 - L ≤ u → u ≤ m → b u a = altAt (m + a) u a := by
  have tri : ∀ d, d < L → ∀ r, d + r < L →
      b (m + r - d) (a + r) = altAt (m + a) (m + r - d) (a + r) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd r hdr
      match d with
      | 0 =>
        simpa [altAt_self] using run r (by omega)
      | 1 =>
        have step := law.2.2 (m + r - 1) (a + r)
        rw [show m + r - 1 + 1 = m + r by omega,
            show m + r - 1 + 2 = m + (r + 1) by omega,
            show a + r + 1 = a + (r + 1) by omega,
            run r (by omega), run (r + 1) (by omega)] at step
        have hpar : altAt (m + a) (m + r - 1) (a + r) = false := by
          rw [altAt_flip (m + a) (m + r - 1) (a + r) (m + r) (a + r) (by omega), altAt_self]
          rfl
        rw [hpar]
        revert step
        cases b (m + r - 1) (a + r) <;> cases b (m + (r + 1)) (a + r) <;> decide
      | d' + 2 =>
        let j := m + r - (d' + 2)
        have step := law.2.2 j (a + r)
        have hj1 : j + 1 = m + r - (d' + 1) := by dsimp [j]; omega
        have hj2 : j + 2 = m + r - d' := by dsimp [j]; omega
        have hj2' : j + 2 = m + (r + 1) - (d' + 1) := by dsimp [j]; omega
        have v_out : b (j + 2) (a + r + 1) = altAt (m + a) (j + 2) (a + r + 1) := by
          rw [hj2', show a + r + 1 = a + (r + 1) by omega]
          exact ih (d' + 1) (by omega) (by omega) (r + 1) (by omega)
        have v1 : b (j + 1) (a + r) = altAt (m + a) (j + 1) (a + r) := by
          rw [hj1]; exact ih (d' + 1) (by omega) (by omega) r (by omega)
        have v2 : b (j + 2) (a + r) = altAt (m + a) (j + 2) (a + r) := by
          rw [hj2]; exact ih d' (by omega) (by omega) r (by omega)
        rw [v_out, v1, v2,
            altAt_flip (m + a) (j + 1) (a + r) j (a + r) (by omega),
            altAt_same (m + a) (j + 2) (a + r) j (a + r) (by omega),
            altAt_flip (m + a) (j + 2) (a + r + 1) j (a + r) (by omega)] at step
        revert step
        cases b j (a + r) <;> cases altAt (m + a) j (a + r) <;> decide
  intro u hlo hhi
  have h := tri (m - u) (by omega) 0 (by omega)
  rw [show m + 0 - (m - u) = u by omega] at h
  exact h

private theorem undo_rec {b : Nat → Nat → Bool} (law : Recurrence b) (j t : Nat) :
    b j t = xor (b (j + 2) (t + 1)) (b (j + 1) t || b (j + 2) t) := by
  rw [law.2.2 j t]
  cases b j t <;> cases b (j + 1) t <;> cases b (j + 2) t <;> rfl

private theorem erode_row {b : Nat → Nat → Bool} (law : Recurrence b) {p t A B : Nat}
    (hA : 2 ≤ A) (hAB : A + 3 ≤ B)
    (row : ∀ u, A ≤ u → u ≤ B → b u (t + 1) = altAt p u (t + 1)) :
    ∀ u, A - 2 ≤ u → u ≤ B - 5 → b u t = altAt p u t := by
  have e2 := undo_rec law (B - 2) t
  have e3 := undo_rec law (B - 3) t
  have e4 := undo_rec law (B - 4) t
  have e5 := undo_rec law (B - 5) t
  rw [show B - 2 + 1 = B - 1 by omega, show B - 2 + 2 = B by omega,
      row B (by omega) (by omega),
      altAt_same p B (t + 1) (B - 5) t (by omega)] at e2
  rw [show B - 3 + 1 = B - 2 by omega, show B - 3 + 2 = B - 1 by omega,
      row (B - 1) (by omega) (by omega),
      altAt_flip p (B - 1) (t + 1) (B - 5) t (by omega)] at e3
  rw [show B - 4 + 1 = B - 3 by omega, show B - 4 + 2 = B - 2 by omega,
      row (B - 2) (by omega) (by omega),
      altAt_same p (B - 2) (t + 1) (B - 5) t (by omega)] at e4
  rw [show B - 5 + 1 = B - 4 by omega, show B - 5 + 2 = B - 3 by omega,
      row (B - 3) (by omega) (by omega),
      altAt_flip p (B - 3) (t + 1) (B - 5) t (by omega)] at e5
  have b5 : b (B - 5) t = altAt p (B - 5) t := by
    rw [e5, e4, e3, e2]
    generalize altAt p (B - 5) t = zv
    generalize b (B - 1) t = u1
    generalize b B t = u0
    cases zv <;> cases u1 <;> cases u0 <;> rfl
  intro u hlo hhi
  by_cases heq5 : u = B - 5
  · subst u; exact b5
  have e6 := undo_rec law (B - 6) t
  rw [show B - 6 + 1 = B - 5 by omega, show B - 6 + 2 = B - 4 by omega,
      row (B - 4) (by omega) (by omega),
      altAt_same p (B - 4) (t + 1) (B - 5) t (by omega)] at e6
  have b6 : b (B - 6) t = altAt p (B - 6) t := by
    rw [altAt_flip p (B - 6) t (B - 5) t (by omega), e6, b5, e4, e3, e2]
    generalize altAt p (B - 5) t = zv
    generalize b (B - 1) t = u1
    generalize b B t = u0
    cases zv <;> cases u1 <;> cases u0 <;> rfl
  have walk : ∀ n, n + A ≤ B - 4 →
      b (B - 6 - n) t = altAt p (B - 6 - n) t ∧
      b (B - 5 - n) t = altAt p (B - 5 - n) t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using b6, by simpa using b5⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, by rwa [show B - 5 - (n + 1) = B - 6 - n by omega]⟩
      have step := undo_rec law (B - 6 - (n + 1)) t
      rw [show B - 6 - (n + 1) + 1 = B - 6 - n by omega,
          show B - 6 - (n + 1) + 2 = B - 5 - n by omega,
          row (B - 5 - n) (by omega) (by omega), h1, h2,
          altAt_same p (B - 6 - n) t (B - 5 - n) (t + 1) (by omega),
          altAt_flip p (B - 5 - n) t (B - 5 - n) (t + 1) (by omega)] at step
      rw [step, altAt_flip p (B - 6 - (n + 1)) t (B - 5 - n) (t + 1) (by omega)]
      cases altAt p (B - 5 - n) (t + 1) <;> decide
  have h := (walk (B - 6 - u) (by omega)).1
  rwa [show B - 6 - (B - 6 - u) = u by omega] at h

private theorem black_rewind {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L s : Nat} (hs : s ≤ a) (hL : 3 * s + 1 ≤ L) (hm : L + 2 * s ≤ m + 1)
    (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    ∀ u, m + 1 - L - 2 * s ≤ u → u ≤ m - 5 * s → b u (a - s) = altAt (m + a) u (a - s) := by
  induction s with
  | zero =>
    simpa using black_row_at_a law (by omega) run
  | succ s ih =>
    intro u hlo hhi
    have prev := ih (by omega) (by omega) (by omega)
    exact erode_row law (A := m + 1 - L - 2 * s) (B := m - 5 * s) (t := a - (s + 1))
      (by omega) (by omega)
      (fun j hj1 hj2 => by rw [show a - (s + 1) + 1 = a - s by omega]; exact prev j hj1 hj2)
      u (by omega) (by omega)

private theorem black_at_white_even {b : Nat → Nat → Bool} (law : Recurrence b)
    {a m L w U : Nat} (hwm : w ≤ m) (hage : 5 * U + (m - w) ≤ 5 * a)
    (heven : ((m - w) % 5) % 2 = 0)
    (white : ∀ t, U ≤ t → b w t = false)
    (run : ∀ r, r < L → b (m + r) (a + r) = true) :
    L ≤ 3 * ((m - w) / 5) + (m - w) % 5 := by
  let s := (m - w) / 5
  let r := (m - w) % 5
  apply Nat.le_of_not_lt
  intro hlt
  let L0 := 3 * s + r + 1
  have hrew := black_rewind law (a := a) (m := m) (L := L0) (s := s)
    (by dsimp [s]; omega) (by dsimp [L0]; omega) (by dsimp [L0, s, r]; omega)
    (fun i hi => run i (by dsimp [L0] at hi; omega))
  have atW := hrew w (by dsimp [L0, s, r]; omega) (by dsimp [s, r]; omega)
  have htrue : altAt (m + a) w (a - s) = true := by
    unfold altAt
    exact decide_eq_true (by dsimp [s, r] at heven ⊢; omega)
  rw [white (a - s) (by dsimp [s]; omega), htrue] at atW
  exact Bool.false_ne_true atW

/-- A `p`-periodic prefix through wheel `k ≥ 1` limits any black run of length `L` starting at
moving-edge distance `m ≥ k + 4p` at age `a` to `5L + 3k ≤ 3m + 16`. No dyadic assumption on `p`
is needed. -/
theorem black_run_of_prefix {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p) (start : Prefix b k T p)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 3 * k ≤ 3 * m + 16 := by
  let J := k + 4 * p
  rcases prefix_or_anchor law root hk hp start (4 * p) with prefJ | ⟨w, hw_lo, hw_hi, hw_false, _⟩
  · let s := (m - J) / 5
    let r := (m - J) % 5
    have htau : T + 4 * p * p ≤ a - s := by dsimp [s, J]; omega
    have hL : L ≤ 3 * s + r + 2 * p + 1 := by
      apply Nat.le_of_not_lt
      intro hlt
      let L0 := 3 * s + r + 2 * p + 2
      have hrew := black_rewind law (a := a) (m := m) (L := L0) (s := s)
        (by dsimp [s, J]; omega) (by dsimp [L0]; omega) (by dsimp [L0, s, r, J]; omega)
        (fun i hi => run i (by dsimp [L0] at hi; omega))
      let tau := a - s
      have cycJ : Cycles (view b tau) (J : Nat) p :=
        atFrame ⟨period_mono (prefJ (J - 1) (by dsimp [J]; omega)) htau,
                 period_mono (prefJ J (by dsimp [J]; omega)) htau⟩ (by dsimp [J]; omega)
      have cycJ2 : Cycles (view b tau) ((J - 2 : Nat) : Int) p :=
        atFrame ⟨period_mono (prefJ (J - 2 - 1) (by dsimp [J]; omega)) htau,
                 period_mono (prefJ (J - 2) (by dsimp [J]; omega)) htau⟩ (by dsimp [J]; omega)
      have words : SameWord (view b tau) (view b tau) (J : Nat) ((J - 2 : Nat) : Int) (2 * p) := by
        intro i hi
        let j := J - 2 - i
        have e1 := hrew j (by dsimp [j, L0, s, r, J]; omega) (by dsimp [j, s, r, J]; omega)
        have e2 := hrew (j + 2) (by dsimp [j, L0, s, r, J]; omega) (by dsimp [j, s, r, J]; omega)
        unfold view
        rw [Nat.add_zero,
            show ((J : Nat) : Int) - i = ((j + 2 : Nat) : Int) by dsimp [j, J]; omega,
            show ((J - 2 : Nat) : Int) - i = (j : Int) by dsimp [j, J]; omega]
        simp only [show ¬(j : Int) < 0 by omega, show ¬(((j + 2 : Nat) : Int) < 0) by omega,
          ite_false, Int.toNat_natCast]
        change b (j + 2) tau = b j tau
        rw [e1, e2, altAt_two_u]
      have edge := view_edge law root tau
      have eq := locate (view_law law tau) (view_law law tau) edge edge
        (by dsimp [J]; omega) hp cycJ cycJ2 words
      dsimp [J] at eq
      omega
    dsimp [s, r, J] at hL
    omega
  · let s := (m - w) / 5
    let r := (m - w) % 5
    have hmul : (w - k) * p ≤ 4 * p * p :=
      Nat.mul_le_mul_right p (show w - k ≤ 4 * p by omega)
    by_cases hev : r % 2 = 0
    · have hbound := black_at_white_even law (a := a) (m := m) (L := L) (w := w)
        (U := T + (w - k) * p) (by omega) (by omega) hev hw_false run
      dsimp [s, r] at hev hbound
      omega
    · by_cases hL0 : L = 0
      · subst L; omega
      · have hr_lt : r < 4 := by dsimp [r] at hev ⊢; omega
        have hev' : (((m + 1) - w) % 5) % 2 = 0 := by dsimp [r] at hr_lt hev; omega
        have hbound := black_at_white_even law (a := a + 1) (m := m + 1) (L := L - 1) (w := w)
          (U := T + (w - k) * p) (by omega) (by omega) hev' hw_false
          (fun i hi => by
            rw [show m + 1 + i = m + (i + 1) by omega, show a + 1 + i = a + (i + 1) by omega]
            exact run (i + 1) (by omega))
        dsimp [s, r] at hr_lt hbound
        omega

/-- Equal prefixes through wheel `k` at ticks `T` and `T + p` (`p ≥ 1`) suffice for the black-run
bound `5L + 3k ≤ 3m + 16`. -/
theorem black_run_of_return {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (ret : ∀ j, j ≤ k → b j (T + p) = b j T)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 3 * k ≤ 3 * m + 16 := by
  have step : ∀ n, ∀ j, j ≤ k → b j (T + n + p) = b j (T + n) := by
    intro n
    induction n with
    | zero => intro j hj; simpa using ret j hj
    | succ n ih =>
      intro j hj
      match j with
      | 0 => rw [edgeAt law root, edgeAt law root]
      | 1 =>
        rw [show T + (n + 1) + p = (T + n + p) + 1 by omega,
            show T + (n + 1) = (T + n) + 1 by omega,
            law.2.1, law.2.1, ih 0 (by omega), ih 1 (by omega)]
      | j' + 2 =>
        rw [show T + (n + 1) + p = (T + n + p) + 1 by omega,
            show T + (n + 1) = (T + n) + 1 by omega,
            law.2.2, law.2.2, ih j' (by omega), ih (j' + 1) (by omega), ih (j' + 2) (by omega)]
  have pref : Prefix b k T p := fun i hi t ht => by
    simpa [show T + (t - T) + p = t + p by omega, show T + (t - T) = t by omega] using
      step (t - T) i hi
  exact black_run_of_prefix law root hk hp pref age width run

/-- Reverse form: a black run exceeding `3m + 16 - 3k` forces a prefix mismatch between `T` and `T + p`. -/
theorem black_forced_disagreement {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {k T p a m L : Nat} (hk : 1 ≤ k) (hp : 0 < p)
    (age : 5 * (T + 4 * p * p) + m ≤ 5 * a + k) (width : k + 4 * p ≤ m)
    (run : ∀ t, t < L → b (m + t) (a + t) = true)
    (long : 3 * m + 16 < 5 * L + 3 * k) :
    ∃ j, j ≤ k ∧ b j (T + p) ≠ b j T := by
  apply Classical.byContradiction
  intro none
  have ret : ∀ j, j ≤ k → b j (T + p) = b j T := fun j hj =>
    Classical.byContradiction fun ne => none ⟨j, hj, ne⟩
  have h := black_run_of_return law root hk hp ret age width run
  omega

private theorem black_geometric {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true)
    {a m L : Nat} (hm_lo : a ≤ 2 * m)
    (hwin : (262144 ≤ a ∧ m ≤ a) ∨ (300000 ≤ a ∧ m ≤ 2 * a))
    (run : ∀ t, t < L → b (m + t) (a + t) = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * m := by
  have ha_pos : 262144 ≤ a := by rcases hwin with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hlog : 18 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha_pos
  by_cases h18 : a.log2 = 18
  · have ha_hi : a < 524288 := by
      apply Nat.lt_of_not_ge
      intro hge
      have : 19 ≤ a.log2 := (Nat.le_log2 (by omega)).2 hge
      omega
    have pref := boundary law root 2
    have h := black_run_of_prefix law root (k := depth 2) (T := onset 64) (p := 64)
      (by unfold depth; omega) (by decide) pref
      (by unfold depth onset; rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by unfold depth; omega) run
    unfold depth at h
    omega
  · have hlog19 : 19 ≤ a.log2 := by omega
    let n := (a.log2 - 12) / 2
    have hn3 : 3 ≤ n := by dsimp [n]; omega
    let p := 2 ^ (4 + n)
    have hp128 : 128 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n]; omega : 7 ≤ 4 + n)
    have fit : 12 + 2 * n ≤ a.log2 := by dsimp [n]; omega
    have hpow : 16 * (p * p) ≤ a := by
      have h1 : 2 ^ (12 + 2 * n) ≤ a := (Nat.le_log2 (by omega)).1 fit
      have h2 : 2 ^ (12 + 2 * n) = 16 * (p * p) := by
        dsimp [p]
        rw [show 12 + 2 * n = 4 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
      rwa [← h2]
    have sq : 128 * p ≤ p * p := Nat.mul_le_mul_right p hp128
    have pref : Prefix b (depth n) (onset p) p := boundary law root n
    have ns : n ≤ p := by
      have := Nat.lt_two_pow_self (n := 4 + n)
      dsimp [p]; omega
    have hage_p : 5 * (onset p + 4 * p * p) + m ≤ 5 * a + depth n := by
      by_cases hn3_eq : n = 3
      · have ha19 : 524288 ≤ a := by
          have := (Nat.le_log2 (by omega : a ≠ 0)).1 hlog19
          omega
        have hp_eq : p = 128 := by dsimp [p]; rw [hn3_eq]
        rw [hp_eq, hn3_eq]
        unfold depth onset
        rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · have hp256 : 256 ≤ p :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [n] at hn3_eq ⊢; omega : 8 ≤ 4 + n)
        have sq256 : 256 * p ≤ p * p := Nat.mul_le_mul_right p hp256
        unfold depth onset
        rw [Nat.mul_assoc 4 p p]
        rcases hwin with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h := black_run_of_prefix law root (k := depth n) (T := onset p) (p := p)
      (by unfold depth; omega) (Nat.two_pow_pos _) pref hage_p
      (by unfold depth; omega) run
    dsimp [depth, n] at h
    omega

/-- Uniform `O(log a)` black-run margin across every left-bounded configuration (`m ≤ a` from
`a ≥ 262,144`, and `m ≤ 2a` from `a ≥ 300,000`, whenever `a ≤ 2m`). -/
theorem every_column_black {x : Int → Bool} {lo i : Int} (left : ∀ j, j < lo → x j = false)
    (black : x lo = true) {a m L : Nat} (whereAt : (m : Int) = a + i - lo)
    (hm_lo : a ≤ 2 * m)
    (hwin : (262144 ≤ a ∧ m ≤ a) ∨ (300000 ≤ a ∧ m ≤ 2 * a))
    (run : ∀ t, t < L → Rule30Realization.evol x (a + t) i = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * m := by
  have root : Ld x lo 0 0 = true := by simpa [Ld, Rule30Realization.evol] using black
  apply black_geometric (Ld_recurrence left) root hm_lo hwin
  intro t ht
  unfold Ld
  rw [show lo - ↑(a + t : Nat) + ↑(m + t : Nat) = i by omega]
  exact run t ht

/-- Logarithmic black-run margin at the centre of the single seed (`a ≥ 262,144`), upgrading
`Rule30WhiteSpacing.black_run_loglog_spaced` from `O(log log a)` to `42⌊log₂ a⌋`. -/
theorem seed_black_log {a L : Nat} (ha : 262144 ≤ a)
    (run : ∀ i, i < L → center (a + i) = true) :
    5 * L + 42 * a.log2 + 262916 ≤ 3 * a := by
  have law : Recurrence D :=
    ⟨by intro t; rw [D_zero, D_zero], by intro t; rw [D_one, D_zero]; rfl, D_step⟩
  apply black_geometric law (D_zero 0) (by omega) (Or.inl ⟨ha, Nat.le_refl _⟩)
  intro i hi
  unfold D
  rw [Int.sub_self]
  exact run i hi
end

/-! ### Coupled nonconstant periodic centre windows via `tile_stop` -/

section
open Rule30Jen Rule30Realization Rule30Diagonals Rule30FiniteDiagonals Rule30AgedLeftDiagonals
open Rule30Ether Rule30EtherThree Rule30PeriodFourSkeleton

private theorem evol_add_local (c : Int → Bool) (s : Nat) : ∀ (t : Nat) (p : Int),
    evol (evol c s) t p = evol c (s + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (evol c s) t (p - 1)) (evol (evol c s) t p) (evol (evol c s) t (p + 1)) =
      evol c (s + (t + 1)) p
    rw [evol_add_local c s t (p - 1), evol_add_local c s t p, evol_add_local c s t (p + 1),
        show s + (t + 1) = (s + t) + 1 by omega]
    rfl

private theorem evol_step_local (c : Int → Bool) (t : Nat) (p : Int) :
    evol c (t + 1) p = rule (evol c t (p - 1)) (evol c t p) (evol c t (p + 1)) := rfl

private theorem evol_left_local (c : Int → Bool) (t : Nat) (p : Int) :
    evol c t (p - 1) = xor (evol c (t + 1) p) (evol c t p || evol c t (p + 1)) := by
  rw [evol_step_local]
  cases evol c t (p - 1) <;> cases evol c t p <;> cases evol c t (p + 1) <;> rfl

private theorem west_agree {c1 c2 : Int → Bool} {H : Nat}
    (h0 : ∀ t, t ≤ H → evol c1 t 0 = evol c2 t 0)
    (h1 : ∀ t, t < H → evol c1 t (-1) = evol c2 t (-1)) :
    ∀ (d t : Nat), t + d ≤ H → evol c1 t (-(d : Int)) = evol c2 t (-(d : Int)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t htd
    match d with
    | 0 => simpa using h0 t (by omega)
    | 1 => simpa using h1 t (by omega)
    | m + 2 =>
      rw [show -((m + 2 : Nat) : Int) = -((m + 1 : Nat) : Int) - 1 by omega,
          evol_left_local, evol_left_local,
          show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega,
          ih (m + 1) (by omega) (t + 1) (by omega),
          ih (m + 1) (by omega) t (by omega),
          ih m (by omega) t (by omega)]

private theorem ether_clock_budget {T : Nat} (hT : 262144 ≤ T) :
    ∃ n : Nat,
      let B := 2 ^ (4 + n)
      onset B + (2 * B + 11) * B ≤ T ∧
      depth n + 2 * B + 11 ≤ T ∧
      14 * T.log2 + 87672 ≤ depth n := by
  have hlog : 18 ≤ T.log2 := (Nat.le_log2 (by omega)).2 hT
  by_cases h18 : T.log2 = 18
  · refine ⟨3, by unfold onset; omega, by unfold depth; omega, by unfold depth; omega⟩
  · have hlog19 : 19 ≤ T.log2 := by omega
    let n := (T.log2 - 10) / 2
    refine ⟨n, ?_, ?_, ?_⟩
    · by_cases hn4 : n = 4
      · have h524 : 524288 ≤ T := by
          have := (Nat.le_log2 (by omega : T ≠ 0)).1 hlog19
          omega
        rw [hn4]; unfold onset; omega
      · have hn5 : 5 ≤ n := by dsimp [n] at hn4 ⊢; omega
        let B := 2 ^ (4 + n)
        have hB : 512 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ 4 + n)
        have fit : 10 + 2 * n ≤ T.log2 := by dsimp [n]; omega
        have hpow : 4 * (B * B) ≤ T := by
          have h1 : 2 ^ (10 + 2 * n) ≤ T := (Nat.le_log2 (by omega)).1 fit
          have h2 : 2 ^ (10 + 2 * n) = 4 * (B * B) := by
            dsimp [B]
            rw [show 10 + 2 * n = 2 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
          rwa [← h2]
        have sq : 512 * B ≤ B * B := Nat.mul_le_mul_right B hB
        change onset B + (2 * B + 11) * B ≤ T
        unfold onset
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
    · by_cases hn4 : n = 4
      · have h524 : 524288 ≤ T := by
          have := (Nat.le_log2 (by omega : T ≠ 0)).1 hlog19
          omega
        rw [hn4]; unfold depth; omega
      · have hn5 : 5 ≤ n := by dsimp [n] at hn4 ⊢; omega
        let B := 2 ^ (4 + n)
        have hB : 512 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ 4 + n)
        have fit : 10 + 2 * n ≤ T.log2 := by dsimp [n]; omega
        have hpow : 4 * (B * B) ≤ T := by
          have h1 : 2 ^ (10 + 2 * n) ≤ T := (Nat.le_log2 (by omega)).1 fit
          have h2 : 2 ^ (10 + 2 * n) = 4 * (B * B) := by
            dsimp [B]
            rw [show 10 + 2 * n = 2 + ((4 + n) + (4 + n)) by omega, Nat.pow_add, Nat.pow_add]
          rwa [← h2]
        have sq : 512 * B ≤ B * B := Nat.mul_le_mul_right B hB
        have ns : n ≤ B := by
          have := Nat.lt_two_pow_self (n := 4 + n)
          dsimp [B]; omega
        change depth n + 2 * B + 11 ≤ T
        unfold depth; omega
    · dsimp [depth, n]; omega

private theorem ether_collision {c e : Int → Bool} {W T S H q wmax : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hTS : T ≤ S) (hq0 : 0 < q) (hq12 : q ≤ 12)
    (eper : ∀ p : Int, e (p + (q : Int)) = e p)
    (ehit : ∀ p : Int, ∃ r, r ≤ wmax ∧ evol e r (p - (r : Int)) = true)
    (agree : ∀ d r : Nat, r + d ≤ H → evol c (S + r) (-(d : Int)) = evol e r (-(d : Int)))
    (hbudget : W + S + 2 * wmax ≤ H + (14 * T.log2 + 87672)) : False := by
  obtain ⟨n, htime, hwidth, hk_lo⟩ := ether_clock_budget hT
  let B := 2 ^ (4 + n)
  let k := depth n
  change onset B + (2 * B + 11) * B ≤ T at htime
  change k + 2 * B + 11 ≤ T at hwidth
  change 14 * T.log2 + 87672 ≤ k at hk_lo
  have law : Recurrence (Ld c (-(W : Int))) := Ld_recurrence hleft
  have root : Ld c (-(W : Int)) 0 0 = true := by simpa [Ld, evol] using hblack
  have pref := boundary law root n
  have pair : Pair (Ld c (-(W : Int))) k (onset B) B := ⟨pref _ (by dsimp [k, depth]; omega), pref _ (Nat.le_refl _)⟩
  have hmul : (2 * B + q - 1) * B ≤ (2 * B + 11) * B := Nat.mul_le_mul_right B (by omega)
  apply tile_stop law root (k := k) (T := onset B) (p := B) (q := q) (a := S)
    (by dsimp [k, depth]; omega) (Nat.two_pow_pos _) hq0 pair (by omega)
  · intro i hi1 hi2
    obtain ⟨r, hr_le, hr_hit⟩ := ehit ((i : Int) - (W : Int) - (S : Int))
    refine ⟨S + r, by omega, ?_⟩
    let d := W + S + r - i
    have hd_eq : -(W : Int) - ↑(S + r : Nat) + (i : Int) = -(d : Int) := by dsimp [d]; omega
    have hp_eq : (i : Int) - (W : Int) - (S : Int) - (r : Int) = -(d : Int) := by dsimp [d]; omega
    unfold Ld
    rw [hd_eq, agree d r (by dsimp [d]; omega), ← hp_eq]
    exact hr_hit
  · intro i hi1 hi2
    let d1 := W + S - i
    let d2 := W + S - (i + q)
    have hd1 : -(W : Int) - (S : Int) + (i : Int) = -(d1 : Int) := by dsimp [d1]; omega
    have hd2 : -(W : Int) - (S : Int) + ↑(i + q : Nat) = -(d2 : Int) := by dsimp [d2]; omega
    unfold Ld
    rw [hd1, hd2, show S = S + 0 by omega,
        agree d1 0 (by dsimp [d1]; omega), agree d2 0 (by dsimp [d2]; omega)]
    show e (-(d1 : Int)) = e (-(d2 : Int))
    rw [show -(d2 : Int) = -(d1 : Int) + (q : Int) by dsimp [d1, d2]; omega, eper]

/-! #### Period-4 `0011` coupled OR-gate entry and `skeleton_0011` -/

private def ref4 (p : Int) : Bool := ether ((p + 4) % 7).toNat 0

private theorem evol_ref4 : ∀ (t : Nat) (p : Int),
    evol ref4 t p = ether ((p + 4) % 7).toNat t
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol ref4 t (p - 1)) (evol ref4 t p) (evol ref4 t (p + 1)) =
      ether ((p + 4) % 7).toNat (t + 1)
    rw [evol_ref4 t (p - 1), evol_ref4 t p, evol_ref4 t (p + 1), ether_rule]
    congr 1
    · exact ether_congr (by omega) rfl
    · exact ether_congr (by omega) rfl

private theorem ref4_per (p : Int) : ref4 (p + 7) = ref4 p := by
  unfold ref4
  exact ether_congr (by omega) rfl

private theorem ether4_diag_small : ∀ (j : Fin 7) (φ : Fin 4),
    ∃ r : Fin 6, ether ((j.val + 7 - r.val) % 7) (φ.val + r.val) = true := by
  decide

private theorem ref4_hit (p : Int) : ∃ r, r ≤ 5 ∧ evol ref4 r (p - (r : Int)) = true := by
  let j0 := ((p + 4) % 7).toNat
  obtain ⟨r, hr⟩ := ether4_diag_small ⟨j0, by dsimp [j0]; omega⟩ ⟨0, by decide⟩
  refine ⟨r.val, by omega, ?_⟩
  rw [evol_ref4, ← hr]
  have hmod : ((p - (r.val : Int) + 4) % 7).toNat % 7 = ((j0 + 7 - r.val) % 7) % 7 := by
    have hr6 : r.val < 6 := r.isLt
    dsimp [j0]; omega
  exact ether_congr hmod (show r.val % 4 = (0 + r.val) % 4 by omega)

private theorem ref4_center (t : Nat) : evol ref4 t 0 = decide (2 ≤ t % 4) := by
  rw [evol_ref4]
  change ether 4 t = _
  exact (aligned_spec aligned_0011_4 t).trans (wordAt_0011 t)

private theorem ref4_left (t : Nat) :
    evol ref4 t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  rw [evol_ref4]
  change ether 3 t = _
  unfold ether
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with p | p | p | p <;>
    rw [p] <;> decide

private theorem white_step_0011 {c : Int → Bool} {t : Nat} (h : evol c t 0 = false) :
    evol c (t + 1) 1 = (evol c t 1 || evol c t 2) := by
  rw [evol_step_local c t 1, show (1 : Int) - 1 = 0 by decide,
      show (1 : Int) + 1 = 2 by decide, h]
  unfold rule
  cases evol c t 1 <;> cases evol c t 2 <;> rfl

private theorem response_0011_local {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t + 1) 0 = false) (h2 : evol c (t + 2) 0 = true)
    (hit : (evol c t 1 || evol c t 2) = true) :
    evol c (t + 1) 1 = true ∧ evol c (t + 2) 1 = true ∧ evol c (t + 3) 1 = false := by
  have one := (white_step_0011 h0).trans hit
  have two : evol c (t + 2) 1 = true := by
    show evol c (t + 1 + 1) 1 = true
    rw [white_step_0011 h1, one]; rfl
  refine ⟨one, two, ?_⟩
  show evol c (t + 2 + 1) 1 = false
  rw [evol_step_local c (t + 2) 1, show (1 : Int) - 1 = 0 by decide,
      show (1 : Int) + 1 = 2 by decide, h2, two]
  unfold rule
  cases evol c (t + 2) 2 <;> rfl

private theorem persists_0011_local {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t + 1) 0 = false)
    (h2 : evol c (t + 2) 0 = true) (h3 : evol c (t + 3) 0 = true)
    (hit : (evol c t 1 || evol c t 2) = true) :
    (evol c (t + 4) 1 || evol c (t + 4) 2) = true := by
  have off := (response_0011_local h0 h1 h2 hit).2.2
  show (evol c (t + 3 + 1) 1 || evol c (t + 3 + 1) 2) = true
  rw [evol_step_local c (t + 3) 1, evol_step_local c (t + 3) 2,
      show (1 : Int) - 1 = 0 by decide, show (1 : Int) + 1 = 2 by decide,
      show (2 : Int) - 1 = 1 by decide, show (2 : Int) + 1 = 3 by decide, h3, off]
  unfold rule
  cases evol c (t + 3) 2 <;> cases evol c (t + 3) 3 <;> rfl

private theorem earlier_miss_local {c : Int → Bool} {N : Nat}
    (clk : ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4))
    (phase : N % 4 = 0) (miss : (evol c N 1 || evol c N 2) = false) :
    ∀ t, t ≤ N → t % 4 = 0 → (evol c t 1 || evol c t 2) = false := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro t ht ht0
    by_cases eq : t = N
    · subst t; exact miss
    have prev : (N - 4) % 4 = 0 := by omega
    have h0 : evol c (N - 4) 0 = false := by rw [clk (N - 4) (by omega), prev]; decide
    have h1 : evol c (N - 4 + 1) 0 = false := by
      rw [clk (N - 4 + 1) (by omega), show (N - 4 + 1) % 4 = 1 by omega]; decide
    have h2 : evol c (N - 4 + 2) 0 = true := by
      rw [clk (N - 4 + 2) (by omega), show (N - 4 + 2) % 4 = 2 by omega]; decide
    have h3 : evol c (N - 4 + 3) 0 = true := by
      rw [clk (N - 4 + 3) (by omega), show (N - 4 + 3) % 4 = 3 by omega]; decide
    have old : (evol c (N - 4) 1 || evol c (N - 4) 2) = false := by
      cases h : evol c (N - 4) 1 || evol c (N - 4) 2 with
      | false => rfl
      | true =>
        have a := persists_0011_local h0 h1 h2 h3 h
        rw [show N - 4 + 4 = N by omega, miss] at a
        exact Bool.noConfusion a
    exact ih (N - 4) (by omega) (fun j hj => clk j (by omega)) prev old t (by omega) ht0

private theorem backward_0011_local {c : Int → Bool} {N : Nat}
    (clk : ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4))
    (phase : N % 4 = 0) (miss : (evol c N 1 || evol c N 2) = false) :
    ∀ t, t < N → evol c t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  intro t ht
  have left := evol_left_local c t 0
  rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide,
      clk t (by omega), clk (t + 1) (by omega)] at left
  rw [left]
  have prior := earlier_miss_local clk phase miss
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with p | p | p | p
  · have a := prior t (by omega) p
    have off : evol c t 1 = false := by cases h : evol c t 1 <;> simp [h] at a ⊢
    rw [p, show (t + 1) % 4 = 1 by omega, off]; decide
  · have a := prior (t - 1) (by omega) (by omega)
    have z : evol c (t - 1) 0 = false := by
      rw [clk (t - 1) (by omega), show (t - 1) % 4 = 0 by omega]; rfl
    have off := (white_step_0011 z).trans a
    rw [show t - 1 + 1 = t by omega] at off
    rw [p, show (t + 1) % 4 = 2 by omega, off]; decide
  · rw [p, show (t + 1) % 4 = 3 by omega]; cases evol c t 1 <;> rfl
  · rw [p, show (t + 1) % 4 = 0 by omega]; cases evol c t 1 <;> rfl

/-- Logarithmic coupled `0011` OR-gate entry across every left-bounded initial configuration `c`
with leftmost black cell at `-W` observed from age `T ≥ 262,144`. -/
theorem coupled_enters_0011_log {c : Int → Bool} {W T N : Nat}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (phase : N % 4 = 0)
    (late : W + T ≤ N + 14 * T.log2 + 87662)
    (clk : ∀ j, j ≤ N → evol c (T + j) 0 = decide (2 ≤ j % 4)) :
    (evol c (T + N) 1 || evol c (T + N) 2) = true := by
  cases h : evol c (T + N) 1 || evol c (T + N) 2 with
  | true => rfl
  | false =>
    let cT := evol c T
    have clkT : ∀ j, j ≤ N → evol cT j 0 = decide (2 ≤ j % 4) := by
      intro j hj; rw [evol_add_local]; exact clk j hj
    have missT : (evol cT N 1 || evol cT N 2) = false := by
      rw [evol_add_local, evol_add_local]; exact h
    have h0 : ∀ t, t ≤ N → evol cT t 0 = evol ref4 t 0 :=
      fun t ht => (clkT t ht).trans (ref4_center t).symm
    have h1 : ∀ t, t < N → evol cT t (-1) = evol ref4 t (-1) :=
      fun t ht => (backward_0011_local clkT phase missT t ht).trans (ref4_left t).symm
    exact False.elim (ether_collision hleft hblack hT (Nat.le_refl T)
      (q := 7) (wmax := 5) (by decide) (by decide) ref4_per ref4_hit
      (fun d r hrd => by rw [← evol_add_local]; exact west_agree h0 h1 d r hrd) (by omega))

/-- Single-seed coupled `0011` OR-gate entry with `-14⌊log₂ T⌋ - 87,662` settled-edge deficit,
sharpening `Rule30PeriodFourCoupled0011.coupled_enters_0011` (`N ≥ depth0011 T ≥ T + 1`). -/
theorem centre_0011_coupled_log {T N : Nat} (hT : 262144 ≤ T) (phase : N % 4 = 0)
    (late : T ≤ N + 14 * T.log2 + 87662)
    (clk : ∀ j, j ≤ N → cell (T + j) 0 = decide (2 ≤ j % 4)) :
    (cell (T + N) 1 || cell (T + N) 2) = true := by
  have h := coupled_enters_0011_log (c := seed) (W := 0) (T := T) (N := N)
    (fun p hp => by simp [seed, show p ≠ 0 by omega]) (by simp [seed]) hT phase (by omega)
    (fun j hj => by rw [evol_seed]; exact clk j hj)
  rwa [evol_seed, evol_seed] at h

/-- Single-seed `Rule30PeriodFourSkeleton.skeleton_0011` starting at age
`2T - 14⌊log₂ T⌋ - 87,659`, sharpening `Rule30PeriodFourCoupled0011.skeleton_0011_coupled`
(`T + firstBlock T ≥ 2T + 1`). -/
theorem skeleton_0011_coupled_log {T : Nat} (hT : 262144 ≤ T)
    (h : ∀ t, T ≤ t → cell t 0 = K0011.wAt ((t - T) % 4)) :
    ∀ t, 2 * T ≤ t + 14 * T.log2 + 87659 →
      ((t - T) % 4 = 1 → cell t 1 = true) ∧
      ((t - T) % 4 = 2 → cell t 1 = true) ∧
      ((t - T) % 4 = 3 → cell t 1 = false) := by
  intro t ht
  by_cases hle : T ≤ t
  · let n := t - T - (t - T) % 4
    have pn : n % 4 = 0 := by dsimp [n]; omega
    have late : T ≤ n + 14 * T.log2 + 87662 := by dsimp [n]; omega
    have clk : ∀ j, j ≤ n + 3 → cell (T + j) 0 = decide (2 ≤ j % 4) := by
      intro j _
      rw [h (T + j) (by omega), show T + j - T = j by omega,
          wAt_0011 _ (Nat.mod_lt _ (by decide))]
    have hit := centre_0011_coupled_log hT pn late (fun j hj => clk j (by omega))
    rw [← evol_seed, ← evol_seed] at hit
    have c0 : evol seed (T + n) 0 = false := by
      rw [evol_seed, clk n (by omega), pn]; decide
    have c1 : evol seed (T + n + 1) 0 = false := by
      rw [evol_seed, show T + n + 1 = T + (n + 1) by omega, clk (n + 1) (by omega),
          show (n + 1) % 4 = 1 by omega]; decide
    have c2 : evol seed (T + n + 2) 0 = true := by
      rw [evol_seed, show T + n + 2 = T + (n + 2) by omega, clk (n + 2) (by omega),
          show (n + 2) % 4 = 2 by omega]; decide
    obtain ⟨one, two, off⟩ := response_0011_local c0 c1 c2 hit
    rw [evol_seed] at one two off
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rwa [show t = T + n + 1 by dsimp [n]; omega]
    · rwa [show t = T + n + 2 by dsimp [n]; omega]
    · rwa [show t = T + n + 3 by dsimp [n]; omega]
  · omega

/-! #### Period-3 `ether3` (`12 × 3`) universal 4-tick diagonal hits, `011`, and `001` -/

private def eth3Conf (j0 φ0 : Nat) (p : Int) : Bool :=
  ether3 (((p + (j0 : Int)) % 12).toNat) φ0

private theorem evol_eth3Conf (j0 φ0 : Nat) : ∀ (t : Nat) (p : Int),
    evol (eth3Conf j0 φ0) t p = ether3 (((p + (j0 : Int)) % 12).toNat) (φ0 + t)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (eth3Conf j0 φ0) t (p - 1)) (evol (eth3Conf j0 φ0) t p)
      (evol (eth3Conf j0 φ0) t (p + 1)) = ether3 (((p + (j0 : Int)) % 12).toNat) (φ0 + (t + 1))
    rw [evol_eth3Conf j0 φ0 t (p - 1), evol_eth3Conf j0 φ0 t p, evol_eth3Conf j0 φ0 t (p + 1),
        show φ0 + (t + 1) = (φ0 + t) + 1 by omega, ether3_rule]
    congr 1
    · exact ether3_congr (by omega) rfl
    · exact ether3_congr (by omega) rfl

private theorem eth3Conf_per (j0 φ0 : Nat) (p : Int) :
    eth3Conf j0 φ0 (p + 12) = eth3Conf j0 φ0 p := by
  unfold eth3Conf
  exact ether3_congr (by omega) rfl

private theorem ether3_diag_small : ∀ (j : Fin 12) (φ : Fin 3),
    ∃ r : Fin 4, ether3 ((j.val + 12 - r.val) % 12) (φ.val + r.val) = true := by
  decide

private theorem eth3Conf_hit (j0 φ0 : Nat) (p : Int) :
    ∃ r, r ≤ 3 ∧ evol (eth3Conf j0 φ0) r (p - (r : Int)) = true := by
  let j := ((p + (j0 : Int)) % 12).toNat
  obtain ⟨r, hr⟩ := ether3_diag_small ⟨j, by dsimp [j]; omega⟩ ⟨φ0 % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨r.val, by omega, ?_⟩
  rw [evol_eth3Conf, ← hr]
  have hmod : ((p - (r.val : Int) + (j0 : Int)) % 12).toNat % 12 = ((j + 12 - r.val) % 12) % 12 := by
    have hr4 : r.val < 4 := r.isLt
    dsimp [j]; omega
  exact ether3_congr hmod (show (φ0 + r.val) % 3 = (φ0 % 3 + r.val) % 3 by omega)

/-- Logarithmic coupled constant-gate bound under a `011` centre on `[T, T + 3r]` (`T ≥ 262,144`),
sharpening `Rule30PeriodThreeCoupledEntry.finite_west_constant_gate_bound` (`3r ≤ W + T + 4`) by
`14⌊log₂ T⌋ + 87,671`. -/
theorem constant_gate_011_log {c : Int → Bool} {W T r : Nat} {g : Bool}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T)
    (h0 : ∀ j, j ≤ 3 * r → evol c (T + j) 0 = wordAt3 w011 j)
    (hg : ∀ k, k < r → evol c (T + 3 * k) 1 = g) :
    3 * r + 14 * T.log2 + 87667 ≤ W + T := by
  apply Nat.le_of_not_lt
  intro hlt
  let j0 := if g then 2 else 11
  let e := eth3Conf j0 0
  let cT := evol c T
  have he0 (t : Nat) : evol e t 0 = wordAt3 w011 t := by
    rw [evol_eth3Conf]
    cases g
    · have h := aligned3_spec aligned3_011_11 t
      simpa [j0, show ((0 : Int) + 11) % 12 = 11 by decide] using h
    · have h := aligned3_spec aligned3_011_2 t
      simpa [j0, show ((0 : Int) + 2) % 12 = 2 by decide] using h
  have heg (k : Nat) : evol e (3 * k) 1 = g := by
    dsimp [e]
    rw [evol_eth3Conf]
    dsimp [j0]
    cases g
    · exact (ether3_congr (j' := 0) (φ' := 0) (by decide) (by omega)).trans (by decide)
    · exact (ether3_congr (j' := 3) (φ' := 0) (by decide) (by omega)).trans (by decide)
  have eq0 : ∀ t, t ≤ 3 * r → evol cT t 0 = evol e t 0 := by
    intro t ht; rw [evol_add_local, h0 t ht, he0]
  have eq1 : ∀ t, t < 3 * r → evol cT t (-1) = evol e t (-1) := by
    intro t ht
    have lc := evol_left_local cT t 0
    have le := evol_left_local e t 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at lc le
    rw [lc, le, eq0 (t + 1) (by omega), eq0 t (by omega)]
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with hm | hm | hm
    · have ht3 : t = 3 * (t / 3) := by omega
      rw [ht3, evol_add_local, hg (t / 3) (by omega), heg (t / 3)]
    · have hc : evol e t 0 = true := by
        rw [he0]; unfold wordAt3 w011; rw [hm]; rfl
      rw [hc]; cases evol cT t 1 <;> cases evol e t 1 <;> rfl
    · have hc : evol e t 0 = true := by
        rw [he0]; unfold wordAt3 w011; rw [hm]; rfl
      rw [hc]; cases evol cT t 1 <;> cases evol e t 1 <;> rfl
  exact ether_collision hleft hblack hT (Nat.le_refl T)
    (q := 12) (wmax := 3) (by decide) (by decide) (eth3Conf_per j0 0) (eth3Conf_hit j0 0)
    (fun d u hud => by rw [← evol_add_local]; exact west_agree eq0 eq1 d u hud) (by omega)

private theorem slide_ether3 {c : Int → Bool} {j0 t : Nat}
    (center : ∀ u, u < 14 → evol c (t + u) 0 = ether3 j0 (t + u))
    (start : ∀ p : Nat, 1 ≤ p → p ≤ 14 → evol c t (p : Int) = ether3 (j0 + p) t) :
    ∀ u, u < 14 → evol c (t + u) 1 = ether3 (j0 + 1) (t + u) := by
  have step_band : ∀ v, v < 14 → ∀ p : Nat, 1 ≤ p → p ≤ 14 - v →
      evol c (t + v) (p : Int) = ether3 (j0 + p) (t + v) := by
    intro v
    induction v with
    | zero => intro _ p hp1 hp2; simpa using start p hp1 hp2
    | succ v ih =>
      intro hv p hp1 hp2
      rw [show t + (v + 1) = (t + v) + 1 by omega, evol_step_local, ether3_rule]
      have hl : evol c (t + v) ((p : Int) - 1) = ether3 (j0 + p + 11) (t + v) := by
        by_cases hp0 : p = 1
        · subst p
          rw [show ((1 : Nat) : Int) - 1 = 0 by decide, center v (by omega)]
          exact ether3_congr (by omega) rfl
        · have e := ih (by omega) (p - 1) (by omega) (by omega)
          rw [show ((p - 1 : Nat) : Int) = (p : Int) - 1 by omega] at e
          exact e.trans (ether3_congr (by omega) rfl)
      have hc := ih (by omega) p hp1 (by omega)
      have hr := ih (by omega) (p + 1) (by omega) (by omega)
      rw [show ((p + 1 : Nat) : Int) = (p : Int) + 1 by omega] at hr
      rw [hl, hc, hr, show j0 + (p + 1) = j0 + p + 1 by omega]
  intro u hu
  exact step_band u hu 1 (by decide) (by omega)

/-- Logarithmic barrier against the 14-cell outside ether match under a `001` centre on
`[T, T + N)` (`T ≥ 262,144`, `N = 49 + 3q`), providing the west-clock collision step for
`trap001` entry once `W + T ≤ N + 14⌊log₂ T⌋ + 87,606`. -/
theorem outside_001_log {c : Int → Bool} {W T N q : Nat} {g : Bool}
    (hleft : ∀ p, p < -(W : Int) → c p = false) (hblack : c (-(W : Int)) = true)
    (hT : 262144 ≤ T) (hn : N = 49 + 3 * q)
    (late : W + T ≤ N + 14 * T.log2 + 87606)
    (clock : ∀ j, j < N → evol c (T + j) 0 = wordAt3 w001 j) :
    ¬ ∀ i, i ≤ q → ∀ p : Nat, 1 ≤ p → p ≤ 14 →
        evol c (T + 25 + 3 * i) (p : Int) = ether3 ((if g then 1 else 0) + p) 1 := by
  intro outside
  let j0 := if g then 1 else 0
  have hal : aligned3 w001 j0 0 = true := by dsimp [j0]; cases g <;> decide
  let cT := evol c T
  have mid (t : Nat) (ht : t < N) : evol cT t 0 = ether3 j0 t := by
    rw [evol_add_local, clock t ht]
    simpa using (aligned3_spec hal t).symm
  have east (u : Nat) (hu : u < N - 35) : evol cT (25 + u) 1 = ether3 (j0 + 1) (25 + u) := by
    let i := min (u / 3) q
    have hi_le : i ≤ q := Nat.min_le_right _ _
    have hi_bd : 3 * i ≤ u ∧ u < 3 * i + 14 := by dsimp [i]; omega
    have start : ∀ p : Nat, 1 ≤ p → p ≤ 14 →
        evol cT (25 + 3 * i) (p : Int) = ether3 (j0 + p) (25 + 3 * i) := by
      intro p hp1 hp2
      rw [evol_add_local, show T + (25 + 3 * i) = T + 25 + 3 * i by omega,
          outside i hi_le p hp1 hp2]
      exact ether3_congr rfl (by omega)
    have h := slide_ether3 (c := cT) (j0 := j0) (t := 25 + 3 * i)
      (fun v hv => mid (25 + 3 * i + v) (by omega)) start (u - 3 * i) (by omega)
    simpa [show 25 + 3 * i + (u - 3 * i) = 25 + u by omega] using h
  let a := evol c (T + 25)
  let e := eth3Conf j0 1
  have eq0 : ∀ t, t ≤ N - 35 → evol a t 0 = evol e t 0 := by
    intro t ht
    rw [evol_add_local, show T + 25 + t = T + (25 + t) by omega, ← evol_add_local,
        mid (25 + t) (by omega), evol_eth3Conf]
    exact ether3_congr (by dsimp [j0]; cases g <;> decide) (by omega)
  have eqe : ∀ t, t < N - 35 → evol a t 1 = evol e t 1 := by
    intro t ht
    rw [evol_add_local, show T + 25 + t = T + (25 + t) by omega, ← evol_add_local,
        east t ht, evol_eth3Conf]
    exact ether3_congr (by dsimp [j0]; cases g <;> decide) (by omega)
  have eq1 : ∀ t, t < N - 35 → evol a t (-1) = evol e t (-1) := by
    intro t ht
    have la := evol_left_local a t 0
    have le := evol_left_local e t 0
    rw [show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide] at la le
    rw [la, le, eq0 (t + 1) (by omega), eq0 t (by omega), eqe t ht]
  exact ether_collision hleft hblack hT (by omega : T ≤ T + 25)
    (q := 12) (wmax := 3) (by decide) (by decide) (eth3Conf_per j0 1) (eth3Conf_hit j0 1)
    (fun d r hrd => by
      rw [show T + 25 + r = (T + 25) + r by omega, ← evol_add_local]
      exact west_agree eq0 eq1 d r hrd) (by omega)
end

/-! ### General driven masked periodic windows at slope `14⌊log₂ a⌋` -/

section
open Rule30Jen Rule30AgedLeftDiagonals Rule30LeftReset
open Rule30DrivenWindow.Carpet (History West Window periodic_carpet)
open Rule30DrivenLogWindow (LeftmostAt)

private theorem recover_west_local {h : History} (west : West h)
    (t : Nat) (i : Int) (hi : i ≤ 0) :
    h t (i - 1) = xor (h (t + 1) i) (h t i || h t (i + 1)) := by
  rw [west t i hi]
  cases h t (i - 1) <;> cases h t i <;> cases h t (i + 1) <;> rfl

private theorem shift_pair_local {h : History} (west : West h) {a b p : Nat}
    (centre : Window h 0 a b p) (east : Window h 1 a b p) (d : Nat) :
    Window h (-(d : Int)) a (b - d) p ∧ Window h (1 - (d : Int)) a (b - d) p := by
  induction d with
  | zero => simpa using And.intro centre east
  | succ d ih =>
    let i : Int := -(d : Int)
    have right : i + 1 = 1 - (d : Int) := by dsimp [i]; omega
    have here : i ≤ 0 := by dsimp [i]; omega
    constructor
    · intro t ht ht'
      rw [show (-((d + 1 : Nat) : Int)) = i - 1 by dsimp [i]; omega,
          recover_west_local west (t + p) i here, recover_west_local west t i here,
          show t + p + 1 = (t + 1) + p by omega, ih.1 (t + 1) (by omega) (by omega),
          ih.1 t ht (by omega), right, ih.2 t ht (by omega)]
    · intro t ht ht'
      rw [show 1 - ((d + 1 : Nat) : Int) = -(d : Int) by omega]
      exact ih.1 t ht (by omega)

private theorem shift_to_edge_local {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d : Int))) {p a b : Nat} (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1)) :
    ∃ f : History, West f ∧ (∀ i ≤ (0 : Int), f 0 i = decide (i = 0)) ∧
      Window f 1 a (b - d) p ∧ Window f 0 a (b - d) p := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i; simp [g, west t 0 (by decide), rule]
    · have hr : i + 1 ≤ 0 := by omega
      have hl : i - 1 ≤ 0 := by omega
      simpa [g, hi, hl, hr] using west t i hi
  obtain ⟨c, e⟩ := shift_pair_local gw (by simpa [g, Window] using centre)
    (by simpa [g, Window] using mask) d
  let f : History := fun t i => g t (i - d)
  have fw : West f := by
    intro t i hi
    simpa only [f, show i - 1 - d = i - d - 1 by omega, show i + 1 - d = i - d + 1 by omega] using
      gw t (i - d) (by omega)
  have fs (i : Int) (hi : i ≤ 0) : f 0 i = decide (i = 0) := by
    dsimp [f, g]
    simp only [ite_eq_left (show i - d ≤ 0 by omega)]
    by_cases eq : i = 0
    · simpa [eq] using edge.1
    · simpa [eq] using edge.2 (i - d) (by omega)
  exact ⟨f, fw, fs, by simpa only [f, Window] using e, by simpa [f, Window] using c⟩

private def mov (f : History) (t : Nat) (i : Int) : Bool := f t (i - t)

private theorem mov_step {f : History} (fw : West f) (t : Nat) (i : Int) (hi : i ≤ (t : Int) + 1) :
    mov f (t + 1) i = rule (mov f t (i - 2)) (mov f t (i - 1)) (mov f t i) := by
  unfold mov
  rw [fw t (i - (t + 1 : Nat)) (by omega)]
  congr 1 <;> congr 1 <;> omega

private theorem mov_dark {f : History} (fw : West f) (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (t : Nat) : ∀ i : Int, i < 0 → mov f t i = false := by
  induction t with
  | zero => intro i hi; simpa [mov, show i ≠ 0 by omega] using fs i (by omega)
  | succ t ih =>
    intro i hi
    rw [mov_step fw t i (by omega), ih _ (by omega), ih _ (by omega), ih i hi]
    rfl

private theorem mov_edge {f : History} (fw : West f) (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (t : Nat) : mov f t 0 = true := by
  induction t with
  | zero => simpa [mov] using fs 0 (by omega)
  | succ t ih =>
    rw [mov_step fw t 0 (by omega), show (0 : Int) - 2 = -2 by decide,
        show (0 : Int) - 1 = -1 by decide, mov_dark fw fs t (-2) (by decide),
        mov_dark fw fs t (-1) (by decide), ih]
    rfl

/-- Time-shifted extension of a driven west `f` to an unrestricted `Recurrence` agreeing with
`mov f (S + t)` on all wheels `u ≤ S + 1`. -/
private def extDiag (f : History) (S : Nat) : Nat → Nat → Bool
  | 0, t => mov f (S + t) 0
  | 1, t => mov f (S + t) 1
  | u + 2, 0 => if u + 2 ≤ S + 1 then mov f S ((u + 2 : Nat) : Int) else false
  | u + 2, t + 1 =>
    if u + 2 ≤ S + 1 then mov f (S + (t + 1)) ((u + 2 : Nat) : Int)
    else rule (extDiag f S u t) (extDiag f S (u + 1) t) (extDiag f S (u + 2) t)

private theorem extDiag_eq (f : History) (S u t : Nat) (hu : u ≤ S + 1) :
    extDiag f S u t = mov f (S + t) (u : Int) := by
  match u, t with
  | 0, _ => simp [extDiag]
  | 1, _ => simp [extDiag]
  | _ + 2, 0 => simp [extDiag, hu]
  | _ + 2, _ + 1 => simp [extDiag, hu]

private theorem extDiag_recurrence {f : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0)) (S : Nat) :
    Recurrence (extDiag f S) ∧ extDiag f S 0 0 = true := by
  refine ⟨⟨?_, ?_, ?_⟩, by simpa [extDiag] using mov_edge fw fs S⟩
  · intro t
    simp only [extDiag, mov_edge fw fs]
  · intro t
    simp only [extDiag]
    rw [show S + (t + 1) = (S + t) + 1 by omega, mov_step fw (S + t) 1 (by omega),
        show (1 : Int) - 2 = -1 by decide, show (1 : Int) - 1 = 0 by decide,
        mov_dark fw fs (S + t) (-1) (by decide)]
    unfold rule
    cases mov f (S + t) 0 <;> cases mov f (S + t) 1 <;> rfl
  · intro u t
    by_cases hle : u + 2 ≤ S + 1
    · rw [extDiag_eq f S (u + 2) (t + 1) hle, extDiag_eq f S u t (by omega),
          extDiag_eq f S (u + 1) t (by omega), extDiag_eq f S (u + 2) t hle,
          show S + (t + 1) = (S + t) + 1 by omega,
          mov_step fw (S + t) ((u + 2 : Nat) : Int) (by omega),
          show ((u + 2 : Nat) : Int) - 2 = (u : Int) by omega,
          show ((u + 2 : Nat) : Int) - 1 = ((u + 1 : Nat) : Int) by omega]
      rfl
    · simp [extDiag, hle]
      rfl

private theorem copy_forward_mov {f y : History} (fw : West f)
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    (A k : Nat) (l r : Int) (hr : r ≤ (A : Int) + 1)
    (obs : ∀ i, l ≤ i → i ≤ r → mov f A i = y A i) :
    ∀ i, l + 2 * (k : Int) ≤ i → i ≤ r → mov f (A + k) i = y (A + k) i := by
  induction k with
  | zero => simpa using obs
  | succ k ih =>
    intro i lo hi
    rw [show A + (k + 1) = (A + k) + 1 by omega, mov_step fw (A + k) i (by omega), hy (A + k) i,
        ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega), ih i (by omega) hi]

private theorem tail_from_period_local {g1 g2 : Nat → Bool} {A L : Nat} (hL : 0 < L)
    (p1 : ∀ t, A ≤ t → g1 (t + L) = g1 t) (p2 : ∀ t, A ≤ t → g2 (t + L) = g2 t)
    (first : ∀ k, k < L → g1 (A + k) = g2 (A + k)) : ∀ t, A ≤ t → g1 t = g2 t := by
  suffices h : ∀ k, g1 (A + k) = g2 (A + k) from fun t ht => by
    simpa [Nat.add_sub_cancel' ht] using h (t - A)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k < L
    · exact first k small
    · have e := ih (k - L) (by omega)
      have e1 := p1 (A + (k - L)) (by omega)
      have e2 := p2 (A + (k - L)) (by omega)
      rw [show A + (k - L) + L = A + k by omega] at e1 e2
      exact e1.trans (e.trans e2.symm)

private theorem no_adjacent_mov {f y : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    {q A j : Nat} (hq : 0 < q) (sp : ∀ t i, y t (i + q) = y t i) (room : j ≤ A)
    (m0 : ∀ t, A ≤ t → mov f t (j : Int) = y t (j : Int))
    (m1 : ∀ t, A ≤ t → mov f t ((j : Int) + 1) = y t ((j : Int) + 1)) : False := by
  have west (s t : Nat) (ht : A ≤ t) :
      mov f t ((j : Int) - s) = y t ((j : Int) - s) ∧
      mov f t ((j : Int) - s + 1) = y t ((j : Int) - s + 1) := by
    induction s generalizing t with
    | zero => simpa using And.intro (m0 t ht) (m1 t ht)
    | succ s ih =>
      have later := (ih (t + 1) (by omega)).2
      rw [mov_step fw t ((j : Int) - s + 1) (by omega), hy t ((j : Int) - s + 1)] at later
      have old := ih t ht
      rw [show (j : Int) - s + 1 - 1 = (j : Int) - s by omega, old.1, old.2] at later
      have bit := Bool.xor_left_inj.mp later
      simpa only [show (j : Int) - (s + 1 : Nat) = (j : Int) - s + 1 - 2 by omega,
        show (j : Int) - s + 1 - 2 + 1 = (j : Int) - s by omega] using And.intro bit old.1
  have edge := (west j A (Nat.le_refl _)).1
  have dark := (west (j + q) A (Nat.le_refl _)).1
  rw [show (j : Int) - j = 0 by omega, mov_edge fw fs A] at edge
  rw [show (j : Int) - (j + q : Nat) = -(q : Int) by omega, mov_dark fw fs A _ (by omega)] at dark
  have e := sp A (-(q : Int))
  rw [show -(q : Int) + q = 0 by omega, ← edge, ← dark] at e
  exact Bool.noConfusion e

private def evolveRow (u : Int → Bool) : History
  | 0 => u
  | n + 1 => fun i => rule (evolveRow u n (i - 2)) (evolveRow u n (i - 1)) (evolveRow u n i)

private theorem continuation_mov {f : History} (fw : West f) (t m : Nat) (i : Int)
    (hi : i ≤ (t : Int) + 1) : evolveRow (mov f t) m i = mov f (t + m) i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    change rule _ _ _ = mov f (t + m + 1) i
    rw [mov_step fw (t + m) i (by omega), ih _ (by omega), ih _ (by omega), ih i hi]

private theorem driven_wire_mov {f y : History} (fw : West f)
    (fs : ∀ i ≤ (0 : Int), f 0 i = decide (i = 0))
    (hy : ∀ t i, y (t + 1) i = rule (y t (i - 2)) (y t (i - 1)) (y t i))
    {q P : Nat} (hq : 0 < q) (hP : 0 < P)
    (sp : ∀ t i, y t (i + q) = y t i) (tm : ∀ t i, y (t + P) i = y t i)
    (t n w : Nat) {K H : Int}
    (black : ∀ u, t ≤ u → mov f u ((w : Int) + 2) = true)
    (near : K + 2 * (P : Int) ≤ w) (far : (w : Int) + 3 + 4 * (q : Int) * (n : Int) ≤ H)
    (clip : H ≤ (t : Int))
    (out : ∀ i, K ≤ i → i ≤ H → mov f (t + n) i = y (t + n) i) :
    2 * (n : Int) - (q : Int) < K := by
  let X := evolveRow (mov f t)
  let Z := fun (m : Nat) => y (t + m)
  have sx (m : Nat) : Rule30ReusableWire.Step (X m) (X (m + 1)) := by
    intro i
    simp only [X, evolveRow, show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
  have sy (m : Nat) : Rule30ReusableWire.Step (Z m) (Z (m + 1)) := by
    intro i
    simp only [Z, Nat.add_succ, hy (t + m) (i + 2),
      show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
  have nonneg := Int.mul_nonneg (show 0 ≤ 4 * (q : Int) by omega) (show 0 ≤ (n : Int) by omega)
  have out' : Rule30ReusableWire.Agree (X n) (Z n) K H :=
    fun i lo hi => (continuation_mov fw t n i (by omega)).trans (out i lo hi)
  have cone (k : Nat) := copy_forward_mov fw hy (t + n) k K H (by omega) out
  have common (m : Nat) (hm : m < n) : X m ((w : Int) + 2) = true ∧ Z m ((w : Int) + 2) = true := by
    refine ⟨(continuation_mov fw t m _ (by omega)).trans (black _ (by omega)), ?_⟩
    let k := (m + P - n % P) % P
    have hk : k < P := Nat.mod_lt _ hP
    have modEq : (n + k) % P = m % P := by
      dsimp [k]
      rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod,
          show n % P + (m + P - n % P) = m + P by have := Nat.mod_lt n hP; omega]
      simp
    have phase (v : Nat) : Z v ((w : Int) + 2) = Z (v % P) ((w : Int) + 2) := by
      have h := periodic_iter (f := fun a => Z a ((w : Int) + 2)) (s := 0) (L := P)
        (fun a _ => by simpa [Z, Nat.add_assoc] using tm (t + a) ((w : Int) + 2))
        (v / P) (v % P) (by omega)
      rwa [Nat.mul_comm (v / P) P, Nat.mod_add_div] at h
    have e := cone k ((w : Int) + 2) (by omega) (by omega)
    rw [phase m, ← modEq, ← phase (n + k)]
    simpa [Z, Nat.add_assoc] using e.symm.trans (black (t + n + k) (by omega))
  have backwards := Rule30ReusableWire.iterate_one_anchor sx sy hq (fun m => sp (t + m))
    (A := K - 2 * (n : Int)) (B := H - 4 * (q : Int) * (n : Int)) (j := (w : Int)) n
    (by omega) (by omega) common (by simpa using out')
  apply Classical.byContradiction
  intro bad
  have ha := backwards (-(q : Int)) (by omega) (by omega)
  have hb := backwards 0 (by omega) (by omega)
  change mov f t (-(q : Int)) = y (t + 0) (-(q : Int)) at ha
  change mov f t 0 = y (t + 0) 0 at hb
  rw [mov_dark fw fs t _ (by omega)] at ha
  rw [mov_edge fw fs t] at hb
  have e := sp (t + 0) (-(q : Int))
  rw [show -(q : Int) + q = 0 by omega, ← ha, ← hb] at e
  exact Bool.noConfusion e

private def wireCap (p a : Nat) : Nat :=
  let C := 2 * p + p.log2 + 18
  let k := depth ((a.log2 - C) / 2)
  let Q := 2 ^ (2 * p)
  if 2 * (p * Q) ≤ k + Q then (k + Q) / 2 else 0

private def wireRight (p a : Nat) : Nat :=
  let C := 2 * p + p.log2 + 18
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  let J := k + 2 * U * B + 2
  if 2 * U ≤ k + Q then J + 3 + 4 * Q * ((k + Q) / 2) else J + 1

private theorem wire_budget {p a : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) :
    let C := 2 * p + p.log2 + 18
    let n := (a.log2 - C) / 2
    let B := 2 ^ (4 + n)
    let k := depth n
    let Q := 2 ^ (2 * p)
    let U := p * Q
    let J := k + 2 * U * B + 2
    (J + 2) + onset B + (2 * U * B + 6) * B + wireCap p a ≤ a ∧
    wireRight p a + wireCap p a + Q ≤ a ∧
    14 * a.log2 + 87812 ≤ k + 14 * C := by
  let C := 2 * p + p.log2 + 18
  have ha0 : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large)
  have hC : C ≤ a.log2 := (Nat.le_log2 ha0).2 large
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  have fit : C + 2 * n ≤ a.log2 := by dsimp [n]; omega
  have hpow : 2 ^ (C + 2 * n) ≤ a := (Nat.le_log2 ha0).1 fit
  have hp_lt : p < 2 * 2 ^ p.log2 := by
    have := Nat.lt_log2_self (n := p)
    rw [Nat.pow_succ, Nat.mul_comm] at this
    exact this
  have hB16 : 16 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 4 + n)
  have hQ4 : 4 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * p)
  have ns : n ≤ B := by
    have := Nat.lt_two_pow_self (n := 4 + n)
    dsimp [B]; omega
  have hdecomp : 2 ^ (C + 2 * n) = 1024 * 2 ^ p.log2 * Q * (B * B) := by
    dsimp [C, Q, B]
    rw [show 2 * p + p.log2 + 18 + 2 * n = (10 + p.log2 + 2 * p) + ((4 + n) + (4 + n)) by omega,
        Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add,
        show (2 : Nat) ^ 10 = 1024 by rfl]
  have hUBB : 512 * (U * (B * B)) ≤ a := by
    have h1 : 512 * p ≤ 1024 * 2 ^ p.log2 := by omega
    have h2 : (512 * p) * Q * (B * B) ≤ (1024 * 2 ^ p.log2) * Q * (B * B) :=
      Nat.mul_le_mul_right (B * B) (Nat.mul_le_mul_right Q h1)
    have h3 : 512 * (U * (B * B)) = (512 * p) * Q * (B * B) := by dsimp [U]; ac_rfl
    rw [h3]
    exact Nat.le_trans h2 (hdecomp ▸ hpow)
  have hU4 : 4 ≤ U := by
    have := Nat.mul_le_mul hp hQ4
    dsimp [U]; omega
  have hBB_ge : 256 ≤ B * B := Nat.mul_le_mul hB16 hB16
  have hBB_16B : 16 * B ≤ B * B := Nat.mul_le_mul_right B hB16
  have hUB_16 : 16 * (U * B) ≤ U * (B * B) := by
    calc 16 * (U * B) = U * (16 * B) := by ac_rfl
      _ ≤ U * (B * B) := Nat.mul_le_mul_left U hBB_16B
  have hUB_4B : 4 * (B * B) ≤ U * (B * B) := Nat.mul_le_mul_right (B * B) hU4
  have hUB_Q : Q * (B * B) ≤ U * (B * B) := by
    have : Q ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_left Q hp
    exact Nat.mul_le_mul_right (B * B) this
  have hQBB_256 : 256 * Q ≤ Q * (B * B) := by
    calc 256 * Q = Q * 256 := Nat.mul_comm _ _
      _ ≤ Q * (B * B) := Nat.mul_le_mul_left Q hBB_ge
  have hk_bound : k ≤ 87866 + 28 * B := by dsimp [k, depth]; omega
  have hcap_le : wireCap p a ≤ k + Q := by
    unfold wireCap
    change (if 2 * U ≤ k + Q then (k + Q) / 2 else 0) ≤ k + Q
    split <;> omega
  have hmul_expand : (2 * U * B + 6) * B = 2 * (U * (B * B)) + 6 * B := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have hUB_assoc : 2 * U * B = 2 * (U * B) := by ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · show (k + 2 * U * B + 2 + 2) + (176679 + 56 * B) + (2 * U * B + 6) * B + wireCap p a ≤ a
    rw [hmul_expand, hUB_assoc]
    omega
  · unfold wireRight wireCap
    dsimp only
    change (if 2 * U ≤ k + Q then (k + 2 * U * B + 2) + 3 + 4 * Q * ((k + Q) / 2) else (k + 2 * U * B + 2) + 1) +
      (if 2 * U ≤ k + Q then (k + Q) / 2 else 0) + Q ≤ a
    by_cases hsmall : 2 * U ≤ k + Q
    · rw [ite_eq_left hsmall, ite_eq_left hsmall, hUB_assoc]
      have htight : 4 * Q * ((k + Q) / 2) ≤ 2 * (Q * k) + 2 * (Q * Q) := by
        have hdiv : 2 * ((k + Q) / 2) ≤ k + Q := Nat.mul_div_le (k + Q) 2
        have hm := Nat.mul_le_mul_left (2 * Q) hdiv
        calc 4 * Q * ((k + Q) / 2) = 2 * 2 * Q * ((k + Q) / 2) := by rfl
          _ = (2 * Q) * (2 * ((k + Q) / 2)) := by ac_rfl
          _ ≤ (2 * Q) * (k + Q) := hm
          _ = 2 * (Q * k) + 2 * (Q * Q) := by rw [Nat.mul_add]; ac_rfl
      have hQk_exp : Q * k ≤ 87866 * Q + 28 * (Q * B) := by
        have hm := Nat.mul_le_mul_left Q hk_bound
        calc Q * k ≤ Q * (87866 + 28 * B) := hm
          _ = 87866 * Q + 28 * (Q * B) := by rw [Nat.mul_add]; ac_rfl
      have hQB_16 : 16 * (Q * B) ≤ Q * (B * B) := by
        calc 16 * (Q * B) = Q * (16 * B) := by ac_rfl
          _ ≤ Q * (B * B) := Nat.mul_le_mul_left Q hBB_16B
      by_cases hp1 : p = 1
      · have hQ_val : Q = 4 := by dsimp [Q]; rw [hp1]
        have hU_val : U = 4 := by dsimp [U]; rw [hp1, hQ_val]
        have hlog1 : p.log2 = 0 := by rw [hp1]; decide
        have h4096 : 4096 * (B * B) ≤ a := by
          have hd := hdecomp
          rw [hlog1, hQ_val] at hd
          have : 1024 * 2 ^ 0 * 4 * (B * B) = 4096 * (B * B) := by
            show 4096 * (B * B) = 4096 * (B * B); rfl
          rw [hd, this] at hpow
          exact hpow
        have hQk_val : Q * k = 4 * k := by rw [hQ_val]
        have hQQ_val : Q * Q = 16 := by rw [hQ_val]
        have hUB_val : U * B = 4 * B := by rw [hU_val]
        omega
      · have hplog : 1 ≤ p.log2 := (Nat.le_log2 (by omega)).2 (by omega : 2 ^ 1 ≤ p)
        have hpow_log : 2 ≤ 2 ^ p.log2 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hplog
          simpa using this
        have hQBB_big : 2048 * (Q * (B * B)) ≤ a := by
          have h1 : 2048 ≤ 1024 * 2 ^ p.log2 := by omega
          have h2 : 2048 * Q * (B * B) ≤ (1024 * 2 ^ p.log2) * Q * (B * B) :=
            Nat.mul_le_mul_right (B * B) (Nat.mul_le_mul_right Q h1)
          have h3 : 2048 * (Q * (B * B)) = 2048 * Q * (B * B) := by ac_rfl
          rw [h3]
          exact Nat.le_trans h2 (hdecomp ▸ hpow)
        have hQk_le : Q ≤ k := by
          have : 4 * Q ≤ 2 * U := by
            dsimp [U]
            have := Nat.mul_le_mul_right Q (show 4 ≤ 2 * p by omega)
            calc 4 * Q = (4) * Q := rfl
              _ ≤ (2 * p) * Q := this
              _ = 2 * (p * Q) := by ac_rfl
          omega
        have hQQ_le : Q * Q ≤ Q * k := Nat.mul_le_mul_left Q hQk_le
        omega
    · rw [ite_eq_right hsmall, ite_eq_right hsmall, hUB_assoc]
      omega
  · show 14 * a.log2 + 87812 ≤ depth n + 14 * C
    dsimp [depth, n]
    omega

/-- Logarithmic deficit at slope `14⌊log₂ a⌋` for an arbitrary black left edge in a Rule 30 west
and arbitrary dynamics east of the interface, upgrading
`Rule30DrivenLogWindow.leftmost_masked_margin_log_three` from `3⌊log₂ a⌋` (and onset `2^(O(p 4^p))`)
to `14⌊log₂ a⌋` from `a ≥ 2^(2p + ⌊log₂ p⌋ + 18)`. -/
theorem leftmost_masked_margin_log_fourteen {h : History} (west : West h) {d : Nat}
    (edge : LeftmostAt h 0 (-(d : Int))) {p a b : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) (centre : Window h 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (h (t + p) 0 || h (t + p) 1) = (h t 0 || h t 1)) :
    b + 14 * a.log2 + 87810 ≤ 2 * a + 14 * (2 * p + p.log2 + 18) + 2 * p * 4 ^ p + d := by
  obtain ⟨f, fw, fs, fe, fc⟩ := shift_to_edge_local west edge centre mask
  let C := 2 * p + p.log2 + 18
  let n := (a.log2 - C) / 2
  let B := 2 ^ (4 + n)
  let k := depth n
  let Q := 2 ^ (2 * p)
  let U := p * Q
  have hQeq : 4 ^ p = Q := by
    dsimp [Q]
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  rw [hQeq, Nat.mul_assoc 2 p Q]
  obtain ⟨htime, hspace, hk_log⟩ := wire_budget hp large
  let J := k + 2 * U * B + 2
  let S := J + 2
  let m_max := wireCap p a
  let H := wireRight p a
  change S + onset B + (2 * U * B + 6) * B + m_max ≤ a at htime
  change H + m_max + Q ≤ a at hspace
  change 14 * a.log2 + 87812 ≤ k + 14 * C at hk_log
  have hSJ : S = k + 2 * U * B + 4 ∧ J = k + 2 * U * B + 2 := ⟨rfl, rfl⟩
  have hH_ge : J + 1 ≤ H := by
    dsimp [H]; unfold wireRight; dsimp only
    change J + 1 ≤ if 2 * U ≤ k + Q then J + 3 + 4 * Q * ((k + Q) / 2) else J + 1
    split <;> omega
  suffices hmain : b - d + k ≤ 2 * a + 2 * U + 2 by omega
  apply Nat.le_of_not_lt
  intro hnear
  obtain ⟨q, hq, qsize, y, hy, sp, tm, agree⟩ := periodic_carpet fw hp fe fc
  change q ≤ Q at qsize
  have leU : p * q ≤ U := Nat.mul_le_mul_left p qsize
  obtain ⟨extLaw, extRoot⟩ := extDiag_recurrence fw fs S
  have basePref : Prefix (extDiag f S) k (onset B) B := boundary extLaw extRoot n
  rcases prefix_or_anchor extLaw extRoot (by dsimp [k, depth]; omega) (Nat.two_pow_pos _)
      basePref (2 * U * B + 3) with prefJ | ⟨w, hw_lo, hw_hi, _, hw_black⟩
  · -- Sparse branch: wheels `J` and `J + 1` both cycle with period `B` by age `a`.
    let L := (p * q) * B
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hp hq) (Nat.two_pow_pos _)
    have hstep_le : (2 * U * B + 3) * B ≤ (2 * U * B + 6) * B :=
      Nat.mul_le_mul_right B (by omega)
    have same (j : Nat) (hj1 : J ≤ j) (hj2 : j ≤ J + 1) :
        ∀ t, a ≤ t → mov f t (j : Int) = y t (j : Int) := by
      have fper : ∀ t, a ≤ t → mov f (t + L) (j : Int) = mov f t (j : Int) := by
        intro t ht
        have perB : PeriodFrom (extDiag f S j) (onset B + (2 * U * B + 3) * B) B :=
          prefJ j (by omega)
        have hmul := period_mul perB (p * q) (t - S) (by omega)
        rw [extDiag_eq f S j _ (by omega),
            extDiag_eq f S j (t - S) (by omega),
            show S + (t - S + (p * q) * B) = t + L by dsimp [L]; omega,
            show S + (t - S) = t by omega] at hmul
        exact hmul
      have yper : ∀ t, a ≤ t → y (t + L) (j : Int) = y t (j : Int) := by
        intro t _
        have hmul := periodic_iter (f := fun u => y u (j : Int)) (s := 0) (L := p * q)
          (fun u _ => tm u (j : Int)) B t (Nat.zero_le _)
        rwa [show B * (p * q) = L by dsimp [L]; rw [Nat.mul_comm]] at hmul
      apply tail_from_period_local hL fper yper
      intro r hr
      have hLB : L ≤ U * B := Nat.mul_le_mul_right B leU
      have hr_ub : r < U * B := Nat.lt_of_lt_of_le hr hLB
      have h2ub : 2 * U * B = 2 * (U * B) := by ac_rfl
      have obs : ∀ i : Int, (k : Int) ≤ i → i ≤ ((J + 1 : Nat) : Int) → mov f a i = y a i := by
        intro i lo hi
        exact agree i (by omega) (by omega)
      exact copy_forward_mov fw hy a r (k : Int) ((J + 1 : Nat) : Int)
        (by omega) obs (j : Int)
        (by omega) (by omega)
    exact no_adjacent_mov fw fs hy hq sp (by omega)
      (same J (Nat.le_refl _) (by omega))
      (by simpa using same (J + 1) (by omega) (Nat.le_refl _))
  · -- Dense / anchor branch: wheel `w ∈ [k, J]` gives a permanently black wire at `w + 2`.
    by_cases hbigk : 2 * U ≤ k + Q
    · have hcap_eq : m_max = (k + Q) / 2 := by
        dsimp [m_max]; unfold wireCap; dsimp only
        exact ite_eq_left hbigk
      have hH_eq : H = J + 3 + 4 * Q * m_max := by
        dsimp [H]; unfold wireRight; dsimp only
        rw [hcap_eq]
        exact ite_eq_left hbigk
      have hsmall_case : 2 * U ≤ k + q ∨ k + q < 2 * U := by omega
      rcases hsmall_case with hkq | hkq_lt
      · let m_steps := (k + q - 2 * U) / 2
        have hm_le : m_steps ≤ m_max := by rw [hcap_eq]; dsimp [m_steps]; omega
        let K : Int := 2 * (m_steps : Int) - (q : Int)
        have hblack_mov : ∀ u, a - m_steps ≤ u → mov f u ((w : Int) + 2) = true := by
          intro u hu
          have hmul : (w - k + 4) * B ≤ (2 * U * B + 6) * B :=
            Nat.mul_le_mul_right B (by omega)
          have hwait : onset B + (w - k + 4) * B ≤ u - S := by omega
          have hb_ext := hw_black (u - S) (by dsimp [B] at hwait; exact hwait)
          rw [extDiag_eq f S (w + 2) (u - S) (by omega),
              show S + (u - S) = u by omega] at hb_ext
          exact hb_ext
        have hmul_far : 4 * q * m_steps ≤ 4 * Q * m_max :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 qsize) hm_le
        have hwire := driven_wire_mov fw fs hy hq (Nat.mul_pos hp hq) sp tm
          (a - m_steps) m_steps w (K := K) (H := (H : Int)) hblack_mov
          (by dsimp [K, m_steps]; omega)
          (by rw [← show ((4 * q * m_steps : Nat) : Int) = 4 * (q : Int) * (m_steps : Int) by simp, hH_eq]; omega)
          (by omega)
          (fun i lo hi => by
            rw [Nat.sub_add_cancel (by omega : m_steps ≤ a)]
            exact agree i (by dsimp [K, m_steps] at lo; omega) (by omega))
        dsimp [K] at hwire
        omega
      · have at_neg := agree (-(q : Int)) (by omega) (by omega)
        have at_zero := agree 0 (by omega) (by omega)
        change mov f a (-(q : Int)) = y a (-(q : Int)) at at_neg
        change mov f a 0 = y a 0 at at_zero
        rw [mov_dark fw fs a _ (by omega)] at at_neg
        rw [mov_edge fw fs a] at at_zero
        have e := sp a (-(q : Int))
        rw [show -(q : Int) + q = 0 by omega, ← at_neg, ← at_zero] at e
        exact Bool.noConfusion e
    · have at_neg := agree (-(q : Int)) (by omega) (by omega)
      have at_zero := agree 0 (by omega) (by omega)
      change mov f a (-(q : Int)) = y a (-(q : Int)) at at_neg
      change mov f a 0 = y a 0 at at_zero
      rw [mov_dark fw fs a _ (by omega)] at at_neg
      rw [mov_edge fw fs a] at at_zero
      have e := sp a (-(q : Int))
      rw [show -(q : Int) + q = 0 by omega, ← at_neg, ← at_zero] at e
      exact Bool.noConfusion e

/-- Single-seed specialization of `leftmost_masked_margin_log_fourteen`: any shared `p`-periodic
window of the centre and its OR-mask starting at `a ≥ 2^(2p + ⌊log₂ p⌋ + 18)` loses at least
`14⌊log₂ a⌋ + 87,810 - 14(2p + ⌊log₂ p⌋ + 18) - 2p·4^p` ticks from doubling. -/
theorem free_masked_margin_log_fourteen {p a b : Nat} (hp : 0 < p)
    (large : 2 ^ (2 * p + p.log2 + 18) ≤ a) (centre : Window cell 0 a b p)
    (mask : ∀ t, a ≤ t → t + p < b →
      (cell (t + p) 0 || cell (t + p) 1) = (cell t 0 || cell t 1)) :
    b + 14 * a.log2 + 87810 ≤ 2 * a + 14 * (2 * p + p.log2 + 18) + 2 * p * 4 ^ p := by
  have h := leftmost_masked_margin_log_fourteen (h := cell) (d := 0)
    (fun _ _ _ => rfl)
    ⟨by rfl, fun i hi => Rule30Jen.cell_eq_false_of_lt 0 i (by omega)⟩
    hp large centre mask
  omega
end

end Rule30Submission.Rule30BlackClockReach
