import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization (evol)

/-! ### Carried from the kit, newer than the verifier's commit: spins and alternating signs, and the one-ray identity (G.P.J.W. Quint), from Rule30AntitheticGreenAndTauberian -/

namespace Rule30AntitheticGreenAndTauberian
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization (evol)

def spinValP2 (b : Bool) : Int := if b then 1 else -1

def altSignP2 : Nat -> Int
  | 0 => 1
  | m + 1 => - altSignP2 m

/-- `+1` where row `t` of the evolution of `x` reads `100` around `p`, `-1` where it reads `000`, and
`0` otherwise. -/
def nullDefect (x : Int → Bool) (t : Nat) (p : Int) : Int :=
  (if evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then (1 : Int) else 0) -
  (if !evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then (1 : Int) else 0)

/-- The alternating sum of `nullDefect` over the `m` cells
`(t - 1, p), (t - 2, p - 1), ..., (t - m, p - m + 1)`, starting with a plus. -/
def rayDefect (x : Int → Bool) : Nat → Int → Nat → Int
  | _, _, 0 => 0
  | t, p, m + 1 => nullDefect x (t - 1) p - rayDefect x (t - 1) (p - 1) m

/-- The additive null Green identity on any row. -/
theorem spin_step (x : Int → Bool) (t : Nat) (p : Int) :
    spinValP2 (evol x (t + 1) p) + spinValP2 (evol x t (p - 1)) = 2 * nullDefect x t p := by
  rw [show evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) from rfl]
  unfold nullDefect
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> decide

/-- The identity iterated `m` steps along a backward ray, on any row. -/
theorem spin_ray (x : Int → Bool) (m t : Nat) (p : Int) (h : m ≤ t) :
    spinValP2 (evol x t p) =
      altSignP2 m * spinValP2 (evol x (t - m) (p - m)) + 2 * rayDefect x t p m := by
  induction m generalizing t p with
  | zero => simp [altSignP2, rayDefect]
  | succ m ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have one := spin_step x s p
    have rest := ih s (p - 1) (by omega)
    simp only [altSignP2, rayDefect, Nat.add_sub_cancel]
    rw [show s + 1 - (m + 1) = s - m by omega,
      show p - ((m + 1 : Nat) : Int) = p - 1 - (m : Int) by omega, Int.neg_mul]
    omega

theorem altSignP2_natAbs : forall L : Nat, (altSignP2 L).natAbs = 1
  | 0 => rfl
  | L + 1 => by dsimp only [altSignP2]; rw [Int.natAbs_neg]; exact altSignP2_natAbs L

theorem altSignP2_add (m n : Nat) : altSignP2 (m + n) = altSignP2 m * altSignP2 n := by
  induction n with
  | zero => simp [altSignP2]
  | succ n ih => rw [← Nat.add_assoc]; simp only [altSignP2]; rw [ih, Int.mul_neg]

theorem altSignP2_even {m : Nat} (even : m % 2 = 0) : altSignP2 m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + k := ⟨m / 2, by omega⟩
  have one := altSignP2_natAbs k
  rw [altSignP2_add]
  rcases (by omega : altSignP2 k = 1 ∨ altSignP2 k = -1) with h | h <;> rw [h] <;> rfl

theorem altSignP2_odd {m : Nat} (odd : m % 2 = 1) : altSignP2 m = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [altSignP2]; rw [altSignP2_even (by omega)]

end Rule30AntitheticGreenAndTauberian

/-! ### Carried from the kit, newer than the verifier's commit: the indicator of a colour, from Rule30SourceObservables -/

namespace Rule30SourceObservables

def bit (b : Bool) : Int := if b then 1 else 0

end Rule30SourceObservables

/-! ### Carried from the kit, newer than the verifier's commit: a clock some wheel never takes up, from Rule30RootedWhiteReturns -/

namespace Rule30RootedWhiteReturns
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

end Rule30RootedWhiteReturns

/-! ### Carried from the kit, newer than the verifier's commit: the law after a white diagonal, for any recurrence, from Rule30LeftAntiPeriod -/

namespace Rule30LeftAntiPeriod

/-- A sequence `c` driven by a white `a` and a `b` that is complemented every `p` ticks turns black
within `p + 1` ticks and stays black. The next sequence `d` is then `b` complemented, one tick later. -/
theorem post_white_complement {a b c d : Nat → Bool} {s p : Nat}
    (hc : ∀ t, c (t + 1) = xor (a t) (b t || c t)) (hd : ∀ t, d (t + 1) = xor (b t) (c t || d t))
    (white : ∀ t, s ≤ t → a t = false) (anti : ∀ t, s ≤ t → b (t + p) = !b t) :
    ∀ t, s + p + 1 ≤ t → c t = true ∧ d (t + 1) = !b t := by
  have hit : ∃ r, s ≤ r ∧ r ≤ s + p ∧ b r = true := by
    cases h : b s with
    | true => exact ⟨s, by omega, by omega, h⟩
    | false => exact ⟨s + p, by omega, by omega, by rw [anti s (by omega), h]; rfl⟩
  obtain ⟨r, lo, hi, black⟩ := hit
  have stay : ∀ n, c (r + 1 + n) = true := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, hc, white r lo, black]; rfl
    | succ n ih =>
      rw [show r + 1 + (n + 1) = r + 1 + n + 1 by omega, hc, white _ (by omega), ih]
      cases b (r + 1 + n) <;> rfl
  intro t ht
  have solid := stay (t - (r + 1))
  rw [show r + 1 + (t - (r + 1)) = t by omega] at solid
  refine ⟨solid, ?_⟩
  rw [hd, solid]
  cases b t <;> rfl

end Rule30LeftAntiPeriod

/-! ### Carried from the kit, newer than the verifier's commit: cuts at doublings, their clocks and periodic weights, from Rule30WesternCut -/

namespace Rule30WesternCut
open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals (Recurrence PeriodFrom period_mono period_mul uniform_period Ld_recurrence)
open Rule30AntitheticGreenAndTauberian (spinValP2 altSignP2 altSignP2_natAbs altSignP2_add altSignP2_even rayDefect spin_ray)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr sumTo_mul_left natAbs_sumTo_le z sign ones signedSum_eq blackCountFor_eq_ones)
open Rule30LeftReset (reset_periodic)
open Rule30LeftAntiPeriod (white_period_or_antiperiodic post_white_complement blackCountFor HalfDensity halfDensity_center_iff)

/-- `f n = o(n)`, in the form used by `Rule30Prize.Problem2`. -/
def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (f n).natAbs ≤ n

theorem signed_abs (m : Nat) (b : Bool) : (altSignP2 m * spinValP2 b).natAbs = 1 := by
  rw [Int.natAbs_mul, altSignP2_natAbs]; cases b <;> rfl

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]; omega

/-- Any window of a sequence with `h (k + p) = -h k` and values at most `B` in size sums to at most
`p * B` in size, whatever its length. -/
theorem anti_window_le {h : Nat → Int} {p u B : Nat} (hp : 0 < p)
    (small : ∀ k, u ≤ k → (h k).natAbs ≤ B) (anti : ∀ k, u ≤ k → h (k + p) = -h k) (n : Nat) :
    (sumTo (fun i => h (u + i)) n).natAbs ≤ p * B := by
  have part (m l : Nat) : (sumTo (fun i => h (u + m + i)) l).natAbs ≤ l * B := by
    induction l with
    | zero => simp [sumTo]
    | succ l ih =>
      rw [Rule30P2Bridge.sumTo_succ, Nat.succ_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (small _ (by omega)))
  have flip (l : Nat) : sumTo (fun i => h (u + (p + i))) l = -sumTo (fun i => h (u + i)) l := by
    have e : sumTo (fun i => h (u + (p + i))) l = sumTo (fun i => (-1) * h (u + i)) l :=
      sumTo_congr _ _ _ fun i _ => by
        rw [show u + (p + i) = u + i + p by omega, anti _ (by omega)]; omega
    rw [e, sumTo_mul_left]; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : n ≤ p
    · have := part 0 n
      simp only [Nat.add_zero] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right B le)
    obtain ⟨m, rfl⟩ : ∃ m, n = p + m := ⟨n - p, by omega⟩
    have cut : sumTo (fun i => h (u + i)) (p + m) =
        sumTo (fun i => h (u + i)) p - sumTo (fun i => h (u + i)) m := by
      rw [sumTo_add (fun i => h (u + i)) p m, flip m]; omega
    by_cases lt : m ≤ p
    · obtain ⟨l, rfl⟩ : ∃ l, p = m + l := ⟨p - m, by omega⟩
      have tail := part m l
      have whole := sumTo_add (fun i => h (u + i)) m l
      simp only [← Nat.add_assoc] at whole
      have : l * B ≤ (m + l) * B := Nat.mul_le_mul_right B (by omega)
      rw [cut, whole]; omega
    · obtain ⟨l, rfl⟩ : ∃ l, m = p + l := ⟨m - p, by omega⟩
      have again : sumTo (fun i => h (u + i)) (p + l) =
          sumTo (fun i => h (u + i)) p - sumTo (fun i => h (u + i)) l := by
        rw [sumTo_add (fun i => h (u + i)) p l, flip l]; omega
      have := ih l (by omega)
      rw [cut, again]; omega

/-- A periodic sequence gains the same amount over each period. -/
theorem periodic_window {h : Nat → Int} {P u : Nat} (per : ∀ k, u ≤ k → h (k + P) = h k) (n : Nat) :
    sumTo (fun i => h (u + i)) (P * n) = n * sumTo (fun i => h (u + i)) P := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have back (m i : Nat) : h (u + (P * m + i)) = h (u + i) := by
      induction m with
      | zero => simp
      | succ m im =>
        rw [Nat.mul_succ, show u + (P * m + P + i) = u + (P * m + i) + P by omega,
          per _ (by omega), im]
    rw [Nat.mul_succ, sumTo_add, ih, sumTo_congr _ _ _ (fun i _ => back n i), Int.natCast_add,
      Int.add_mul]
    omega

/-- The sum over one period does not depend on where the period starts. -/
theorem period_shift {h : Nat → Int} {P u : Nat} (per : ∀ k, u ≤ k → h (k + P) = h k) (m : Nat) :
    sumTo (fun i => h (u + m + i)) P = sumTo (fun i => h (u + i)) P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a := sumTo_add (fun i => h (u + m + i)) P 1
    have b := sumTo_add (fun i => h (u + m + i)) 1 P
    rw [Nat.add_comm 1 P, a] at b
    simp only [sumTo, Nat.add_zero, Int.zero_add] at b
    rw [per (u + m) (by omega), ih] at b
    have e : sumTo (fun i => h (u + (m + 1) + i)) P = sumTo (fun i => h (u + m + (1 + i))) P :=
      sumTo_congr _ _ _ fun i _ => by rw [show u + (m + 1) + i = u + m + (1 + i) by omega]
    omega

/-- How far the ray from `(t, e + d)` runs before it meets wheel `J` or `J + 1`, where wheel `j`
is the diagonal `e - t + j`. -/
def steps (d : Int) (J t : Nat) : Nat := ((t + d - J) / 2).toNat

/-- The signed count on the ray from tick `t` of column `c`, on wheels after `J` only. -/
def eastDefect (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  rayDefect x t c (steps (c - e) J t)

/-- What the charge on wheels after `J` leaves of the reading of column `c` at tick `t`. -/
def rest (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  spinValP2 (evol x t c) - 2 * eastDefect x e J c t

/-- The rest is one signed reading of wheel `J` or `J + 1`. -/
theorem rest_eq (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    rest x e J c t =
      altSignP2 (steps (c - e) J t) *
        spinValP2 (evol x (t - steps (c - e) J t) (c - steps (c - e) J t)) := by
  have := spin_ray x (steps (c - e) J t) t c (by unfold steps; omega)
  unfold rest eastDefect; omega

theorem rest_abs (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    (rest x e J c t).natAbs ≤ 1 := by
  rw [rest_eq x e c J t h, signed_abs]; omega

/-- Wheel `J` stays white from tick `S` and wheel `J + 1` is complemented every `p` ticks. -/
def Doubles (x : Int → Bool) (e : Int) (J S p : Nat) : Prop :=
  (∀ t, S ≤ t → Ld x e J t = false) ∧ ∀ t, S ≤ t → Ld x e (J + 1) (t + p) = !Ld x e (J + 1) t

/-- After a doubling the next wheel turns black for good and the one after it repeats the doubled
wheel in the opposite colour, one tick later. -/
theorem after_doubling {x : Int → Bool} {e : Int} {J S p : Nat} (h : Doubles x e J S p) :
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 2) t = true) ∧
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 3) (t + 1) = !Ld x e (J + 1) t) := by
  have law := post_white_complement (Ld_step (x := x) (lo := e) J) (Ld_step (J + 1)) h.1 h.2
  exact ⟨fun t ht => (law t ht).1, fun t ht => (law t ht).2⟩

/-- Wheel `0` is constant, and wheel `1` is constant from tick `1`. -/
theorem first_wheels {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) :
    (∀ n t, Ld x e 0 (t + n) = Ld x e 0 t) ∧ ∀ n t, 1 ≤ t → Ld x e 1 (t + n) = Ld x e 1 t := by
  have law := Ld_recurrence west
  have fixed (n t : Nat) : Ld x e 0 (t + n) = Ld x e 0 t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, law.1, ih]
  refine ⟨fixed, fun n t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, law.2.1, ih, law.2.1, show s + 1 + n = s + (1 + n) by omega, fixed]
    cases Ld x e 0 s <;> simp

/-- On a row with a leftmost black cell, some wheel never takes up a given positive clock. -/
theorem exists_unsettled {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) {p : Nat} (hp : 0 < p) : ∃ j, ¬∃ T, PeriodFrom (Ld x e j) T p := by
  have law := Ld_recurrence west
  have edge : ∀ t, Ld x e 0 t = true := by
    intro t
    induction t with
    | zero => unfold Ld; simpa [evol] using root
    | succ t ih => rw [law.1, ih]
  apply Classical.byContradiction
  intro none
  have all : ∀ j, ∃ T, PeriodFrom (Ld x e j) T p := fun j =>
    Classical.byContradiction fun h => none ⟨j, h⟩
  have common : ∀ m, ∃ T, ∀ j, j ≤ m → PeriodFrom (Ld x e j) T p := by
    intro m
    induction m with
    | zero =>
      obtain ⟨T, hT⟩ := all 0
      exact ⟨T, fun j hj => by rw [show j = 0 by omega]; exact hT⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨U, hU⟩ := all (m + 1)
      refine ⟨max T U, fun j hj => ?_⟩
      by_cases le : j ≤ m
      · exact period_mono (hT j le) (by omega)
      · rw [show j = m + 1 by omega]; exact period_mono hU (by omega)
  obtain ⟨T, hT⟩ := common (2 ^ p * 2 ^ p + 1)
  have shifted : Recurrence (fun j t => Ld x e j (t + T)) :=
    ⟨fun t => by simpa only [Nat.add_right_comm] using law.1 (t + T),
      fun t => by simpa only [Nat.add_right_comm] using law.2.1 (t + T),
      fun i t => by simpa only [Nat.add_right_comm] using law.2.2 i (t + T)⟩
  obtain ⟨j, hj, bad⟩ := Rule30RootedWhiteReturns.escapes_clock shifted (edge _) hp
  exact bad fun t _ => by simpa only [Nat.add_right_comm] using hT j hj (t + T) (by omega)

/-- If wheels `0` and `1` take up the clock `p` and wheel `j` never does, some wheel before `j` is a
doubling at `p`, and the wheel two after it never takes up `p`. -/
theorem doubling_before {x : Int → Bool} {e : Int} {p j : Nat}
    (h0 : ∃ T, PeriodFrom (Ld x e 0) T p) (h1 : ∃ T, PeriodFrom (Ld x e 1) T p)
    (hj : ¬∃ T, PeriodFrom (Ld x e j) T p) :
    ∃ k S, k + 2 ≤ j ∧ (¬∃ T, PeriodFrom (Ld x e (k + 2)) T p) ∧ Doubles x e (k + 1) S p := by
  obtain ⟨k, hk, ⟨T, per0⟩, ⟨U, per1⟩, h2⟩ :=
    Rule30LeftAntiPeriod.exists_step_break (P := fun i => ∃ T, PeriodFrom (Ld x e i) T p) h0 h1 hj
  have per0 := period_mono per0 (Nat.le_max_left T U)
  have per1 := period_mono per1 (Nat.le_max_right T U)
  have white : ∀ t, max T U ≤ t → Ld x e (k + 1) t = false := by
    intro t ht
    cases b : Ld x e (k + 1) t with
    | false => rfl
    | true => exact absurd ⟨t + 1, reset_periodic (Ld_step k) per0 per1 ht b⟩ h2
  refine ⟨k, max T U, hk, h2, white, ?_⟩
  rcases white_period_or_antiperiodic (Ld_step k) per0 white with h | h
  · exact absurd ⟨_, h⟩ h2
  · exact h

/-- Every row with a leftmost black cell has a doubling at every positive clock. -/
theorem exists_clock {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) {p : Nat} (hp : 0 < p) : ∃ J S, Doubles x e J S p := by
  obtain ⟨j, hj⟩ := exists_unsettled west root hp
  obtain ⟨fixed, first⟩ := first_wheels west
  obtain ⟨k, S, -, -, h⟩ :=
    doubling_before ⟨0, fun t _ => fixed p t⟩ ⟨1, fun t ht => first p t ht⟩ hj
  exact ⟨k + 1, S, h⟩

/-- Two sequences differing by a sublinear one, up to a factor two, are sublinear together. -/
theorem sublinear_iff {f g r : Nat → Int} (h : ∀ n, r n = f n - 2 * g n) (hr : Sublinear r) :
    Sublinear f ↔ Sublinear g := by
  constructor
  · intro hf k hk
    obtain ⟨A, hA⟩ := hf k hk
    obtain ⟨B, hB⟩ := hr k hk
    refine ⟨max A B, fun n hn => ?_⟩
    have a := hA n (by omega)
    have b := hB n (by omega)
    have le : 2 * (g n).natAbs ≤ (f n).natAbs + (r n).natAbs := by have := h n; omega
    have := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm] at this
    omega
  · intro hg k hk
    obtain ⟨A, hA⟩ := hg (4 * k) (by omega)
    obtain ⟨B, hB⟩ := hr (2 * k) (by omega)
    refine ⟨max A B, fun n hn => ?_⟩
    have a := hA n (by omega)
    have b := hB n (by omega)
    have le : (f n).natAbs ≤ 2 * (g n).natAbs + (r n).natAbs := by have := h n; omega
    have := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm] at this
    rw [Nat.mul_assoc] at a b
    omega

/-- The ray from tick `t` of column `c` lands on wheel `J` when `t + (c - e) - J` is even and on
wheel `J + 1` when it is odd. -/
theorem rest_landing (x : Int → Bool) (e c : Int) {J t i : Nat} (h : J + (c - e).natAbs ≤ t)
    (phase : ((t : Int) + (c - e) - J) % 2 = i) :
    rest x e J c t =
      altSignP2 (steps (c - e) J t) * spinValP2 (Ld x e (J + i) (t - steps (c - e) J t)) := by
  rw [rest_eq x e c J t (by omega)]
  congr 2
  unfold Ld steps
  congr 1
  omega

/-- A wheel that has settled to one colour freezes the rest on its landings: on two classes of ticks
modulo four the rest is that colour, and on the other class of the same parity its opposite. -/
theorem rest_frozen {x : Int → Bool} {e c : Int} {J S i t : Nat} {b : Bool} (hi : i ≤ 1)
    (still : ∀ u, S ≤ u → Ld x e (J + i) u = b) (ht : 2 * S + J + (c - e).natAbs ≤ t) :
    (((t : Int) + (c - e) - J) % 4 = i → rest x e J c t = spinValP2 b) ∧
      (((t : Int) + (c - e) - J) % 4 = i + 2 → rest x e J c t = -spinValP2 b) := by
  have late : S ≤ t - steps (c - e) J t := by unfold steps; omega
  constructor
  · intro h
    rw [rest_landing x e c (i := i) (by omega) (by omega), still _ late,
      altSignP2_even (by unfold steps; omega), Int.one_mul]
  · intro h
    rw [rest_landing x e c (i := i) (by omega) (by omega), still _ late,
      Rule30AntitheticGreenAndTauberian.altSignP2_odd (by unfold steps; omega), Int.neg_one_mul]

/-- The weighted rests on the landings on one settled wheel. If the weight is at most `B` in size
and has a period `T` with `T % 4 = 2`, they sum to at most `T * B` over every later window when the
wheel keeps one colour, and to at most `T * p * B` when it changes colour every `p` ticks, `p` even. -/
theorem landing_window {x : Int → Bool} {e c : Int} {J S i p T B : Nat} {χ : Nat → Int}
    (bound : ∀ t, (χ t).natAbs ≤ B) (per : ∀ t, χ (t + T) = χ t) (two : T % 4 = 2)
    (a : Nat) (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    ((∃ b, ∀ u, S ≤ u → Ld x e (J + i) u = b) →
      (sumTo (fun k => if ((a + k : Nat) + (c - e) - J : Int) % 2 = i then
        χ (a + k) * rest x e J c (a + k) else 0) n).natAbs ≤ T * B) ∧
    (0 < p → p % 2 = 0 → (∀ u, S ≤ u → Ld x e (J + i) (u + p) = !Ld x e (J + i) u) →
      (sumTo (fun k => if ((a + k : Nat) + (c - e) - J : Int) % 2 = i then
        χ (a + k) * rest x e J c (a + k) else 0) n).natAbs ≤ T * p * B) := by
  let f (t : Nat) : Int := if ((t : Int) + (c - e) - J) % 2 = i then χ t * rest x e J c t else 0
  have small (t : Nat) (ht : a ≤ t) : (f t).natAbs ≤ B := by
    simp only [f]; split
    · rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (bound t) (rest_abs x e c J t (by omega))) (by omega)
    · simp
  have moved (k : Nat) (hk : k % 2 = 0) (t : Nat) (ht : a ≤ t) :
      steps (c - e) J (t + k) = steps (c - e) J t + k / 2 ∧
        t + k - steps (c - e) J (t + k) = t - steps (c - e) J t + k / 2 ∧
        (((t + k : Nat) : Int) + (c - e) - J) % 2 = ((t : Int) + (c - e) - J) % 2 := by
    unfold steps; omega
  have cycle (k t : Nat) : χ (t + T * k) = χ t := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  have late (t : Nat) (ht : a ≤ t) : S ≤ t - steps (c - e) J t := by unfold steps; omega
  constructor
  · rintro ⟨b, still⟩
    refine anti_window_le (h := f) (by omega) small (fun t ht => ?_) n
    obtain ⟨s1, s2, s3⟩ := moved T (by omega) t ht
    simp only [f]
    rw [s3]
    split
    · rename_i phase
      rw [per, rest_landing x e c (by omega) (by rw [s3]; exact phase), s2, s1,
        still _ (by have := late t ht; omega), rest_landing x e c (by omega) phase,
        still _ (late t ht), altSignP2_add,
        Rule30AntitheticGreenAndTauberian.altSignP2_odd (m := T / 2) (by omega)]
      simp only [Int.mul_neg, Int.mul_one, Int.neg_mul]
    · simp
  · intro hp even anti
    have even2 : (T * p) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.mul_zero]
    have half : T * p / 2 = (2 * (T / 4) + 1) * p := by
      obtain ⟨r, hr⟩ : ∃ r, T = 4 * r + 2 := ⟨T / 4, by omega⟩
      subst hr
      rw [show (4 * r + 2) * p = 2 * ((2 * r + 1) * p) by rw [← Nat.mul_assoc]; congr 1; omega,
        Nat.mul_div_cancel_left _ (by omega)]
      congr 2; omega
    refine anti_window_le (h := f) (Nat.mul_pos (by omega) hp) small (fun t ht => ?_) n
    obtain ⟨s1, s2, s3⟩ := moved (T * p) even2 t ht
    simp only [f]
    rw [s3]
    split
    · rename_i phase
      rw [cycle, rest_landing x e c (by omega) (by rw [s3]; exact phase), s2, s1, half,
        Rule30LeftAntiPeriod.apply_add_odd_mul_of_antiperiodic anti (late t ht),
        rest_landing x e c (by omega) phase, altSignP2_add,
        altSignP2_even (m := (2 * (T / 4) + 1) * p) (by rw [Nat.mul_mod, even, Nat.mul_zero])]
      cases Ld x e (J + i) (t - steps (c - e) J t) <;>
        simp only [spinValP2, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false, Int.mul_neg, Int.neg_neg, Int.mul_one]
    · simp

/-- A weight with a period not divisible by four also has a period `T` with `T % 4 = 2`, at most
twice as long. -/
theorem period_two_mod_four {χ : Nat → Int} {M : Nat} (per : ∀ t, χ (t + M) = χ t)
    (four : M % 4 ≠ 0) : ∃ T, T % 4 = 2 ∧ T ≤ 2 * M ∧ ∀ t, χ (t + T) = χ t := by
  by_cases odd : M % 2 = 1
  · exact ⟨2 * M, by omega, by omega, fun t => by rw [show t + 2 * M = t + M + M by omega, per, per]⟩
  · exact ⟨M, by omega, by omega, per⟩

/-- Periodic weights at a doubling. Let a weight be at most `B` in size, with a period `M` not
divisible by four. Then the cuts at `J`, `J + 1` and `J + 2` of a doubling with an even clock `p`
leave at most `2 * M * (p + 1) * B` of the weighted rests over every later window of every column.
For the weight `(-1) ^ t` this is the alternating balance. -/
theorem weighted_window {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) {χ : Nat → Int} {M B : Nat}
    (per : ∀ t, χ (t + M) = χ t) (four : M % 4 ≠ 0) (bound : ∀ t, (χ t).natAbs ≤ B) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun k => χ (a + k) * rest x e (J + i) c (a + k)) n).natAbs ≤ 2 * M * (p + 1) * B := by
  obtain ⟨T, two, short, perT⟩ := period_two_mod_four per four
  obtain ⟨black, turn⟩ := after_doubling h
  obtain ⟨white, anti⟩ := h
  have anti' : ∀ t, S + p + 2 ≤ t → Ld x e (J + 3) (t + p) = !Ld x e (J + 3) t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + p = s + p + 1 by omega, turn _ (by omega), turn _ (by omega),
      anti _ (by omega)]
  let f (j : Nat) (k : Nat) : Int :=
    if ((a + k : Nat) + (c - e) - (J + i : Nat) : Int) % 2 = j then
      χ (a + k) * rest x e (J + i) c (a + k) else 0
  have split (k : Nat) : χ (a + k) * rest x e (J + i) c (a + k) = f 0 k + f 1 k := by
    simp only [f]; split <;> split <;> omega
  have sum (m : Nat) : sumTo (fun k => f 0 k + f 1 k) m = sumTo (f 0) m + sumTo (f 1) m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Rule30P2Bridge.sumTo_succ, ih]; omega
  rw [sumTo_congr _ _ _ fun k _ => split k, sum]
  have tri := Int.natAbs_add_le (sumTo (f 0) n) (sumTo (f 1) n)
  have total : T * B + T * p * B ≤ 2 * M * (p + 1) * B := by
    have e1 : T * B + T * p * B = T * (p + 1) * B := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
    rw [e1]; exact Nat.mul_le_mul_right B (Nat.mul_le_mul_right (p + 1) short)
  have win (j S' : Nat) (hS : 2 * S' + (J + i) + (c - e).natAbs ≤ a) :=
    landing_window (x := x) (e := e) (c := c) (J := J + i) (S := S') (i := j) (p := p) bound perT
      two a hS n
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have w0 := (win 0 S (by omega)).1 ⟨false, white⟩
    have w1 := (win 1 S (by omega)).2 hp even anti
    simp only [f, Nat.add_zero] at w0 w1 ⊢
    omega
  · have w0 := (win 0 S (by omega)).2 hp even anti
    have w1 := (win 1 (S + p + 1) (by omega)).1 ⟨true, fun u hu => black u hu⟩
    simp only [f] at w0 w1 ⊢
    omega
  · have w0 := (win 0 (S + p + 1) (by omega)).1 ⟨true, fun u hu => black u hu⟩
    have w1 := (win 1 (S + p + 2) (by omega)).2 hp even anti'
    simp only [f] at w0 w1 ⊢
    omega

/-- So for every weight with a period not divisible by four, at each of the three cuts of a doubling
with an even clock, the weighted balance of a column is `o(n)` exactly when the weighted charge
after the cut is. -/
theorem weighted_balance_iff {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) {χ : Nat → Int} {M : Nat}
    (per : ∀ t, χ (t + M) = χ t) (four : M % 4 ≠ 0) :
    Sublinear (sumTo fun t => χ t * spinValP2 (evol x t c)) ↔
      Sublinear (sumTo fun t => χ t * eastDefect x e (J + i) c t) := by
  obtain ⟨B, bound⟩ : ∃ B, ∀ t, (χ t).natAbs ≤ B := by
    have first : ∀ m, ∃ B, ∀ t, t < m → (χ t).natAbs ≤ B := by
      intro m
      induction m with
      | zero => exact ⟨0, fun t ht => absurd ht (by omega)⟩
      | succ m ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨max B (χ m).natAbs, fun t ht => ?_⟩
        by_cases lt : t < m
        · exact Nat.le_trans (hB t lt) (Nat.le_max_left _ _)
        · rw [show t = m by omega]; exact Nat.le_max_right _ _
    obtain ⟨B, hB⟩ := first M
    refine ⟨B, fun t => ?_⟩
    have back (r k : Nat) : χ (r + M * k) = χ r := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
    rw [← Nat.mod_add_div t M, back]
    exact hB _ (Nat.mod_lt _ (by omega))
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (S + p + 3) + J + (c - e).natAbs := ⟨_, rfl⟩
  apply sublinear_iff (r := sumTo fun t => χ t * rest x e (J + i) c t)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : χ n * rest x e (J + i) c n =
          χ n * spinValP2 (evol x n c) - 2 * (χ n * eastDefect x e (J + i) c n) := by
        unfold rest; rw [Int.mul_sub, Int.mul_left_comm]
      simp only [Rule30P2Bridge.sumTo_succ]; rw [ih, one]; omega
  · intro k hk
    obtain ⟨C, hC⟩ : ∃ C, C = (sumTo (fun t => χ t * rest x e (J + i) c t) a).natAbs +
        2 * M * (p + 1) * B := ⟨_, rfl⟩
    refine ⟨max a (k * C), fun n hn => ?_⟩
    have parts := sumTo_add (fun t => χ t * rest x e (J + i) c t) a (n - a)
    rw [show a + (n - a) = n by omega] at parts
    have later := weighted_window hp even h hi c per four bound a (by omega) (n - a)
    have le : (sumTo (fun t => χ t * rest x e (J + i) c t) n).natAbs ≤ C := by
      rw [parts]; exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left k le) (by omega)

end Rule30WesternCut

/-!
# Lag-two products cut at western doublings

Write black as `+1` and white as `-1`. Follow the left inputs of two cells backwards, one tick and
one site west at a time. A tick of Rule 30 copies the left input, reversed where the OR of the other
two inputs is black. So the product of the two cells reverses at a step exactly when one of the two OR
gates fires (`pair_step`). Along whole rays the product is the product where they land plus twice a
signed count in `{-1, 0, 1}` (`pair_ray`), the two-ray form of
`Rule30AntitheticGreenAndTauberian.spin_ray`.

Take the cells `(t, c)` and `(t + d + 1, c + 1 - d)`, whose moving indices differ by two; `d = 1` is
lag two in time. Cut their rays where `Rule30WesternCut` cuts one ray: at a doubling, wheel `j` settled
to white and wheel `j + 1` complemented every `p` ticks. `charge` is the count on the wheels after the
cut.

* `boundary_reading`: the landing product is `-1` on one parity of `t`. On the other it is `-1 + 2 b`,
  where `b` says whether wheel `j + 1` differs from itself `d` ticks later.
* `shift_count`: over `p` ticks such differences number `d` modulo two.
* `block_sum`: so in every column, over every late `2 * p` ticks, the product minus twice the charge
  sums to `2 * b - 2 * p`, the same `b` each time, with `b` and `d` of the same parity. The one-cell
  rests of `Rule30WesternCut.doubling_window` sum to at most `p + 1` over any window; these have the
  mean `-1 + b / p`.
* `strip_parity`, `strip_drift`: the strip between cuts at clocks `p` and `q` sums to a fixed parity
  over every common multiple of the clocks. If `p` divides `q` it sums to the same integer over every
  late `2 * q` ticks, which is odd when `d` is odd and `q / p` even.
* `strips_exist`: every row with a leftmost black cell has such cuts at every clock `p` and every even
  multiple of it, in every column, by `Rule30WesternCut.exists_clock`.

The product of the two observed cells cancels from a strip. A strip compares what the western wheels
leave at two cuts. Nothing here bounds the lag-two correlation of a column.
-/

namespace Rule30LagTwoStrips

open Rule30Realization Rule30FiniteDiagonals Rule30WesternCut
open Rule30AntitheticGreenAndTauberian (spinValP2)
open Rule30P2Bridge (sumTo sumTo_succ sumTo_add sumTo_congr)
open Rule30SourceObservables (bit)

/-! ## Two rays -/

/-- The product of the cells at `(t, c)` and `(u, d)`. -/
def spinPair (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  spinValP2 (evol x t c) * spinValP2 (evol x u d)

/-- Minus the product of the two left inputs where exactly one of the two OR gates fires, else `0`. -/
def pairDefect (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  if xor (evol x t c || evol x t (c + 1)) (evol x u d || evol x u (d + 1)) then
    -spinPair x t u (c - 1) (d - 1)
  else 0

private theorem local_pair (l₀ l₁ m₀ m₁ : Bool) :
    spinValP2 (xor l₀ m₀) * spinValP2 (xor l₁ m₁) - spinValP2 l₀ * spinValP2 l₁ =
      2 * (if xor m₀ m₁ then -(spinValP2 l₀ * spinValP2 l₁) else 0) := by
  cases l₀ <;> cases l₁ <;> cases m₀ <;> cases m₁ <;> decide

/-- One step back along both rays. -/
theorem pair_step (x : Int → Bool) (t u : Nat) (c d : Int) :
    spinPair x (t + 1) (u + 1) c d = spinPair x t u (c - 1) (d - 1) + 2 * pairDefect x t u c d := by
  have h := local_pair (evol x t (c - 1)) (evol x u (d - 1)) (evol x t c || evol x t (c + 1))
    (evol x u d || evol x u (d + 1))
  change spinPair x (t + 1) (u + 1) c d - spinPair x t u (c - 1) (d - 1) =
    2 * pairDefect x t u c d at h
  omega

/-- The defects of the first `m` steps back along the two rays. -/
def pairRayDefect (x : Int → Bool) : Nat → Nat → Int → Int → Nat → Int
  | _, _, _, _, 0 => 0
  | t, u, c, d, m + 1 =>
    pairDefect x (t - 1) (u - 1) c d + pairRayDefect x (t - 1) (u - 1) (c - 1) (d - 1) m

/-- `m` steps back along both rays. -/
theorem pair_ray (x : Int → Bool) (m t u : Nat) (c d : Int) (ht : m ≤ t) (hu : m ≤ u) :
    spinPair x t u c d =
      spinPair x (t - m) (u - m) (c - m) (d - m) + 2 * pairRayDefect x t u c d m := by
  induction m generalizing t u c d with
  | zero => simp [pairRayDefect]
  | succ m ih =>
    obtain ⟨t', rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
    rw [pair_step, pairRayDefect]
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    have next := ih t' u' (c - 1) (d - 1) (by omega) (by omega)
    rw [show c - ((m + 1 : Nat) : Int) = c - 1 - m by omega,
      show d - ((m + 1 : Nat) : Int) = d - 1 - m by omega]
    omega

/-! ## Differences along a wheel -/

/-- `1` where `w` differs from itself `d` ticks later, `0` where it does not. -/
def shiftBit (w : Nat → Bool) (d u : Nat) : Int := bit (xor (w u) (w (u + d)))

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
        (bit (a n) + bit (b n)) by omega, Int.add_emod, ih, step, ← Int.add_emod]

/-- Parity can be read along either side of a `p` by `d` rectangle. -/
private theorem swap_shift (w : Nat → Bool) (u p d : Nat) :
    sumTo (fun i => shiftBit w d (u + i)) p % 2 = sumTo (fun i => shiftBit w p (u + i)) d % 2 := by
  unfold shiftBit
  rw [count_xor (fun i => w (u + i)) (fun i => w (u + i + d)),
    count_xor (fun i => w (u + i)) (fun i => w (u + i + p))]
  let f := fun i => bit (w (u + i))
  have bridge (a b : Nat) :
      sumTo f (a + b) = sumTo f a + sumTo (fun i => bit (w (u + i + a))) b := by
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
  change (sumTo f p + sumTo (fun i => bit (w (u + i + d))) p) % 2 =
    (sumTo f d + sumTo (fun i => bit (w (u + i + p))) d) % 2
  omega

/-- If `w` is complemented every `p` ticks, then over any `p` late ticks the places where `w` differs
from itself `d` ticks later number `d` modulo two. -/
theorem shift_count {w : Nat → Bool} {s p u : Nat} (anti : ∀ t, s ≤ t → w (t + p) = !w t)
    (hu : s ≤ u) (d : Nat) : sumTo (fun i => shiftBit w d (u + i)) p % 2 = (d : Int) % 2 := by
  rw [swap_shift, sumTo_congr _ (fun _ => 1) _ (fun i _ => ?_)]
  · induction d with
    | zero => rfl
    | succ d ih => rw [sumTo_succ, Int.add_emod, ih, ← Int.add_emod]; rfl
  · unfold shiftBit
    rw [anti _ (by omega)]
    cases w (u + i) <;> decide

theorem shift_period {w : Nat → Bool} {s p : Nat} (anti : ∀ t, s ≤ t → w (t + p) = !w t)
    (d u : Nat) (hu : s ≤ u) : shiftBit w d (u + p) = shiftBit w d u := by
  unfold shiftBit
  rw [anti u hu, show u + p + d = u + d + p by omega, anti _ (by omega)]
  cases w u <;> cases w (u + d) <;> decide

/-! ## The cut -/

/-- The tick at which the first ray, from tick `t` of column `c`, meets wheel `j` or `j + 1`. -/
def landingTime (e : Int) (j : Nat) (c : Int) (t : Nat) : Nat := t - steps (c - e) j t

/-- `0` where the first ray lands on wheel `j`. Where it lands on wheel `j + 1`, whether that wheel
differs from itself `d` ticks later. -/
def landingBit (x : Int → Bool) (e : Int) (j : Nat) (c : Int) (d t : Nat) : Int :=
  if ((t : Int) + (c - e) - j) % 2 = 0 then 0
  else shiftBit (Ld x e (j + 1)) d (landingTime e j c t)

/-- The count on the wheels after `j` for the cells `(t, c)` and `(t + d + 1, c + 1 - d)`. -/
def charge (x : Int → Bool) (e : Int) (j : Nat) (c : Int) (d t : Nat) : Int :=
  pairRayDefect x t (t + d + 1) c (c + 1 - d) (steps (c - e) j t)

private theorem steps_le {e c : Int} {j t : Nat} (h : j + (c - e).natAbs ≤ t) :
    2 * (steps (c - e) j t : Int) ≤ t + (c - e) - j ∧
      (t : Int) + (c - e) - j < 2 * steps (c - e) j t + 2 := by
  unfold steps; omega

/-- After a doubling, the landing product is `-1`, or `-1 + 2` where wheel `j + 1` differs from itself
`d` ticks later. -/
theorem boundary_reading {x : Int → Bool} {e c : Int} {j s p t : Nat} (d : Nat)
    (h : Doubles x e j s p) (ht : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) :
    spinPair x t (t + d + 1) c (c + 1 - d) =
      -1 + 2 * landingBit x e j c d t + 2 * charge x e j c d t := by
  obtain ⟨black, turn⟩ := after_doubling h
  have two := steps_le (e := e) (c := c) (j := j) (t := t) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = steps (c - e) j t := ⟨_, rfl⟩
  rw [← hm] at two
  have step := pair_ray x m t (t + d + 1) c (c + 1 - d) (by omega) (by omega)
  have site (i u : Nat) (r : Int) (hr : r = e - u + i) : evol x u r = Ld x e i u := by
    subst hr; rfl
  unfold charge landingBit landingTime
  rw [← hm]
  by_cases phase : ((t : Int) + (c - e) - j) % 2 = 0
  · rw [ite_eq_left phase]
    have land : spinPair x (t - m) (t + d + 1 - m) (c - m) (c + 1 - d - m) = -1 := by
      unfold spinPair
      rw [site j (t - m) (c - m) (by omega), site (j + 2) (t + d + 1 - m) (c + 1 - d - m) (by omega),
        h.1 _ (by omega), black _ (by omega)]
      decide
    rw [land] at step
    omega
  · rw [ite_eq_right phase]
    have land : spinPair x (t - m) (t + d + 1 - m) (c - m) (c + 1 - d - m) =
        -1 + 2 * shiftBit (Ld x e (j + 1)) d (t - m) := by
      unfold spinPair
      rw [site (j + 1) (t - m) (c - m) (by omega),
        site (j + 3) (t + d + 1 - m) (c + 1 - d - m) (by omega),
        show t + d + 1 - m = t - m + d + 1 by omega, turn _ (by omega)]
      unfold shiftBit bit
      cases Ld x e (j + 1) (t - m) <;> cases Ld x e (j + 1) (t - m + d) <;> decide
    rw [land] at step
    omega

/-- The first landing on wheel `j + 1` at or after tick `a`. -/
def firstDriver (e : Int) (j : Nat) (c : Int) (a : Nat) : Nat :=
  landingTime e j c a + if ((a : Int) + (c - e) - j) % 2 = 0 then 1 else 0

private theorem pair_reading (x : Int → Bool) (e c : Int) (j d a : Nat)
    (ha : j + (c - e).natAbs ≤ a) (i : Nat) :
    landingBit x e j c d (a + 2 * i) + landingBit x e j c d (a + 2 * i + 1) =
      shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i) := by
  have two := steps_le (e := e) (c := c) (j := j) (t := a) ha
  have s1 : steps (c - e) j (a + 2 * i) = steps (c - e) j a + i := by unfold steps at two ⊢; omega
  unfold landingBit firstDriver landingTime
  rw [s1]
  by_cases h : ((a : Int) + (c - e) - j) % 2 = 0
  · have s2 : steps (c - e) j (a + 2 * i + 1) = steps (c - e) j a + i := by
      unfold steps at two ⊢; omega
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, s2,
      show a + 2 * i + 1 - (steps (c - e) j a + i) = a - steps (c - e) j a + 1 + i by omega]
    simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h,
      show a + 2 * i - (steps (c - e) j a + i) = a - steps (c - e) j a + 0 + i by omega]
    simp

theorem landing_sum (x : Int → Bool) (e c : Int) (j d a n : Nat) (ha : j + (c - e).natAbs ≤ a) :
    sumTo (fun i => landingBit x e j c d (a + i)) (2 * n) =
      sumTo (fun i => shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega, sumTo_succ, sumTo_succ,
      sumTo_succ, ih, Int.add_assoc, ← Nat.add_assoc, pair_reading x e c j d a ha]

private theorem driver_late {e c : Int} {j s p a : Nat}
    (ha : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) : s ≤ firstDriver e j c a := by
  have two := steps_le (e := e) (c := c) (j := j) (t := a) (by omega)
  unfold firstDriver landingTime
  split <;> omega

/-- In every column, over every late `2 * p` ticks after a doubling at clock `p`, the lag-two product
minus twice the charge after the cut sums to `2 * b - 2 * p`, with the same `b` each time and `b`
congruent to `d` modulo two. -/
theorem block_sum {x : Int → Bool} {e : Int} {j s p : Nat} (c : Int) (d : Nat)
    (h : Doubles x e j s p) :
    ∃ b : Int, b % 2 = (d : Int) % 2 ∧ ∀ a, j + 2 * (s + p + 1) + (c - e).natAbs ≤ a →
      sumTo (fun i => spinPair x (a + i) (a + i + d + 1) c (c + 1 - d) -
        2 * charge x e j c d (a + i)) (2 * p) = 2 * b - 2 * p := by
  refine ⟨sumTo (fun i => shiftBit (Ld x e (j + 1)) d (s + i)) p,
    shift_count h.2 (Nat.le_refl s) d, fun a ha => ?_⟩
  have rest : ∀ i, i < 2 * p → spinPair x (a + i) (a + i + d + 1) c (c + 1 - d) -
      2 * charge x e j c d (a + i) = -1 + 2 * landingBit x e j c d (a + i) := fun i _ => by
    have := boundary_reading (c := c) (t := a + i) d h (by omega)
    omega
  have lin (f : Nat → Int) (n : Nat) :
      sumTo (fun i => -1 + 2 * f i) n = -(n : Int) + 2 * sumTo f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; omega
  have moved := period_shift (h := shiftBit (Ld x e (j + 1)) d) (u := s)
    (fun k hk => shift_period h.2 d k hk) (firstDriver e j c a - s)
  rw [Nat.add_sub_of_le (driver_late ha)] at moved
  rw [sumTo_congr _ _ _ rest, lin, landing_sum x e c j d a p (by omega), moved]
  omega

/-! ## Strips between two cuts -/

/-- The charge after cut `j` minus the charge after cut `k`. -/
def strip (x : Int → Bool) (e : Int) (j k : Nat) (c : Int) (d t : Nat) : Int :=
  charge x e j c d t - charge x e k c d t

theorem strip_tick {x : Int → Bool} {e c : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) (hkt : k + 2 * (S + q + 1) + (c - e).natAbs ≤ t) :
    strip x e j k c d t = landingBit x e k c d t - landingBit x e j c d t := by
  have h := boundary_reading d hj hjt
  have g := boundary_reading d hk hkt
  unfold strip
  omega

theorem strip_sum {x : Int → Bool} {e c : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (n : Nat) :
    sumTo (fun i => strip x e j k c d (a + i)) (2 * n) =
      sumTo (fun i => shiftBit (Ld x e (k + 1)) d (firstDriver e k c a + i)) n -
      sumTo (fun i => shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i)) n := by
  rw [sumTo_congr _ _ _ (fun i _ => strip_tick hj hk (by omega : j + 2 * (s + p + 1) +
    (c - e).natAbs ≤ a + i) (by omega : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a + i)), sumTo_sub,
    landing_sum _ _ _ _ _ _ _ (by omega), landing_sum _ _ _ _ _ _ _ (by omega)]

/-- Over a common multiple `n = p * v = q * w` of the clocks, every late window of `2 * n` ticks has a
strip sum of parity `(w - v) * d`. -/
theorem strip_parity {x : Int → Bool} {e c : Int} {j k s S p q d a n v w : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (left : n = p * v) (right : n = q * w) :
    sumTo (fun i => strip x e j k c d (a + i)) (2 * n) % 2 =
      (((w : Int) - (v : Int)) * (d : Int)) % 2 := by
  have ju := driver_late (e := e) (c := c) (j := j) (s := s) (p := p) hja
  have ku := driver_late (e := e) (c := c) (j := k) (s := S) (p := q) hka
  have small :=
    periodic_window (h := shiftBit (Ld x e (j + 1)) d) (u := firstDriver e j c a)
      (per := fun u hu => shift_period hj.2 d u (by omega : s ≤ u)) v
  have large :=
    periodic_window (h := shiftBit (Ld x e (k + 1)) d) (u := firstDriver e k c a)
      (per := fun u hu => shift_period hk.2 d u (by omega : S ≤ u)) w
  rw [← left] at small
  rw [← right] at large
  rw [strip_sum hj hk hja hka, small, large, Int.sub_emod, Int.mul_emod (w : Int),
    Int.mul_emod (v : Int), shift_count hk.2 ku, shift_count hj.2 ju, ← Int.mul_emod,
    ← Int.mul_emod, ← Int.sub_emod, ← Int.sub_mul]

theorem landing_period {x : Int → Bool} {e c : Int} {j s p d t : Nat}
    (h : Doubles x e j s p) (ht : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) :
    landingBit x e j c d (t + 2 * p) = landingBit x e j c d t := by
  have two := steps_le (e := e) (c := c) (j := j) (t := t) (by omega)
  have st : steps (c - e) j (t + 2 * p) = steps (c - e) j t + p := by unfold steps at two ⊢; omega
  unfold landingBit landingTime
  rw [st, show ((t + 2 * p : Nat) : Int) + (c - e) - j = (t : Int) + (c - e) - j + 2 * p by omega,
    Int.add_mul_emod_self_left, show t + 2 * p - (steps (c - e) j t + p) = t - steps (c - e) j t + p by
      omega, shift_period h.2 d _ (by omega)]

theorem strip_period {x : Int → Bool} {e c : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) (hkt : k + 2 * (S + q + 1) + (c - e).natAbs ≤ t)
    (divides : p ∣ q) : strip x e j k c d (t + 2 * q) = strip x e j k c d t := by
  obtain ⟨m, eq⟩ := divides
  have multiple (r : Nat) : landingBit x e j c d (t + 2 * (p * r)) = landingBit x e j c d t := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Nat.mul_add, ← Nat.add_assoc, landing_period hj (by omega), ih]
  rw [strip_tick hj hk (by omega) (by omega), strip_tick hj hk hjt hkt, landing_period hk hkt, eq,
    multiple]

/-- If `p` divides `q`, the strip sums to the same integer over every late `2 * q` ticks. It is odd for
odd `d` and even `q / p`. -/
theorem strip_drift {x : Int → Bool} {e c : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (divides : p ∣ q) :
    ∃ drift : Int, (d % 2 = 1 → (∃ l, q = p * (2 * l)) → drift % 2 = 1) ∧ ∀ t ≥ a, ∀ m,
      sumTo (fun i => strip x e j k c d (t + i)) ((2 * q) * m) = (m : Int) * drift := by
  refine ⟨sumTo (fun i => strip x e j k c d (a + i)) (2 * q), fun odd ⟨l, hl⟩ => ?_, fun t ht m => ?_⟩
  · rw [strip_parity hj hk hja hka hl (Nat.mul_one q).symm, Int.mul_emod,
      show ((1 : Nat) : Int) - ((2 * l : Nat) : Int) = 1 - 2 * l by omega,
      show (d : Int) % 2 = 1 by omega]
    omega
  · have per (u : Nat) (hu : a ≤ u) : strip x e j k c d (u + 2 * q) = strip x e j k c d u :=
      strip_period hj hk (by omega) (by omega) divides
    have moved := period_shift per (t - a)
    rw [Nat.add_sub_of_le ht] at moved
    rw [periodic_window (u := t) (fun u hu => per u (by omega)) m, moved]

/-- Every row with a leftmost black cell has, in every column, cuts at every clock `p` and at every even
multiple `q` of it whose strips sum to the same odd integer over every late `2 * q` ticks, for every
odd `d`. -/
theorem strips_exist {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (c : Int) {p l d : Nat} (hp : 0 < p) (hl : 0 < l) (odd : d % 2 = 1) :
    ∃ j k a, (∃ s, Doubles x e j s p) ∧ (∃ S, Doubles x e k S (p * (2 * l))) ∧
      ∃ drift : Int, drift % 2 = 1 ∧ ∀ t ≥ a, ∀ n,
        sumTo (fun i => strip x e j k c d (t + i)) ((2 * (p * (2 * l))) * n) = (n : Int) * drift := by
  obtain ⟨j, s, hj⟩ := exists_clock west root hp
  obtain ⟨k, S, hk⟩ := exists_clock west root (p := p * (2 * l)) (Nat.mul_pos hp (by omega))
  obtain ⟨drift, hd, sums⟩ := strip_drift (c := c) (d := d) hj hk (Nat.le_max_left _ _)
    (Nat.le_max_right (j + 2 * (s + p + 1) + (c - e).natAbs) _) ⟨2 * l, rfl⟩
  exact ⟨j, k, _, ⟨s, hj⟩, ⟨S, hk⟩, drift, hd odd ⟨l, rfl⟩, sums⟩

end Rule30LagTwoStrips

end Rule30Submission
