import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

/-!
# What the settled western wheels leave of a column's balance and periods

Write black as `+1` and white as `-1`. By the identity `spin_ray` of
`Rule30AntitheticGreenAndTauberian`, the balance of a column is twice a signed count of `100` and
`000` on the backward rays that run down and west from it. Each ray enters the western wheels, the
moving diagonals `Ld x e j` counted from a site `e`, which settle to periodic words when the row has
a leftmost black cell. Here the rays are cut at a wheel `J`: `eastCharge x e J c n` keeps only the
count on wheels after `J`, and `rest` is what it leaves of the column's balance.

* `prefix_drift`: if wheels `J` and `J + 1` repeat every `P` ticks, `P` even, then in every column
  the rests add up to exactly `±(altSum J - altSum (J + 1))` over every later `2 * P` ticks, where
  `altSum` is the wheel's alternating sum over one period. No left edge is needed.
* `rest_bounded_iff`: their running sum is bounded exactly when the two alternating sums are equal.
* `doubling_window`: where wheel `J` settles to white and wheel `J + 1` is then complemented every
  `p` ticks, `p` positive and even, the cuts at `J`, `J + 1` and `J + 2` leave at most `p + 1` over
  every later window of every column. `doubling_total` bounds what they leave from the start. By
  `strip_window` the charge on the wheels between two doublings is bounded over every later window.
* `exists_doubling`: every row with a leftmost black cell has such wheels beyond any depth, and
  `doubling_early` dates them: a doubling of wheel `J` at clock `p` has settled by tick `J * p`.
* `balance_along`, `balance_slow`: along any choice of doublings `J n` with clocks `p n` and
  `J n * p n = o(n)`, fixed or growing, a column has density one half exactly when its charge after
  the cut is `o(n)`.
* `period_beyond`, `periodic_iff_beyond`: after any wheel `J`, doubling or not, a column is
  eventually periodic exactly when `eastDefect`, its tick-by-tick count on the wheels after `J`, is.
* `problem1_iff_beyond`, `problem2_iff_beyond`: the centre column of the single seed.

These equivalences say where a bias or a period would have to come from. They do not bound the
charge after the cut or exclude its periods, and Problems 1 and 2 stay open.
-/

set_option autoImplicit false

namespace Rule30Submission

/-! ### Carried from the kit, newer than the verifier's commit: the ray identity of Rule30AntitheticGreenAndTauberian
by G. P. J. W. Quint and Gemini, stated here for every row -/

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

theorem nullDefect_natAbs_le_one (x : Int → Bool) (t : Nat) (p : Int) :
    (nullDefect x t p).natAbs ≤ 1 := by
  unfold nullDefect
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> decide

theorem rayDefect_natAbs_le (x : Int → Bool) (m t : Nat) (p : Int) :
    (rayDefect x t p m).natAbs ≤ m := by
  induction m generalizing t p with
  | zero => simp [rayDefect]
  | succ m ih =>
    have one := nullDefect_natAbs_le_one x (t - 1) p
    have rest := ih (t - 1) (p - 1)
    simp only [rayDefect]; omega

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

end Rule30AntitheticGreenAndTauberian

/-! ### Carried from the kit, newer than the verifier's commit: Rule30RootedWhiteReturns -/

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

/-! ### Carried from the kit, newer than the verifier's commit: the descent of
periods and the law after a white diagonal, for any recurrence, from Rule30LeftAntiPeriod. The single-seed laws are by
G. P. J. W. Quint and Gemini -/

namespace Rule30LeftAntiPeriod

/-- Periods pass down the left recurrence: if the driver `b` and the driven `x` have period `Q` from
`s` onward, so does `a`. -/
theorem per_down {a b x : Nat → Bool} {s Q : Nat}
    (step : ∀ t, x (t + 1) = xor (a t) (b t || x t))
    (h1 : ∀ t, s ≤ t → b (t + Q) = b t) (h2 : ∀ t, s ≤ t → x (t + Q) = x t) :
    ∀ t, s ≤ t → a (t + Q) = a t := by
  intro t ht
  have h := step (t + Q)
  rw [show t + Q + 1 = t + 1 + Q by omega, h2 (t + 1) (by omega), h1 t ht, h2 t ht, step t] at h
  revert h
  cases a t <;> cases a (t + Q) <;> cases (b t || x t) <;> decide

/-- If two neighbouring columns of a solution of the left recurrence have period `Q` from `s` onward,
so does every earlier column. -/
theorem per_down_all {b : Nat → Nat → Bool} {s Q : Nat}
    (step : ∀ i t, b (i + 2) (t + 1) = xor (b i t) (b (i + 1) t || b (i + 2) t)) :
    ∀ {m : Nat}, (∀ t, s ≤ t → b m (t + Q) = b m t) →
      (∀ t, s ≤ t → b (m + 1) (t + Q) = b (m + 1) t) →
      ∀ i, i ≤ m + 1 → ∀ t, s ≤ t → b i (t + Q) = b i t
  | 0, h0, h1, i, hi => by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  | m + 1, hm1, hm2, i, hi => by
    rcases (show i ≤ m + 1 ∨ i = m + 2 by omega) with hle | rfl
    · exact per_down_all step (per_down (step m) hm1 hm2) hm1 i hle
    · exact hm2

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

/-! ### Carried from the kit, newer than the verifier's commit: how a clock crosses one wheel, from Rule30ClockReach -/

namespace Rule30ClockReach
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

def Prefix (b : Nat → Nat → Bool) (k T p : Nat) :=
  ∀ i, i ≤ k → PeriodFrom (b i) T p

/-- A nonwhite driver resets within p. A white driver consumes no time. -/
theorem periodStep {b : Nat → Nat → Bool} (law : Recurrence b)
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

end Rule30ClockReach

/-! ### The settled western wheels -/

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals (Recurrence PeriodFrom period_mono period_mul uniform_period Ld_recurrence)
open Rule30AntitheticGreenAndTauberian (spinValP2 altSignP2 altSignP2_natAbs altSignP2_add
  altSignP2_even rayDefect rayDefect_natAbs_le spin_ray)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr sumTo_mul_left natAbs_sumTo_le z sign ones
  signedSum_eq blackCountFor_eq_ones)
open Rule30LeftReset (reset_periodic)
open Rule30LeftAntiPeriod (white_period_or_antiperiodic post_white_complement per_down_all blackCountFor
  HalfDensity halfDensity_center_iff)

/-! ### Sums and signs -/

/-- `f n = o(n)`, in the form used by `Rule30Prize.Problem2`. -/
def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (f n).natAbs ≤ n

theorem spin_not (b : Bool) : spinValP2 (!b) = -spinValP2 b := by cases b <;> rfl

theorem signed_abs (m : Nat) (b : Bool) : (altSignP2 m * spinValP2 b).natAbs = 1 := by
  rw [Int.natAbs_mul, altSignP2_natAbs]; cases b <;> rfl

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]; omega

/-- Any window of a sequence with `h (k + p) = -h k` and values at most one in size sums to
at most `p` in size, whatever its length. -/
theorem anti_window {h : Nat → Int} {p u : Nat} (hp : 0 < p)
    (one : ∀ k, u ≤ k → (h k).natAbs ≤ 1) (anti : ∀ k, u ≤ k → h (k + p) = -h k) (n : Nat) :
    (sumTo (fun i => h (u + i)) n).natAbs ≤ p := by
  have small (m l : Nat) : (sumTo (fun i => h (u + m + i)) l).natAbs ≤ l :=
    natAbs_sumTo_le _ _ fun i => one _ (by omega)
  have flip (l : Nat) : sumTo (fun i => h (u + (p + i))) l = -sumTo (fun i => h (u + i)) l := by
    have e : sumTo (fun i => h (u + (p + i))) l = sumTo (fun i => (-1) * h (u + i)) l :=
      sumTo_congr _ _ _ fun i _ => by
        rw [show u + (p + i) = u + i + p by omega, anti _ (by omega)]; omega
    rw [e, sumTo_mul_left]; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : n ≤ p
    · have := small 0 n
      simp only [Nat.add_zero] at this
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = p + m := ⟨n - p, by omega⟩
    have cut : sumTo (fun i => h (u + i)) (p + m) =
        sumTo (fun i => h (u + i)) p - sumTo (fun i => h (u + i)) m := by
      rw [sumTo_add (fun i => h (u + i)) p m, flip m]; omega
    by_cases lt : m ≤ p
    · obtain ⟨l, rfl⟩ : ∃ l, p = m + l := ⟨p - m, by omega⟩
      have tail := small m l
      have part := sumTo_add (fun i => h (u + i)) m l
      simp only [← Nat.add_assoc] at part
      rw [cut, part]; omega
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

/-! ### The charge after a cut -/

/-- How far the ray from `(t, e + d)` runs before it meets wheel `J` or `J + 1`, where wheel `j`
is the diagonal `e - t + j`. -/
def steps (d : Int) (J t : Nat) : Nat := ((t + d - J) / 2).toNat

/-- The signed count on the ray from tick `t` of column `c`, on wheels after `J` only. -/
def eastDefect (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  rayDefect x t c (steps (c - e) J t)

/-- The charge of column `c` over its first `n` ticks, counted only on wheels after `J`. -/
def eastCharge (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (n : Nat) : Int :=
  sumTo (eastDefect x e J c) n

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

/-- From the start the rests of a column add up to at most the elapsed time, plus a constant for the
ticks at which the ray would leave the past. -/
theorem rest_prefix (x : Int → Bool) (e c : Int) (J n : Nat) :
    (sumTo (rest x e J c) n).natAbs ≤ n + min n (c - e).natAbs * (2 * (c - e).natAbs) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    by_cases early : n < (c - e).natAbs
    · have ray := rayDefect_natAbs_le x (steps (c - e) J n) n c
      have far : steps (c - e) J n ≤ (c - e).natAbs := by unfold steps; omega
      have one : (spinValP2 (evol x n c)).natAbs = 1 := by cases evol x n c <;> rfl
      have now : (rest x e J c n).natAbs ≤ 1 + 2 * (c - e).natAbs := by
        unfold rest eastDefect; omega
      rw [show min (n + 1) (c - e).natAbs = min n (c - e).natAbs + 1 by omega, Nat.add_mul]
      omega
    · have now := rest_abs x e c J n (by omega)
      rw [show min (n + 1) (c - e).natAbs = min n (c - e).natAbs by omega]
      omega

/-- The signed readings of one wheel along the cut, with time offset `K`. -/
def reading (w : Nat → Bool) (K : Int) (k : Nat) : Int := altSignP2 k * spinValP2 (w (k + K).toNat)

/-- Along a column, the rest reads wheels `J` and `J + 1` in turn, each once per tick of its own. -/
theorem window_split (x : Int → Bool) (e c : Int) (J a n : Nat)
    (h : J ≤ a + (c - e)) (h' : (c - e) - J ≤ a) :
    let q := (a + (c - e) - J).toNat
    let K := (J : Int) - (c - e)
    sumTo (fun i => rest x e J c (a + i)) n =
      sumTo (fun i => reading (Ld x e J) K ((q + 1) / 2 + i)) ((q + n + 1) / 2 - (q + 1) / 2) +
      sumTo (fun i => reading (Ld x e (J + 1)) (K + 1) (q / 2 + i)) ((q + n) / 2 - q / 2) := by
  intro q K
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    rw [ih, rest_eq x e c J (a + n) (by omega)]
    have st : steps (c - e) J (a + n) = (q + n) / 2 := by unfold steps; omega
    rw [st]
    by_cases even : (q + n) % 2 = 0
    · rw [show (q + (n + 1) + 1) / 2 - (q + 1) / 2 = (q + n + 1) / 2 - (q + 1) / 2 + 1 by omega,
        show (q + (n + 1)) / 2 - q / 2 = (q + n) / 2 - q / 2 by omega]
      simp only [sumTo]
      have r : reading (Ld x e J) K ((q + 1) / 2 + ((q + n + 1) / 2 - (q + 1) / 2)) =
          altSignP2 ((q + n) / 2) *
            spinValP2 (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show (q + 1) / 2 + ((q + n + 1) / 2 - (q + 1) / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + K).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + (J : Int) = c - ((q + n) / 2 : Nat) by omega]
      omega
    · rw [show (q + (n + 1) + 1) / 2 - (q + 1) / 2 = (q + n + 1) / 2 - (q + 1) / 2 by omega,
        show (q + (n + 1)) / 2 - q / 2 = (q + n) / 2 - q / 2 + 1 by omega]
      simp only [sumTo]
      have r : reading (Ld x e (J + 1)) (K + 1) (q / 2 + ((q + n) / 2 - q / 2)) =
          altSignP2 ((q + n) / 2) *
            spinValP2 (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show q / 2 + ((q + n) / 2 - q / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + (K + 1)).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + ((J + 1 : Nat) : Int) =
            c - ((q + n) / 2 : Nat) by omega]
      omega

/-! ### The exact drift of a cut -/

/-- The alternating sum of a wheel over one period, `Σ (-1)^τ w(τ)` for `S ≤ τ < S + P`. -/
def altSum (w : Nat → Bool) (S P : Nat) : Int :=
  sumTo (fun i => altSignP2 (S + i) * spinValP2 (w (S + i))) P

theorem reading_period {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + P) = reading w K k := by
  unfold reading
  rw [altSignP2_add, altSignP2_even even, Int.mul_one,
    show ((k + P : Nat) + K).toNat = (k + K).toNat + P by omega, per _ (by omega)]

/-- One period of readings is the wheel's alternating sum, up to the sign of the offset. -/
theorem reading_total {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (u : Nat) (hu : S ≤ u + K) :
    sumTo (fun i => reading w K (u + i)) P = altSignP2 K.natAbs * altSum w S P := by
  let g := fun k => altSignP2 k * spinValP2 (w k)
  have gper : ∀ k, S ≤ k → g (k + P) = g k := fun k hk => by
    show altSignP2 (k + P) * spinValP2 (w (k + P)) = altSignP2 k * spinValP2 (w k)
    rw [altSignP2_add, altSignP2_even even, Int.mul_one, per _ hk]
  have base := period_shift gper ((u + K).toNat - S)
  have sign (i : Nat) : altSignP2 (u + i) = altSignP2 K.natAbs * altSignP2 ((u + K).toNat + i) := by
    rw [← altSignP2_add]
    by_cases neg : K < 0
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i by omega]
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i + (K.natAbs + K.natAbs) by omega,
        altSignP2_add (u + i), altSignP2_even (m := K.natAbs + K.natAbs) (by omega), Int.mul_one]
  unfold altSum
  rw [← base, ← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  unfold reading
  rw [sign, Int.mul_assoc, show ((u + i : Nat) + K).toNat = (u + K).toNat + i by omega,
    show S + ((u + K).toNat - S) + i = (u + K).toNat + i by omega]

/-- If wheels `J` and `J + 1` repeat every `P` ticks, `P` even, the rest repeats every `2 * P`. -/
theorem rest_period (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) (t : Nat)
    (ht : 2 * S + J + (c - e).natAbs ≤ t) : rest x e J c (t + 2 * P) = rest x e J c t := by
  obtain ⟨m, hm⟩ : ∃ m, m = steps (c - e) J t := ⟨_, rfl⟩
  have next : steps (c - e) J (t + 2 * P) = m + P := by unfold steps at *; omega
  have site (j : Nat) (hj : (j : Int) = c - e + t - 2 * m) (u : Nat) :
      evol x (t - m + u) (c - m - u) = Ld x e j (t - m + u) := by
    unfold Ld; congr 1; unfold steps at hm; omega
  rw [rest_eq x e c J _ (by omega), rest_eq x e c J t (by omega), next, ← hm, altSignP2_add,
    altSignP2_even even, Int.mul_one, show t + 2 * P - (m + P) = t - m + P by unfold steps at hm; omega,
    show c - ((m + P : Nat) : Int) = c - m - (P : Nat) by omega]
  have now (j : Nat) (hj : (j : Int) = c - e + t - 2 * m) :
      evol x (t - m) (c - m) = Ld x e j (t - m) := by
    have := site j hj 0
    rwa [Nat.add_zero, show c - (m : Int) - ((0 : Nat) : Int) = c - m by omega] at this
  rcases (by unfold steps at hm; omega : (J : Int) = c - e + t - 2 * m ∨
      ((J + 1 : Nat) : Int) = c - e + t - 2 * m) with j | j
  · rw [now _ j, site _ j, h0 _ (by unfold steps at hm; omega)]
  · rw [now _ j, site _ j, h1 _ (by unfold steps at hm; omega)]

/-- The drift law: let wheels `J` and `J + 1` of any row repeat every `P` ticks from tick `S`,
with `P` even. In every column, from an explicit tick, the rests over each `2 * P` ticks add up
to the same amount: up to sign, the difference of the two alternating sums. -/
theorem prefix_drift (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P)
    (a : Nat) (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    sumTo (fun i => rest x e J c (a + i)) (2 * P * n) =
      n * (altSignP2 (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)) := by
  have split := window_split x e c J a (2 * P * n) (by omega) (by omega)
  simp only at split
  have mul : 2 * P * n = P * n + P * n := by rw [Nat.mul_assoc]; omega
  have sgn : altSignP2 ((J : Int) - (c - e)).natAbs = altSignP2 (J + (c - e).natAbs) := by
    obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs = ((J : Int) - (c - e)).natAbs + (m + m) :=
      ⟨(J + (c - e).natAbs - ((J : Int) - (c - e)).natAbs) / 2, by omega⟩
    rw [hm, altSignP2_add, altSignP2_even (m := m + m) (by omega), Int.mul_one]
  have sgn' : altSignP2 ((J : Int) - (c - e) + 1).natAbs = -altSignP2 (J + (c - e).natAbs) := by
    rw [show -altSignP2 (J + (c - e).natAbs) = altSignP2 (J + (c - e).natAbs + 1) from rfl]
    by_cases neg : (J : Int) - (c - e) < 0
    · obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs + 1 =
          ((J : Int) - (c - e) + 1).natAbs + (m + m) :=
        ⟨(J + (c - e).natAbs + 1 - ((J : Int) - (c - e) + 1).natAbs) / 2, by omega⟩
      rw [hm, altSignP2_add, altSignP2_even (m := m + m) (by omega), Int.mul_one]
    · rw [show ((J : Int) - (c - e) + 1).natAbs = ((J : Int) - (c - e)).natAbs + 1 by omega]
      simp only [altSignP2]; rw [sgn]
  rw [split]
  rw [show ((a + (c - e) - J).toNat + 2 * P * n + 1) / 2 - ((a + (c - e) - J).toNat + 1) / 2 =
      P * n by omega,
    show ((a + (c - e) - J).toNat + 2 * P * n) / 2 - (a + (c - e) - J).toNat / 2 = P * n by omega]
  rw [periodic_window (fun k hk => reading_period even h0 k (by omega)),
    periodic_window (fun k hk => reading_period even h1 k (by omega)),
    reading_total even h0 _ (by omega), reading_total even h1 _ (by omega), sgn, sgn']
  rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.mul_neg]; omega

/-- The rests of a cut have a bounded running sum exactly when its two wheels have the same
alternating sum. -/
theorem rest_bounded_iff (x : Int → Bool) (e c : Int) {J S P : Nat} (hP : 0 < P)
    (even : P % 2 = 0) (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) :
    (∃ C, ∀ n, (sumTo (rest x e J c) n).natAbs ≤ C) ↔
      altSum (Ld x e J) S P = altSum (Ld x e (J + 1)) S P := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * S + J + (c - e).natAbs := ⟨_, rfl⟩
  have drift := prefix_drift x e c even h0 h1 a (by omega)
  constructor
  · rintro ⟨C, hC⟩
    apply Classical.byContradiction
    intro ne
    let v := altSignP2 (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)
    have big : 1 ≤ v.natAbs := by
      show 1 ≤ (altSignP2 _ * _).natAbs
      rw [Int.natAbs_mul, altSignP2_natAbs]; omega
    have far := hC (a + 2 * P * (2 * C + 1))
    rw [sumTo_add, drift] at far
    have near := hC a
    have grow : 2 * C + 1 ≤ (((2 * C + 1 : Nat) : Int) * v).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      simpa using Nat.mul_le_mul_left (2 * C + 1) big
    have : (((2 * C + 1 : Nat) : Int) * v).natAbs ≤ 2 * C := by
      show (((2 * C + 1 : Nat) : Int) * (altSignP2 _ * _)).natAbs ≤ 2 * C
      omega
    omega
  · intro eq
    rw [eq] at drift
    simp only [Int.sub_self, Int.mul_zero] at drift
    obtain ⟨M, hM⟩ : ∃ M, M = (c - e).natAbs * (2 * (c - e).natAbs) := ⟨_, rfl⟩
    have start (n : Nat) : (sumTo (rest x e J c) n).natAbs ≤ n + M := by
      have := rest_prefix x e c J n
      have := Nat.mul_le_mul_right (2 * (c - e).natAbs) (Nat.min_le_right n (c - e).natAbs)
      omega
    refine ⟨a + M + 2 * P, fun n => ?_⟩
    by_cases le : n ≤ a
    · have := start n; omega
    have whole := start a
    have cut : n = a + (2 * P * ((n - a) / (2 * P)) + (n - a) % (2 * P)) := by
      rw [Nat.div_add_mod]; omega
    have small : (sumTo (fun i => rest x e J c (a + (2 * P * ((n - a) / (2 * P)) + i)))
        ((n - a) % (2 * P))).natAbs ≤ (n - a) % (2 * P) :=
      natAbs_sumTo_le _ _ fun i => rest_abs x e c J _ (by omega)
    have lt := Nat.mod_lt (n - a) (show 0 < 2 * P by omega)
    rw [cut, sumTo_add, sumTo_add, drift]; omega

/-! ### Period doublings -/

/-- Wheel `J` stays white from tick `S` and wheel `J + 1` is complemented every `p` ticks. -/
def Doubles (x : Int → Bool) (e : Int) (J S p : Nat) : Prop :=
  (∀ t, S ≤ t → Ld x e J t = false) ∧ ∀ t, S ≤ t → Ld x e (J + 1) (t + p) = !Ld x e (J + 1) t

theorem reading_anti {w : Nat → Bool} {S p : Nat} {K : Int} (even : p % 2 = 0)
    (anti : ∀ t, S ≤ t → w (t + p) = !w t) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + p) = -reading w K k := by
  unfold reading
  rw [altSignP2_add, altSignP2_even even, Int.mul_one,
    show ((k + p : Nat) + K).toNat = (k + K).toNat + p by omega, anti _ (by omega), spin_not,
    Int.mul_neg]

theorem reading_still {w : Nat → Bool} {S : Nat} {K : Int} {b : Bool}
    (still : ∀ t, S ≤ t → w t = b) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + 1) = -reading w K k := by
  unfold reading
  rw [still _ (by omega), still _ (by omega)]
  simp only [altSignP2]; rw [Int.neg_mul]

/-- After a doubling the next wheel turns black for good and the one after it repeats the doubled
wheel in the opposite colour, one tick later. -/
theorem after_doubling {x : Int → Bool} {e : Int} {J S p : Nat} (h : Doubles x e J S p) :
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 2) t = true) ∧
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 3) (t + 1) = !Ld x e (J + 1) t) := by
  have law := post_white_complement (Ld_step (x := x) (lo := e) J) (Ld_step (J + 1)) h.1 h.2
  exact ⟨fun t ht => (law t ht).1, fun t ht => (law t ht).2⟩

/-- The rest over a window is at most the sum of what its two wheels can leave. -/
theorem window_bound (x : Int → Bool) (e c : Int) {J T A B : Nat}
    (hA : ∀ (K : Int) (u l : Nat), T ≤ u + K →
      (sumTo (fun i => reading (Ld x e J) K (u + i)) l).natAbs ≤ A)
    (hB : ∀ (K : Int) (u l : Nat), T ≤ u + K →
      (sumTo (fun i => reading (Ld x e (J + 1)) K (u + i)) l).natAbs ≤ B)
    (a : Nat) (ha : 2 * T + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun j => rest x e J c (a + j)) n).natAbs ≤ A + B := by
  have split := window_split x e c J a n (by omega) (by omega)
  simp only at split
  rw [split]
  exact Nat.le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (hA _ _ _ (by omega)) (hB _ _ _ (by omega)))

theorem still_bound {w : Nat → Bool} {T : Nat} {b : Bool} (hw : ∀ t, T ≤ t → w t = b)
    (K : Int) (u l : Nat) (hu : T ≤ u + K) :
    (sumTo (fun i => reading w K (u + i)) l).natAbs ≤ 1 :=
  anti_window (by omega) (fun k _ => by unfold reading; rw [signed_abs]; omega)
    (fun k hk => reading_still hw k (by omega)) l

theorem anti_bound {w : Nat → Bool} {T p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (hw : ∀ t, T ≤ t → w (t + p) = !w t) (K : Int) (u l : Nat) (hu : T ≤ u + K) :
    (sumTo (fun i => reading w K (u + i)) l).natAbs ≤ p :=
  anti_window hp (fun k _ => by unfold reading; rw [signed_abs]; omega)
    (fun k hk => reading_anti even hw k (by omega)) l

/-- Three cuts at every doubling. If wheel `J` settles to white and wheel `J + 1` then changes
colour every `p` ticks, with `p` even, the cuts at `J`, `J + 1` and `J + 2` leave at most `p + 1`,
in every column and over every later window of any length. -/
theorem doubling_window {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun j => rest x e (J + i) c (a + j)) n).natAbs ≤ p + 1 := by
  obtain ⟨black, turn⟩ := after_doubling h
  obtain ⟨white, anti⟩ := h
  have anti' : ∀ t, S + p + 2 ≤ t → Ld x e (J + 3) (t + p) = !Ld x e (J + 3) t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + p = s + p + 1 by omega, turn _ (by omega), turn _ (by omega),
      anti _ (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have := window_bound x e c (T := S) (still_bound white) (anti_bound hp even anti) a (by omega) n
    simp only [Nat.add_zero]; omega
  · exact window_bound x e c (T := S + p + 2)
      (anti_bound hp even fun t ht => anti t (by omega))
      (still_bound fun t ht => black t (by omega)) a (by omega) n
  · have := window_bound x e c (J := J + 2) (T := S + p + 2)
      (still_bound fun t ht => black t (by omega)) (anti_bound hp even anti') a (by omega) n
    omega

/-- The strip between two doublings. Over every later window of every column the charge on the
wheels between a cut at one doubling and a cut at another is bounded by the two clocks alone,
however far apart the doublings are. -/
theorem strip_window {x : Int → Bool} {e : Int} {J S p K U q : Nat} (hp : 0 < p)
    (even : p % 2 = 0) (h : Doubles x e J S p) (hq : 0 < q) (even' : q % 2 = 0) (h' : Doubles x e K U q)
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (c : Int) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (ha' : 2 * (U + q + 3) + K + (c - e).natAbs ≤ a)
    (n : Nat) :
    2 * (sumTo (fun k =>
      eastDefect x e (J + i) c (a + k) - eastDefect x e (K + j) c (a + k)) n).natAbs ≤ p + q + 2 := by
  have one := doubling_window hp even h hi c a ha n
  have two := doubling_window hq even' h' hj c a ha' n
  have parts := sumTo_sub (fun k => rest x e (K + j) c (a + k)) (fun k => rest x e (J + i) c (a + k)) n
  rw [sumTo_congr _ (fun k => 2 * (eastDefect x e (J + i) c (a + k) - eastDefect x e (K + j) c (a + k)))
    n (fun k _ => by unfold rest; omega), sumTo_mul_left] at parts
  omega

/-- Every row with a leftmost black cell has a doubling after any wheel, at an even clock. -/
theorem exists_doubling {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (N : Nat) : ∃ J S r, N ≤ J ∧ Doubles x e J S (2 ^ (r + 1)) := by
  have law := Ld_recurrence west
  let P := 2 ^ (N + 1)
  have hP : 0 < P := Nat.two_pow_pos _
  let Settled := fun j => ∃ T, PeriodFrom (Ld x e j) T P
  have early : ∀ j, j ≤ N + 1 → Settled j := by
    intro j hj
    refine ⟨2 ^ j - 1, fun t ht => ?_⟩
    have h := period_mul
      (uniform_period law j) (2 ^ (N + 1 - j)) t ht
    rwa [← Nat.pow_add, show N + 1 - j + j = N + 1 by omega] at h
  have edge : ∀ t, Ld x e 0 t = true := by
    intro t
    induction t with
    | zero => unfold Ld; simpa [evol] using root
    | succ t ih => rw [law.1, ih]
  have fails : ∃ j, ¬Settled j := by
    apply Classical.byContradiction
    intro none
    have all : ∀ j, Settled j := fun j => Classical.byContradiction fun h => none ⟨j, h⟩
    have common : ∀ m, ∃ T, ∀ j, j ≤ m → PeriodFrom (Ld x e j) T P := by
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
    obtain ⟨T, hT⟩ := common (2 ^ P * 2 ^ P + 1)
    have shifted : Recurrence (fun j t => Ld x e j (t + T)) :=
      ⟨fun t => by simpa only [Nat.add_right_comm] using law.1 (t + T),
        fun t => by simpa only [Nat.add_right_comm] using law.2.1 (t + T),
        fun i t => by simpa only [Nat.add_right_comm] using law.2.2 i (t + T)⟩
    obtain ⟨j, hj, bad⟩ := Rule30RootedWhiteReturns.escapes_clock shifted (edge _) hP
    exact bad fun t _ => by simpa only [Nat.add_right_comm] using hT j hj (t + T) (by omega)
  obtain ⟨j, hj⟩ := fails
  obtain ⟨k, hk, ⟨T, h0⟩, ⟨U, h1⟩, h2⟩ :=
    Rule30LeftAntiPeriod.exists_step_break (early 0 (by omega)) (early 1 (by omega)) hj
  have deep : N ≤ k + 1 := by
    apply Nat.le_of_not_lt
    intro lt
    exact h2 (early (k + 2) (by omega))
  have per0 := period_mono h0 (Nat.le_max_left T U)
  have per1 := period_mono h1 (Nat.le_max_right T U)
  have white : ∀ t, max T U ≤ t → Ld x e (k + 1) t = false := by
    intro t ht
    cases b : Ld x e (k + 1) t with
    | false => rfl
    | true => exact absurd ⟨t + 1, reset_periodic (Ld_step k) per0 per1 ht b⟩ h2
  refine ⟨k + 1, max T U, N, deep, white, ?_⟩
  rcases white_period_or_antiperiodic (Ld_step k) per0 white with h | h
  · exact absurd ⟨_, h⟩ h2
  · exact h

/-- A doubling of wheel `J` at clock `p` has settled by tick `J * p`. Run backwards, the recurrence
gives every wheel up to `J` the period `p`; run forwards, each of them takes it up within `p` ticks
of the one before. -/
theorem doubling_early {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) {J S p : Nat}
    (hp : 0 < p) (h : Doubles x e J S p) : 0 < J ∧ Doubles x e J (J * p) p := by
  obtain ⟨white, anti⟩ := h
  have law := Ld_recurrence west
  have fixed (n t : Nat) : Ld x e 0 (t + n) = Ld x e 0 t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, law.1, ih]
  have first (n t : Nat) (ht : 1 ≤ t) : Ld x e 1 (t + n) = Ld x e 1 t := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, law.2.1, ih, law.2.1, show s + 1 + n = s + (1 + n) by omega, fixed]
      cases Ld x e 0 s <;> simp
  match J with
  | 0 =>
    have a := anti (S + 1) (by omega)
    rw [first p _ (by omega)] at a
    cases b : Ld x e 1 (S + 1) <;> simp [b] at a
  | k + 1 =>
    have per : PeriodFrom (Ld x e (k + 1)) S p := fun t ht => by
      rw [white _ (by omega), white t ht]
    have before : PeriodFrom (Ld x e k) S p := by
      have back (t : Nat) (ht : S ≤ t) :
          Ld x e k t = xor (Ld x e (k + 2) (t + 1)) (Ld x e (k + 2) t) := by
        rw [law.2.2, white t ht]; cases Ld x e k t <;> cases Ld x e (k + 2) t <;> rfl
      intro t ht
      rw [back _ (by omega), back t ht, show t + p + 1 = t + 1 + p by omega, anti _ (by omega),
        anti t ht]
      cases Ld x e (k + 2) (t + 1) <;> cases Ld x e (k + 2) t <;> rfl
    have all := per_down_all law.2.2 before per
    have settled (m : Nat) (hm : m ≤ k) :
        Rule30ClockReach.Prefix (Ld x e) (m + 1) ((m + 1) * p) p := by
      induction m with
      | zero =>
        intro i hi t ht
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact fixed p t
        · exact first p t (by omega)
      | succ m ih =>
        rw [Nat.succ_mul (m + 1)]
        exact Rule30ClockReach.periodStep law (by omega) hp (ih (by omega)) ⟨S, all _ (by omega)⟩
    have early := settled k (Nat.le_refl k)
    have still (t : Nat) (ht : (k + 1) * p ≤ t) : Ld x e (k + 1) t = false := by
      have := Nat.le_mul_of_pos_right S hp
      rw [← period_mul (early _ (Nat.le_refl _)) S t ht]; exact white _ (by omega)
    refine ⟨by omega, still, ?_⟩
    rcases white_period_or_antiperiodic (law.2.2 k) (early k (by omega)) still with h | h
    · have a := anti (S + (k + 1) * p) (by omega)
      rw [h _ (by omega)] at a
      cases b : Ld x e (k + 2) (S + (k + 1) * p) <;> simp [b] at a
    · exact h

/-! ### Column densities -/

theorem black_total (f : Nat → Bool) (n : Nat) :
    2 * (blackCountFor f n : Int) - n = sumTo (fun t => spinValP2 (f t)) n := by
  have flip : sumTo (fun t => spinValP2 (f t)) n = sumTo (fun t => (-1) * z f t) n :=
    sumTo_congr _ _ _ fun i _ => by unfold z sign spinValP2; cases f i <;> decide
  have count : sumTo (z f) n = n - 2 * (ones f n : Int) := signedSum_eq f n
  rw [flip, sumTo_mul_left, count, blackCountFor_eq_ones]; omega

theorem rest_total (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (n : Nat) :
    sumTo (rest x e J c) n =
      2 * (blackCountFor (fun t => evol x t c) n : Int) - n - 2 * eastCharge x e J c n := by
  rw [black_total, eastCharge, ← sumTo_mul_left 2, ← sumTo_sub]; rfl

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

/-- What a doubling leaves of a column's balance from tick zero on. The bound uses only the date `S`
and clock `p` of the doubling, its wheel `J` and the distance of the column from the edge. -/
theorem doubling_total {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) (n : Nat) :
    (2 * (blackCountFor (fun t => evol x t c) n : Int) - n - 2 * eastCharge x e (J + i) c n).natAbs ≤
      2 * S + 3 * p + J + 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (S + p + 3) + J + (c - e).natAbs := ⟨_, rfl⟩
  have early (m : Nat) := Nat.le_trans (rest_prefix x e c (J + i) m) (Nat.add_le_add_left
    (Nat.mul_le_mul_right (2 * (c - e).natAbs) (Nat.min_le_right m (c - e).natAbs)) m)
  rw [← rest_total]
  by_cases le : n ≤ a
  · have := early n; omega
  · have first := early a
    have later := doubling_window hp even h hi c a (by omega) (n - a)
    have parts := sumTo_add (rest x e (J + i) c) a (n - a)
    rw [show a + (n - a) = n by omega] at parts
    omega

/-- Balance lives beyond the cuts. Along any choice of doublings, fixed or changing with `n`, whose
date, clock and wheel are together `o(n)`, a column has density one half exactly when its charge on
the wheels after the cut is `o(n)`. -/
theorem balance_along {x : Int → Bool} {e : Int} {J S p : Nat → Nat}
    (clock : ∀ n, 0 < p n ∧ p n % 2 = 0) (h : ∀ n, Doubles x e (J n) (S n) (p n))
    (slow : Sublinear fun n => ((S n + p n + J n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) (c : Int) :
    HalfDensity (fun t => evol x t c) ↔ Sublinear fun n => eastCharge x e (J n + i) c n := by
  refine sublinear_iff (fun n => rfl) fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M, M = 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := slow (6 * k) (by omega)
  refine ⟨max N (2 * (k * M)), fun n hn => ?_⟩
  have s := hN n (by omega)
  have t := Nat.mul_le_mul_left k (doubling_total (clock n).1 (clock n).2 (h n) hi c n)
  have u : k * (2 * S n + 3 * p n + J n + 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs)) ≤
      k * (3 * (S n + p n + J n) + M) := Nat.mul_le_mul_left k (by omega)
  rw [Int.natAbs_natCast, Nat.mul_assoc, show 6 * (k * (S n + p n + J n)) =
    2 * (k * (3 * (S n + p n + J n))) by rw [Nat.mul_left_comm k 3]; omega] at s
  have v : k * (3 * (S n + p n + J n) + M) = k * (3 * (S n + p n + J n)) + k * M := Nat.mul_add _ _ _
  have w : 2 * (k * M) ≤ n := by omega
  exact (by omega : ∀ {a b c d m : Nat}, a ≤ b → b ≤ c → c = d + m → 2 * d ≤ n → 2 * m ≤ n → a ≤ n)
    t u v s w

/-- The dates of `doubling_early` make `J n * p n = o(n)` enough, on every row that is white to the
left of the site the wheels are counted from. -/
theorem balance_slow {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) {J p : Nat → Nat}
    (clock : ∀ n, 0 < p n ∧ p n % 2 = 0) (h : ∀ n, ∃ S, Doubles x e (J n) S (p n))
    (slow : Sublinear fun n => ((J n * p n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) (c : Int) :
    HalfDensity (fun t => evol x t c) ↔ Sublinear fun n => eastCharge x e (J n + i) c n := by
  have early (n : Nat) := (h n).elim fun _ d => doubling_early west (clock n).1 d
  refine balance_along clock (fun n => (early n).2) (fun k hk => ?_) hi c
  obtain ⟨N, hN⟩ := slow (3 * k) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have s := hN n hn
  have wheel := Nat.le_mul_of_pos_right (J n) (clock n).1
  have tick := Nat.le_mul_of_pos_left (p n) (early n).1
  have t : k * (J n * p n + p n + J n) ≤ k * (3 * (J n * p n)) := Nat.mul_le_mul_left k (by omega)
  rw [Int.natAbs_natCast, Nat.mul_assoc, ← Nat.mul_left_comm] at s
  rw [Int.natAbs_natCast]
  exact Nat.le_trans t s

/-! ### Periods of a column -/

/-- Periods live beyond the cut too. If wheels `J` and `J + 1` repeat every `P` ticks, `P` even, a
column has a period divisible by `2 * P` from a late tick on exactly when its count on the wheels
after `J`, read tick by tick, has that period from the same tick on. -/
theorem period_beyond (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) (k T : Nat)
    (hT : 2 * S + J + (c - e).natAbs ≤ T) :
    (∀ t, T ≤ t → evol x (t + 2 * P * k) c = evol x t c) ↔
      ∀ t, T ≤ t → eastDefect x e J c (t + 2 * P * k) = eastDefect x e J c t := by
  have same (t : Nat) (ht : T ≤ t) : rest x e J c (t + 2 * P * k) = rest x e J c t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, rest_period x e c even h0 h1 _ (by omega), ih]
  constructor
  · intro h t ht
    have := same t ht
    unfold rest at this; rw [h t ht] at this; omega
  · intro h t ht
    have := same t ht
    unfold rest at this; rw [h t ht] at this
    cases a : evol x (t + 2 * P * k) c <;> cases b : evol x t c <;> simp [a, b, spinValP2] at this ⊢ <;>
      omega

/-- On a row that is white to the left of `e`, and after every wheel `J`, a column is eventually
periodic exactly when its tick-by-tick count on the wheels after `J` is. -/
theorem periodic_iff_beyond {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) (J : Nat)
    (c : Int) : EventuallyPeriodic (fun t => evol x t c) ↔
      ∃ T p, 0 < p ∧ ∀ t, T ≤ t → eastDefect x e J c (t + p) = eastDefect x e J c t := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (J + 1) := ⟨_, rfl⟩
  have law := Ld_recurrence west
  have half : 2 ^ (J + 1) = 2 ^ J * 2 := Nat.pow_succ 2 J
  have pos := Nat.two_pow_pos J
  have h1 : PeriodFrom (Ld x e (J + 1)) P P := by
    rw [hP]; exact period_mono (uniform_period law (J + 1)) (by omega)
  have h0 : PeriodFrom (Ld x e J) P P := fun t ht => by
    have := period_mul (uniform_period law J) 2 t (by omega)
    rwa [show 2 * 2 ^ J = P by omega] at this
  have many {α : Type} {g : Nat → α} {T p : Nat} (h : ∀ t, T ≤ t → g (t + p) = g t) (m t : Nat)
      (ht : T ≤ t) : g (t + m * p) = g t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
  constructor
  · rintro ⟨T, p, hp, h⟩
    refine ⟨max T (2 * P + J + (c - e).natAbs), 2 * P * p, Nat.mul_pos (by omega) hp, ?_⟩
    exact (period_beyond x e c (by omega) h0 h1 p _ (by omega)).mp fun t ht =>
      many (g := fun t => evol x t c) h (2 * P) t (by omega)
  · rintro ⟨T, p, hp, h⟩
    refine ⟨max T (2 * P + J + (c - e).natAbs), 2 * P * p, Nat.mul_pos (by omega) hp, ?_⟩
    exact (period_beyond x e c (by omega) h0 h1 p _ (by omega)).mpr fun t ht =>
      many h (2 * P) t (by omega)

/-! ### Problems 1 and 2 -/

theorem seed_west (p : Int) (h : p < 0) : seed p = false := by simp [seed]; omega

theorem center_eq : (fun t => evol seed t 0) = center := funext fun t => evol_seed t 0

/-- Problem 1 beyond any wheel. For every `J`, the centre column of the single seed is eventually
periodic exactly when its tick-by-tick count on the wheels after `J` is. -/
theorem problem1_iff_beyond (J : Nat) :
    Problem1 ↔
      ¬ ∃ T p, 0 < p ∧ ∀ t, T ≤ t → eastDefect seed 0 J 0 (t + p) = eastDefect seed 0 J 0 t := by
  rw [← periodic_iff_beyond seed_west J 0, center_eq]; rfl

/-- Problem 2 beyond the settled edge. For the wheels of the single seed and any choice of doublings
`J n` at clocks `p n` with `J n * p n = o(n)`, Problem 2 is the statement that the centre's charge
after the cut is `o(n)`. A constant `J` is allowed, and `exists_doubling` gives doublings beyond any
wheel. -/
theorem problem2_iff_beyond {J p : Nat → Nat} (clock : ∀ n, 0 < p n ∧ p n % 2 = 0)
    (h : ∀ n, ∃ S, Doubles seed 0 (J n) S (p n))
    (slow : Sublinear fun n => ((J n * p n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) :
    Problem2 ↔ Sublinear fun n => eastCharge seed 0 (J n + i) 0 n := by
  rw [← halfDensity_center_iff, ← center_eq]
  exact balance_slow seed_west clock h slow hi 0

end Rule30Submission
