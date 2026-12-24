import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

/-!
# The charge of the settled western wheels in a column's black–white balance

Write black as `+1` and white as `-1`. One tick of Rule 30 gives
`σ(t + 1, p) + σ(t, p - 1) = 2 * (1 at 100, -1 at 000)`, the additive Green identity of
`Rule30AntitheticGreenAndTauberian`, so the balance of a column is twice a signed count of `100`
and `000` on the backward rays that run down and west from it. Each ray enters the western wheels,
the moving diagonals `Ld x e j` counted from a site `e`, which settle to periodic words when the
row has a leftmost black cell. Here the rays are cut at a wheel `J`: `eastCharge x e J c n` keeps
only the count on wheels after `J`, and `rest` is what it leaves of the column's balance.

* `prefix_drift`: if wheels `J` and `J + 1` repeat every `P` ticks, `P` even, then in every column
  the rest grows by exactly `±(altSum J - altSum (J + 1))` every `2 * P` ticks, where `altSum` is
  the wheel's alternating sum over one period. No left edge is needed.
* `rest_bounded_iff`: the rest is bounded exactly when the two alternating sums are equal.
* `doubling_window`: where wheel `J` settles to white and wheel `J + 1` then changes colour every
  `p` ticks, `p` even, the cuts at `J`, `J + 1` and `J + 2` leave at most `p + 1` over every later
  window of every column.
* `balance_beyond`, `balance_growing`: every row with a leftmost black cell has such cuts beyond
  any wheel. At each one, and along one growing choice of cuts, a column has density one half
  exactly when its charge on the wheels after the cut is `o(n)`.
* `problem2_iff_beyond`: the centre column of the single seed.

These equivalences say where a bias would have to come from. They do not bound the charge after
the cut, and Problem 2 stays open.
-/

namespace Rule30Submission

/-! ### Carried from the catalogue module Rule30RootedWhiteReturns, newer than this commit -/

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

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals (Recurrence PeriodFrom period_mono Ld_recurrence)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr sumTo_mul_left)
open Rule30LeftReset (reset_periodic)
open Rule30LeftAntiPeriod (white_period_or_antiperiodic blackCountFor blackCountFor_succ
  HalfDensity halfDensity_center_iff)

/-! ### Sums and signs -/

/-- `+1` for black, `-1` for white. -/
def spin (b : Bool) : Int := if b then 1 else -1

/-- `(-1)^m`. -/
def alt : Nat → Int
  | 0 => 1
  | m + 1 => -alt m

/-- `f n = o(n)`, in the form used by `Rule30Prize.Problem2`. -/
def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (f n).natAbs ≤ n

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> rfl

theorem alt_or (m : Nat) : alt m = 1 ∨ alt m = -1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih => rcases ih with h | h <;> simp [alt, h]

theorem alt_add (m n : Nat) : alt (m + n) = alt m * alt n := by
  induction n with
  | zero => simp [alt]
  | succ n ih => rw [← Nat.add_assoc]; simp only [alt]; rw [ih, Int.mul_neg]

theorem alt_even {p : Nat} (even : p % 2 = 0) : alt p = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + k := ⟨p / 2, by omega⟩
  rw [alt_add]; rcases alt_or k with h | h <;> rw [h] <;> rfl

theorem signed_abs (m : Nat) (b : Bool) : (alt m * spin b).natAbs = 1 := by
  rcases alt_or m with h | h <;> cases b <;> rw [h] <;> rfl

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]; omega

theorem sumTo_abs {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → (f i).natAbs ≤ 1) :
    (sumTo f n).natAbs ≤ n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

/-- Any window of a sequence with `h (k + p) = -h k` and values at most one in size sums to
at most `p` in size, whatever its length. -/
theorem anti_window {h : Nat → Int} {p u : Nat} (hp : 0 < p)
    (one : ∀ k, u ≤ k → (h k).natAbs ≤ 1) (anti : ∀ k, u ≤ k → h (k + p) = -h k) (n : Nat) :
    (sumTo (fun i => h (u + i)) n).natAbs ≤ p := by
  have small (m l : Nat) : (sumTo (fun i => h (u + m + i)) l).natAbs ≤ l :=
    sumTo_abs fun i _ => one _ (by omega)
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
    rw [Nat.mul_succ, sumTo_add, ih, sumTo_congr _ _ _ (fun i _ => back n i), Int.natCast_add, Int.add_mul]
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

/-! ### The signed charge along a backward ray -/

/-- `+1` where the row reads `100`, `-1` where it reads `000`, else `0`; the middle cell is `p`. -/
def nullDefect (x : Int → Bool) (t : Nat) (p : Int) : Int :=
  (if evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then 1 else 0) -
  (if !evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then 1 else 0)

/-- The alternating sum of `nullDefect` over the `m` cells
`(t - 1, p), (t - 2, p - 1), ..., (t - m, p - m + 1)`, starting with a plus. -/
def rayDefect (x : Int → Bool) : Nat → Int → Nat → Int
  | _, _, 0 => 0
  | t, p, m + 1 => nullDefect x (t - 1) p - rayDefect x (t - 1) (p - 1) m

theorem spin_step (x : Int → Bool) (t : Nat) (p : Int) :
    spin (evol x (t + 1) p) + spin (evol x t (p - 1)) = 2 * nullDefect x t p := by
  rw [show evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) from rfl]
  unfold nullDefect
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> decide

theorem spin_ray (x : Int → Bool) (m t : Nat) (p : Int) (h : m ≤ t) :
    spin (evol x t p) = alt m * spin (evol x (t - m) (p - m)) + 2 * rayDefect x t p m := by
  induction m generalizing t p with
  | zero => simp [alt, rayDefect]
  | succ m ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have one := spin_step x s p
    have rest := ih s (p - 1) (by omega)
    simp only [alt, rayDefect, Nat.add_sub_cancel]
    rw [show s + 1 - (m + 1) = s - m by omega,
      show p - ((m + 1 : Nat) : Int) = p - 1 - (m : Int) by omega, Int.neg_mul]
    omega

/-- How far the ray from `(t, e + d)` runs before it meets wheel `J` or `J + 1`, where wheel `j`
is the diagonal `e - t + j`. -/
def steps (d : Int) (J t : Nat) : Nat := ((t + d - J) / 2).toNat

/-- The charge of column `c` over its first `n` ticks, counted only on wheels after `J`. -/
def eastCharge (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (n : Nat) : Int :=
  sumTo (fun t => rayDefect x t c (steps (c - e) J t)) n

/-- What the charge on wheels after `J` leaves of the reading of column `c` at tick `t`. -/
def rest (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  spin (evol x t c) - 2 * rayDefect x t c (steps (c - e) J t)

/-- The rest is one signed reading of wheel `J` or `J + 1`. -/
theorem rest_eq (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    rest x e J c t =
      alt (steps (c - e) J t) * spin (evol x (t - steps (c - e) J t) (c - steps (c - e) J t)) := by
  have := spin_ray x (steps (c - e) J t) t c (by unfold steps; omega)
  unfold rest; omega

theorem rest_abs (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    (rest x e J c t).natAbs ≤ 1 := by
  rw [rest_eq x e c J t h, signed_abs]; omega

/-- The signed readings of one wheel along the cut, with time offset `K`. -/
def reading (w : Nat → Bool) (K : Int) (k : Nat) : Int := alt k * spin (w (k + K).toNat)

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
          alt ((q + n) / 2) * spin (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show (q + 1) / 2 + ((q + n + 1) / 2 - (q + 1) / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + K).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + (J : Int) = c - ((q + n) / 2 : Nat) by omega]
      omega
    · rw [show (q + (n + 1) + 1) / 2 - (q + 1) / 2 = (q + n + 1) / 2 - (q + 1) / 2 by omega,
        show (q + (n + 1)) / 2 - q / 2 = (q + n) / 2 - q / 2 + 1 by omega]
      simp only [sumTo]
      have r : reading (Ld x e (J + 1)) (K + 1) (q / 2 + ((q + n) / 2 - q / 2)) =
          alt ((q + n) / 2) * spin (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show q / 2 + ((q + n) / 2 - q / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + (K + 1)).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + ((J + 1 : Nat) : Int) =
            c - ((q + n) / 2 : Nat) by omega]
      omega

/-! ### The exact drift of a cut -/

/-- The alternating sum of a wheel over one period, `Σ (-1)^τ w(τ)` for `S ≤ τ < S + P`. -/
def altSum (w : Nat → Bool) (S P : Nat) : Int := sumTo (fun i => alt (S + i) * spin (w (S + i))) P

theorem reading_period {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + P) = reading w K k := by
  unfold reading
  rw [alt_add, alt_even even, Int.mul_one,
    show ((k + P : Nat) + K).toNat = (k + K).toNat + P by omega, per _ (by omega)]

/-- One period of readings is the wheel's alternating sum, up to the sign of the offset. -/
theorem reading_total {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (u : Nat) (hu : S ≤ u + K) :
    sumTo (fun i => reading w K (u + i)) P = alt K.natAbs * altSum w S P := by
  let g := fun k => alt k * spin (w k)
  have gper : ∀ k, S ≤ k → g (k + P) = g k := fun k hk => by
    show alt (k + P) * spin (w (k + P)) = alt k * spin (w k)
    rw [alt_add, alt_even even, Int.mul_one, per _ hk]
  have base := period_shift gper ((u + K).toNat - S)
  have sign (i : Nat) : alt (u + i) = alt K.natAbs * alt ((u + K).toNat + i) := by
    rw [← alt_add]
    by_cases neg : K < 0
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i by omega]
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i + (K.natAbs + K.natAbs) by omega,
        alt_add (u + i), alt_even (p := K.natAbs + K.natAbs) (by omega), Int.mul_one]
  unfold altSum
  rw [← base, ← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  unfold reading
  rw [sign, Int.mul_assoc, show ((u + i : Nat) + K).toNat = (u + K).toNat + i by omega,
    show S + ((u + K).toNat - S) + i = (u + K).toNat + i by omega]

/-- The drift law: let wheels `J` and `J + 1` of any row repeat every `P` ticks from tick `S`,
with `P` even. In every column, from an explicit tick, each `2 * P` ticks leave the same rest: the
difference of the two alternating sums. -/
theorem prefix_drift (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P)
    (a : Nat) (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    sumTo (fun i => rest x e J c (a + i)) (2 * P * n) =
      n * (alt (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)) := by
  have split := window_split x e c J a (2 * P * n) (by omega) (by omega)
  simp only at split
  have mul : 2 * P * n = P * n + P * n := by rw [Nat.mul_assoc]; omega
  have sgn : alt ((J : Int) - (c - e)).natAbs = alt (J + (c - e).natAbs) := by
    obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs = ((J : Int) - (c - e)).natAbs + (m + m) :=
      ⟨(J + (c - e).natAbs - ((J : Int) - (c - e)).natAbs) / 2, by omega⟩
    rw [hm, alt_add, alt_even (p := m + m) (by omega), Int.mul_one]
  have sgn' : alt ((J : Int) - (c - e) + 1).natAbs = -alt (J + (c - e).natAbs) := by
    rw [show -alt (J + (c - e).natAbs) = alt (J + (c - e).natAbs + 1) from rfl]
    by_cases neg : (J : Int) - (c - e) < 0
    · obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs + 1 =
          ((J : Int) - (c - e) + 1).natAbs + (m + m) :=
        ⟨(J + (c - e).natAbs + 1 - ((J : Int) - (c - e) + 1).natAbs) / 2, by omega⟩
      rw [hm, alt_add, alt_even (p := m + m) (by omega), Int.mul_one]
    · rw [show ((J : Int) - (c - e) + 1).natAbs = ((J : Int) - (c - e)).natAbs + 1 by omega]
      simp only [alt]; rw [sgn]
  rw [split]
  rw [show ((a + (c - e) - J).toNat + 2 * P * n + 1) / 2 - ((a + (c - e) - J).toNat + 1) / 2 =
      P * n by omega,
    show ((a + (c - e) - J).toNat + 2 * P * n) / 2 - (a + (c - e) - J).toNat / 2 = P * n by omega]
  rw [periodic_window (fun k hk => reading_period even h0 k (by omega)),
    periodic_window (fun k hk => reading_period even h1 k (by omega)),
    reading_total even h0 _ (by omega), reading_total even h1 _ (by omega), sgn, sgn']
  rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.mul_neg]; omega

/-- A cut leaves a bounded rest exactly when its two wheels have the same alternating sum. -/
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
    let v := alt (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)
    have big : 1 ≤ v.natAbs := by
      show 1 ≤ (alt _ * _).natAbs
      rcases alt_or (J + (c - e).natAbs) with s | s <;> rw [s] <;> omega
    have far := hC (a + 2 * P * (2 * C + 1))
    rw [sumTo_add, drift] at far
    have near := hC a
    have grow : 2 * C + 1 ≤ (((2 * C + 1 : Nat) : Int) * v).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      simpa using Nat.mul_le_mul_left (2 * C + 1) big
    have : (((2 * C + 1 : Nat) : Int) * v).natAbs ≤ 2 * C := by
      show (((2 * C + 1 : Nat) : Int) * (alt _ * _)).natAbs ≤ 2 * C
      omega
    omega
  · intro eq
    rw [eq] at drift
    simp only [Int.sub_self, Int.mul_zero] at drift
    have start : ∀ n, n ≤ a → (sumTo (rest x e J c) n).natAbs ≤
        (sumTo (fun i => (rest x e J c i).natAbs) a).natAbs := by
      have mono (n : Nat) : 0 ≤ sumTo (fun i => ((rest x e J c i).natAbs : Int)) n ∧
          (sumTo (rest x e J c) n).natAbs ≤ sumTo (fun i => ((rest x e J c i).natAbs : Int)) n := by
        induction n with
        | zero => simp [sumTo]
        | succ n ih => simp only [sumTo]; omega
      intro n hn
      have step := sumTo_add (fun i => ((rest x e J c i).natAbs : Int)) n (a - n)
      rw [show n + (a - n) = a by omega] at step
      have pos : 0 ≤ sumTo (fun i => ((rest x e J c (n + i)).natAbs : Int)) (a - n) := by
        generalize a - n = l
        induction l with
        | zero => simp [sumTo]
        | succ l ih => simp only [sumTo]; omega
      have := mono n
      omega
    refine ⟨(sumTo (fun i => (rest x e J c i).natAbs) a).natAbs + 2 * P, fun n => ?_⟩
    by_cases le : n ≤ a
    · have := start n le; omega
    have whole := start a (Nat.le_refl _)
    have cut : n = a + (2 * P * ((n - a) / (2 * P)) + (n - a) % (2 * P)) := by
      rw [Nat.div_add_mod]; omega
    have small : (sumTo (fun i => rest x e J c (a + (2 * P * ((n - a) / (2 * P)) + i)))
        ((n - a) % (2 * P))).natAbs ≤ (n - a) % (2 * P) :=
      sumTo_abs fun i _ => rest_abs x e c J _ (by omega)
    have lt := Nat.mod_lt (n - a) (show 0 < 2 * P by omega)
    rw [cut, sumTo_add, sumTo_add, drift]; omega

/-! ### Period doublings -/

/-- Wheel `J` stays white from tick `S` and wheel `J + 1` changes colour every `p` ticks. -/
def Doubles (x : Int → Bool) (e : Int) (J S p : Nat) : Prop :=
  (∀ t, S ≤ t → Ld x e J t = false) ∧ ∀ t, S ≤ t → Ld x e (J + 1) (t + p) = !Ld x e (J + 1) t

theorem reading_anti {w : Nat → Bool} {S p : Nat} {K : Int} (even : p % 2 = 0)
    (anti : ∀ t, S ≤ t → w (t + p) = !w t) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + p) = -reading w K k := by
  unfold reading
  rw [alt_add, alt_even even, Int.mul_one,
    show ((k + p : Nat) + K).toNat = (k + K).toNat + p by omega, anti _ (by omega), spin_not,
    Int.mul_neg]

theorem reading_still {w : Nat → Bool} {S : Nat} {K : Int} {b : Bool}
    (still : ∀ t, S ≤ t → w t = b) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + 1) = -reading w K k := by
  unfold reading
  rw [still _ (by omega), still _ (by omega)]
  simp only [alt]; rw [Int.neg_mul]

/-- After a doubling the next wheel turns black for good and the one after it repeats the doubled
wheel in the opposite colour, one tick later. -/
theorem after_doubling {x : Int → Bool} {e : Int} {J S p : Nat} (h : Doubles x e J S p) :
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 2) t = true) ∧
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 3) (t + 1) = !Ld x e (J + 1) t) := by
  obtain ⟨white, anti⟩ := h
  have hit : ∃ t, S ≤ t ∧ t ≤ S + p ∧ Ld x e (J + 1) t = true := by
    cases b : Ld x e (J + 1) S with
    | true => exact ⟨S, by omega, by omega, b⟩
    | false => exact ⟨S + p, by omega, by omega, by rw [anti S (by omega), b]; rfl⟩
  obtain ⟨s, lo, hi, black⟩ := hit
  have stay : ∀ n, Ld x e (J + 2) (s + 1 + n) = true := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, Ld_step, white s lo, black]; rfl
    | succ n ih =>
      rw [show s + 1 + (n + 1) = s + 1 + n + 1 by omega, Ld_step, white _ (by omega), ih]
      cases Ld x e (J + 1) (s + 1 + n) <;> rfl
  have solid : ∀ t, S + p + 1 ≤ t → Ld x e (J + 2) t = true := fun t ht => by
    have := stay (t - (s + 1))
    rwa [show s + 1 + (t - (s + 1)) = t by omega] at this
  refine ⟨solid, fun t ht => ?_⟩
  rw [show J + 3 = J + 1 + 2 by omega, Ld_step, solid t ht]
  cases Ld x e (J + 1) t <;> rfl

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
    have h := Rule30AgedLeftDiagonals.period_mul
      (Rule30AgedLeftDiagonals.uniform_period law j) (2 ^ (N + 1 - j)) t ht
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

/-! ### Column densities -/

theorem black_total (f : Nat → Bool) (n : Nat) :
    2 * (blackCountFor f n : Int) - n = sumTo (fun t => spin (f t)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blackCountFor_succ]; simp only [sumTo]; rw [← ih]
    cases f n <;> simp [spin] <;> omega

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

theorem sublinear_of_bounded {r : Nat → Int} {C : Nat} (h : ∀ n, (r n).natAbs ≤ C) :
    Sublinear r := fun k _ =>
  ⟨k * C, fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (h n)) hn⟩

theorem prefix_bounded {f : Nat → Int} {a B : Nat}
    (h : ∀ n, (sumTo (fun i => f (a + i)) n).natAbs ≤ B) : ∃ C, ∀ n, (sumTo f n).natAbs ≤ C := by
  have initial : ∀ m, ∃ C, ∀ n, n ≤ m → (sumTo f n).natAbs ≤ C := by
    intro m
    induction m with
    | zero => exact ⟨0, fun n hn => by rw [show n = 0 by omega]; simp [sumTo]⟩
    | succ m ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (sumTo f (m + 1)).natAbs, fun n hn => ?_⟩
      by_cases le : n ≤ m
      · have := hC n le; omega
      · rw [show n = m + 1 by omega]; omega
  obtain ⟨C, hC⟩ := initial a
  refine ⟨C + B, fun n => ?_⟩
  by_cases le : n ≤ a
  · have := hC n le; omega
  · have := hC a (Nat.le_refl _)
    have := h (n - a)
    have e := sumTo_add f a (n - a)
    rw [show a + (n - a) = n by omega] at e
    omega

/-- Balance lives beyond every cut. For every row with a leftmost black cell and every `N`
there is a doubling at some wheel `J ≥ N`. Its three cuts leave at most `p + 1` over every later
window of every column, so each column has density one half exactly when its charge on the wheels
after the cut is `o(n)`. -/
theorem balance_beyond {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (N : Nat) :
    ∃ J p A, N ≤ J ∧ ∀ i, i ≤ 2 → ∀ c : Int,
      (∀ a n, A + (c - e).natAbs ≤ a →
        (sumTo (fun j => rest x e (J + i) c (a + j)) n).natAbs ≤ p + 1) ∧
      (HalfDensity (fun t => evol x t c) ↔ Sublinear (eastCharge x e (J + i) c)) := by
  obtain ⟨J, S, r, hJ, dbl⟩ := exists_doubling west root N
  have even : 2 ^ (r + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  refine ⟨J, 2 ^ (r + 1), 2 * (S + 2 ^ (r + 1) + 3) + J, hJ, fun i hi c => ?_⟩
  have win : ∀ a n, 2 * (S + 2 ^ (r + 1) + 3) + J + (c - e).natAbs ≤ a →
      (sumTo (fun j => rest x e (J + i) c (a + j)) n).natAbs ≤ 2 ^ (r + 1) + 1 := fun a n ha =>
    doubling_window (Nat.two_pow_pos _) even dbl hi c a ha n
  refine ⟨win, ?_⟩
  obtain ⟨C, hC⟩ := prefix_bounded fun n => win _ n (Nat.le_refl _)
  exact sublinear_iff (rest_total x e (J + i) c) (sublinear_of_bounded hC)

/-- The cut may grow. Some nondecreasing unbounded choice of cuts still loses nothing. -/
theorem balance_growing {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (c : Int) :
    ∃ J : Nat → Nat, (∀ m n, m ≤ n → J m ≤ J n) ∧ (∀ N, ∃ n, N ≤ J n) ∧
      (HalfDensity (fun t => evol x t c) ↔ Sublinear (fun n => eastCharge x e (J n) c n)) := by
  have pick (N : Nat) : ∃ q : Nat × Nat, N ≤ q.1 ∧ ∀ n, (sumTo (rest x e q.1 c) n).natAbs ≤ q.2 := by
    obtain ⟨J, p, A, hJ, h⟩ := balance_beyond west root N
    obtain ⟨C, hC⟩ := prefix_bounded fun n => (h 0 (by omega) c).1 _ n (Nat.le_refl _)
    exact ⟨(J, C), hJ, hC⟩
  let q : Nat → Nat × Nat := fun m =>
    Nat.rec (motive := fun _ => Nat × Nat) (Classical.choose (pick 0)) (fun _ v => Classical.choose (pick (v.1 + 1))) m
  have qs (m : Nat) : (q m).1 < (q (m + 1)).1 := (Classical.choose_spec (pick ((q m).1 + 1))).1
  have qb (m n : Nat) : (sumTo (rest x e (q m).1 c) n).natAbs ≤ (q m).2 := by
    cases m with
    | zero => exact (Classical.choose_spec (pick 0)).2 n
    | succ m => exact (Classical.choose_spec (pick ((q m).1 + 1))).2 n
  have qm (m n : Nat) (h : m ≤ n) : (q m).1 ≤ (q n).1 := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (qs _))
  have qg (m : Nat) : m ≤ (q m).1 := by
    induction m with
    | zero => omega
    | succ m ih => have := qs m; omega
  let level : Nat → Nat := fun n =>
    Nat.rec (motive := fun _ => Nat) 0 (fun n l => if (l + 1) * (q (l + 1)).2 ≤ n + 1 then l + 1 else l) n
  have ls (n : Nat) : level (n + 1) =
      if (level n + 1) * (q (level n + 1)).2 ≤ n + 1 then level n + 1 else level n := rfl
  have lm (m n : Nat) (h : m ≤ n) : level m ≤ level n := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [ls]; split <;> omega
  have cost (n : Nat) : level n * (q (level n)).2 ≤ n := by
    induction n with
    | zero => show 0 * _ ≤ 0; omega
    | succ n ih => rw [ls]; split <;> omega
  have grows (m : Nat) : ∃ n, m ≤ level n := by
    induction m with
    | zero => exact ⟨0, by omega⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = n + (m + 1) * (q (m + 1)).2 := ⟨_, rfl⟩
      have up := lm n k (by omega)
      rcases Nat.lt_or_ge (level k) (m + 1) with low | done
      rotate_left
      · exact ⟨k, done⟩
      have eq : level k = m := by omega
      refine ⟨k + 1, ?_⟩
      rw [ls, eq, ite_eq_left (by omega)]; omega
  refine ⟨fun n => (q (level n)).1, fun m n h => qm _ _ (lm m n h), fun N => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := grows N
    exact ⟨n, Nat.le_trans hn (qg _)⟩
  · refine sublinear_iff (r := fun n => sumTo (rest x e (q (level n)).1 c) n)
      (fun n => rest_total x e _ c n) fun k _ => ?_
    obtain ⟨n0, h0⟩ := grows k
    refine ⟨n0, fun n hn => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h0 (lm _ _ hn)) (qb _ n)) (cost n)

/-! ### Problem 2 -/

theorem seed_west (p : Int) (h : p < 0) : seed p = false := by simp [seed]; omega

theorem center_eq : (fun t => evol seed t 0) = center := funext fun t => evol_seed t 0

/-- Problem 2 beyond the settled edge. Arbitrarily deep cuts, and one growing cut, for which
half density of the centre column is the statement that the charge after the cut is `o(n)`. -/
theorem problem2_iff_beyond :
    (∀ N, ∃ J, N ≤ J ∧ (∃ C, ∀ n,
        (2 * (blackCount n : Int) - n - 2 * eastCharge seed 0 J 0 n).natAbs ≤ C) ∧
      (Problem2 ↔ Sublinear (eastCharge seed 0 J 0))) ∧
    ∃ J : Nat → Nat, (∀ m n, m ≤ n → J m ≤ J n) ∧ (∀ N, ∃ n, N ≤ J n) ∧
      (Problem2 ↔ Sublinear (fun n => eastCharge seed 0 (J n) 0 n)) := by
  have root : seed 0 = true := rfl
  constructor
  · intro N
    obtain ⟨J, p, A, hJ, h⟩ := balance_beyond seed_west root N
    obtain ⟨win, iff⟩ := h 0 (by omega) 0
    obtain ⟨C, hC⟩ := prefix_bounded fun n => win _ n (Nat.le_refl _)
    refine ⟨J, hJ, ⟨C, fun n => ?_⟩, ?_⟩
    · have := hC n
      rw [Nat.add_zero, rest_total, center_eq] at this
      exact this
    · rw [center_eq, halfDensity_center_iff] at iff
      exact iff
  · obtain ⟨J, mono, unb, iff⟩ := balance_growing seed_west root 0
    rw [center_eq, halfDensity_center_iff] at iff
    exact ⟨J, mono, unb, iff⟩


end Rule30Submission
