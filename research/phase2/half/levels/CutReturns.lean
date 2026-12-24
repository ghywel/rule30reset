module

public import LeadReturns
public import Rule30WesternCut

/-! Compare consecutive equally long windows of the charge beyond the cut.
The common drift cancels even when the selected cut itself is biased. -/

@[expose] public section
namespace Ruliology.CellularAutomata.CutReturns

open LeadReturns Rule30WesternCut Rule30Prize Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals (PeriodFrom)
open Rule30P2Bridge (sumTo_add)

def change (d : Nat → Int) (t h : Nat) : Int := d (t+h) - d t

def contrast (d : Nat → Int) (t h : Nat) : Int :=
  change d (t+h) h - change d t h

variable {x : Int → Bool} {e c : Int} {J S P : Nat}

/-- Every cut between two settled wheels of common even clock preserves the difference
of two equal-width window counts, at *any* two later starts, for widths divisible by 2P. -/
theorem compare_windows (even : P % 2 = 0)
    (u : PeriodFrom (Ld x e J) S P) (v : PeriodFrom (Ld x e (J+1)) S P)
    (a b : Nat) (ha : 2*S + J + (c-e).natAbs ≤ a) (hb : 2*S + J + (c-e).natAbs ≤ b)
    (k : Nat) :
    let h := 2*P*k
    let f := fun t => evol x t c
    let q := eastCharge x e J c
    swing f b h - swing f a h = 2 * (change q b h - change q a h) := by
  have atStart (t : Nat) (ht : 2*S + J + (c-e).natAbs ≤ t) := by
    have eq := sumTo_add (rest x e J c) t (2*P*k)
    rw [prefix_drift x e c even u v t ht k, rest_total, rest_total] at eq
    exact eq
  have h1 := atStart a ha
  have h2 := atStart b hb
  dsimp only [swing, lead, change]
  omega

/-- Once a white wheel and its reversing neighbour have settled, on every window
of width divisible by 4p the full change is twice the charge beyond the cut. -/
theorem doubling_exact {p : Nat} (hp : 0 < p) (even : p % 2 = 0) (hd : Doubles x e J S p)
    (a : Nat) (ha : 2*S + J + (c-e).natAbs ≤ a) (k : Nat) :
    swing (fun t => evol x t c) a (4*p*k) = 2 * change (eastCharge x e J c) a (4*p*k) := by
  have u : PeriodFrom (Ld x e J) S (2*p) := by
    intro t ht
    rw [hd.1 t ht, hd.1 _ (by omega)]
  have v : PeriodFrom (Ld x e (J+1)) S (2*p) := by
    intro t ht
    rw [show t + 2*p = t+p+p by omega, hd.2 _ (by omega), hd.2 t ht, Bool.not_not]
  let A := 2 * (S + p + 3) + J + (c-e).natAbs
  have bound := prefix_bounded (f := rest x e J c) (a := A) (B := p+1)
    (fun n => doubling_window hp even hd (i := 0) (by decide) c A (by unfold A; omega) n)
  have zero := (rest_bounded_iff x e c (by omega : 0 < 2*p) (by omega) u v).mp bound
  have eq := sumTo_add (rest x e J c) a (2*(2*p)*k)
  rw [prefix_drift x e c (by omega) u v a ha k, zero, Int.sub_self, Int.mul_zero, Int.mul_zero,
    rest_total, rest_total, show 2*(2*p) = 4*p by omega] at eq
  unfold swing lead change
  omega

/-- The signed charge in the strip between two doublings is bounded independently
of their distance, the window length and the number of intervening doublings. -/
theorem between_cuts {p K U q : Nat}
    (hp : 0 < p) (ep : p % 2 = 0) (d1 : Doubles x e J S p)
    (hq : 0 < q) (eq : q % 2 = 0) (d2 : Doubles x e K U q)
    (a n : Nat) (h1 : 2*(S+p+3) + J + (c-e).natAbs ≤ a)
    (h2 : 2*(U+q+3) + K + (c-e).natAbs ≤ a) :
    2 * (change (eastCharge x e J c) a n - change (eastCharge x e K c) a n).natAbs ≤ p+q+2 := by
  have l := doubling_window hp ep d1 (i := 0) (by decide) c a h1 n
  have r := doubling_window hq eq d2 (i := 0) (by decide) c a h2 n
  simp only [Nat.add_zero] at l r
  have ll := sumTo_add (rest x e J c) a n
  have rr := sumTo_add (rest x e K c) a n
  rw [rest_total, rest_total] at ll rr
  unfold change
  omega

/-- A specific lag mismatch forces an unequal pair of consecutive blocks at one
of two successive starts. This also detects mismatches in the next pair of ticks. -/
theorem local_test (even : P % 2 = 0)
    (u : PeriodFrom (Ld x e J) S P) (v : PeriodFrom (Ld x e (J+1)) S P)
    (t : Nat) (ht : 2*S + J + (c-e).natAbs ≤ t) (k : Nat) :
    let h := 2*P*k
    let f := fun i => evol x i c
    let q := eastCharge x e J c
    contrast q (t+1) h = contrast q t h ↔ f t = f (t+h) ∧ f (t+h) = f (t+h+h) := by
  intro h f q
  have eq (a : Nat) (ha : t ≤ a) : swing f (a+h) h - swing f a h = 2 * contrast q a h :=
    compare_windows even u v a (a+h) (by omega) (by omega) k
  have h1 := eq t (by omega)
  have h2 := eq (t+1) (by omega)
  rw [show t+1+h = t+h+1 by omega] at h2
  have s0 := slide f t h
  have s1 := slide f (t+h) h
  cases e1 : f t <;> cases e2 : f (t+h) <;> cases e3 : f (t+h+h) <;>
    simp [e1, e2, e3] at s0 s1 ⊢ <;> omega

/-- Equal adjacent block totals at all late sliding starts characterize a period on
the very same tail. No zero-mean assumption is used for the cut or the column. -/
theorem tail_iff (even : P % 2 = 0)
    (u : PeriodFrom (Ld x e J) S P) (v : PeriodFrom (Ld x e (J+1)) S P)
    (T : Nat) (ht : 2*S + J + (c-e).natAbs ≤ T) (k : Nat) :
    let h := 2*P*k
    let f := fun i => evol x i c
    (∀ t, T ≤ t → f (t+h) = f t) ↔
    ∀ t, T ≤ t → contrast (eastCharge x e J c) t h = 0 := by
  intro h f
  constructor
  · intro per t t0
    have same (i : Nat) : swing f (t+i) h = swing f t h := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← Nat.add_assoc, (slide_iff f (t+i) h).mpr (per _ (by omega)), ih]
    have eq : swing f (t+h) h - swing f t h = 2 * contrast (eastCharge x e J c) t h :=
      compare_windows even u v t (t+h) (by omega) (by omega) k
    rw [same] at eq
    omega
  · intro test t t0
    exact ((local_test even u v t (by omega : 2*S + J + (c-e).natAbs ≤ t) k).mp
      ((test (t+1) (by omega)).trans (test t t0).symm)).1.symm

/-- For *any* such fixed cut, Problem 1 is exactly the occurrence of unequal consecutive
charge sums arbitrarily late at every positive multiple of twice the common clock. -/
theorem problem1_iff (hp : 0 < P) (even : P % 2 = 0)
    (u : PeriodFrom (Ld seed e J) S P) (v : PeriodFrom (Ld seed e (J+1)) S P) :
    Problem1 ↔ ∀ k, 0 < k → ∀ A : Nat, ∃ t, A ≤ t ∧
      contrast (eastCharge seed e J 0) t (2*P*k) ≠ 0 := by
  constructor
  · intro ap k hk A
    apply Classical.byContradiction
    intro none
    let T := max A (2*S + J + ((0:Int)-e).natAbs)
    have per := (tail_iff (c := 0) even u v T (by unfold T; omega) k).mpr
      (fun t ht => Classical.byContradiction fun ne => none ⟨t, by unfold T at ht; omega, ne⟩)
    rw [center_eq] at per
    exact ap ⟨T, 2*P*k, Nat.mul_pos (by omega) hk, per⟩
  · intro test
    rintro ⟨A, p, hp', per⟩
    let T := max A (2*S + J + ((0:Int)-e).natAbs)
    have mul (t : Nat) (ht : T ≤ t) (i : Nat) : center (t + i*p) = center t := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by unfold T at ht; omega), ih]
    have eq := tail_iff (c := 0) even u v T (by unfold T; omega) p
    rw [center_eq] at eq
    obtain ⟨t, ht, ne⟩ := test p hp' T
    exact ne (eq.mp (fun i hi => mul i hi (2*P)) t ht)

end Ruliology.CellularAutomata.CutReturns
