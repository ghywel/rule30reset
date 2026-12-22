module
public import Spacing

/-! Count black minus white in the first N rows of the single-seed triangle.
The parent of each pair is sampled at even time. Word counts use Spacing's
second-letter convention with a white site on either side of the parent.
Both black endpoints prevent a counted 1001 or 0000 from crossing the edge. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Tally
open Rule30Jen Rule30Census Rule30Spacing

/-- Sum f over the half-open interval [0,n). -/
def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum f n + f n

def B (t : Nat) : Int := count (cell t) (-(t : Int)) (2*t+1)
def margin (t : Nat) : Int := 2 * B t - (2*(t : Int)+1)
def D : Nat → Int := prefixSum margin

def score (t : Nat) : Int :=
  (count (w1001 (cell t)) (-(t : Int)-1) (2*t+3) : Int) -
    count (w0000 (cell t)) (-(t : Int)-1) (2*t+3)

theorem east_edge (t : Nat) : cell t (t : Int) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have pad := seed_padded t
    rw [cell, show (↑(t+1) : Int)-1 = t by omega, ih,
      pad _ (by omega), pad _ (by omega)]
    rfl

/-- A word counted on the padded parent lies wholly in the actual row. -/
theorem word_inside (t : Nat) (i : Int)
    (lo : -(t : Int)-1 ≤ i) (hi : i ≤ (t : Int)+1)
    (h : w1001 (cell t) i = true ∨ w0000 (cell t) i = true) :
    -(t : Int) ≤ i-1 ∧ i+1+1 ≤ (t : Int) := by
  have w : ww (cell t) i = true := by
    simp only [w1001,w0000,Bool.and_eq_true] at h
    rcases h with h|h <;> exact h.1.2
  have l := cell_left_edge t
  have r := east_edge t
  have c : cell t i = false ∧ cell t (i+1) = false := by simpa [ww] using w
  have l₀ : i ≠ -(t : Int) := by intro e; rw [← e] at l; simp [c.1] at l
  have l₁ : i+1 ≠ -(t : Int) := by intro e; rw [← e] at l; simp [c.2] at l
  have r₀ : i ≠ (t : Int) := by intro e; rw [← e] at r; simp [c.1] at r
  have r₁ : i+1 ≠ (t : Int) := by intro e; rw [← e] at r; simp [c.2] at r
  have r₂ : i ≠ (t : Int)+1 := by
    intro e
    have out := seed_padded t (i+1+1) (by omega)
    have edge : cell t (i-1) = true := by rw [show i-1 = (t : Int) by omega, r]
    simp [w1001,w0000,edge,out] at h
  omega

private theorem peel (x : Row) (a : Int) (n : Nat) :
    count x a (n+1) = bit (x a) + count x (a+1) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih, count, show a+↑(n+1)=a+1+n by omega]
    omega

/-- Removing both white padding sites leaves the population unchanged. -/
theorem trim (t : Nat) :
    (count (cell t) (-(t : Int)-1) (2*t+3) : Int) = B t := by
  have pad := seed_padded t
  rw [count, pad _ (by omega), peel, pad _ (by omega),
    show -(t : Int)-1+1 = -(t : Int) by omega]
  simp [bit,B]

theorem pair (t : Nat) : margin t + margin (t+1) = 2 * (2 + score t) := by
  have h := (Rule30Spacing.seed t).1
  rw [trim] at h
  unfold margin score
  unfold B at *
  rw [show -(↑(t+1) : Int) = -(t : Int)-1 by omega,
    show 2*(t+1)+1 = 2*t+3 by omega]
  omega

theorem step (n : Nat) : D (n+1) = D n + margin n := rfl

theorem square (n : Nat) : D n = 2 * prefixSum B n - (n : Int) * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, ih, prefixSum, margin, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega

/-- Exact accumulated lead from word counts in the even rows alone. -/
theorem paired (m : Nat) :
    D (2*m) = 2 * (2*(m : Int) + prefixSum (fun i => score (2*i)) m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := pair (2*m)
    rw [show 2*(m+1) = 2*m+1+1 by omega, step, step, ih, prefixSum]
    omega

theorem tie (m : Nat) :
    D (2*m) = 0 ↔ prefixSum (fun i => score (2*i)) m = -2*(m : Int) := by
  rw [paired]
  omega

theorem odd (m : Nat) : D (2*m+1) ≠ 0 := by
  rw [step, paired, margin]
  omega

theorem tie_iff (n : Nat) :
    D n = 0 ↔ ∃ m : Nat, n = 2*m ∧ prefixSum (fun i => score (2*i)) m = -2*(m : Int) := by
  constructor
  · intro h
    have o := odd (n/2)
    have e : n = 2*(n/2) := by
      by_cases hn : n = 2*(n/2)+1
      · rw [← hn] at o
        exact False.elim (o h)
      · omega
    exact ⟨n/2, e, (tie _).mp (e ▸ h)⟩
  · rintro ⟨m,rfl,h⟩
    exact (tie m).mpr h

theorem no_preservation (n : Nat) (h : D n = 0) : D (n+1) ≠ 0 := by
  rw [step, h, margin]
  omega

end Ruliology.CellularAutomata.Rule30Tally
