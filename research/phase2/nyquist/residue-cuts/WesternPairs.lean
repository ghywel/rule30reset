import Ruliology.CellularAutomata.Rule30WesternCut
import Ruliology.CellularAutomata.Rule30WedgeParity

/-! Products on backward rays and their readings at a black diagonal. -/

namespace Ruliology.CellularAutomata.Rule30WesternPairs

open Rule30Realization Rule30AntitheticGreenAndTauberian Rule30P2Bridge

/-- Signed index permits a cut one or two diagonals west of the initial edge. -/
def diagonal (x : Int → Bool) (j : Int) (t : Nat) : Bool := evol x t (j - t)

theorem diagonal_step (x : Int → Bool) (j : Int) (t : Nat) :
    diagonal x j (t + 1) =
      xor (diagonal x (j - 2) t) (diagonal x (j - 1) t || diagonal x j t) := by
  unfold diagonal
  change Rule30Jen.rule (evol x t (j - (t + 1 : Nat) - 1))
    (evol x t (j - (t + 1 : Nat))) (evol x t (j - (t + 1 : Nat) + 1)) = _
  rw [show j - (t + 1 : Nat) - 1 = j - 2 - t by omega,
    show j - (t + 1 : Nat) = j - 1 - t by omega,
    show j - 1 - (t : Int) + 1 = j - t by omega]
  rfl

theorem white_two_west {x : Int → Bool} {b : Int} {s : Nat}
    (black : ∀ t ≥ s, diagonal x b t = true) {t : Nat} (ht : s ≤ t) :
    diagonal x (b - 2) t = false := by
  have h := diagonal_step x b t
  rw [black t ht, black (t+1) (by omega)] at h
  cases q : diagonal x (b - 2) t
  · rfl
  · rw [q, Bool.or_true] at h
    contradiction

theorem complement_across_black {x : Int → Bool} {b : Int} {t : Nat}
    (black : diagonal x b t = true) :
    diagonal x (b + 1) (t + 1) = !diagonal x (b - 1) t := by
  rw [diagonal_step, show b + 1 - 2 = b - 1 by omega, show b + 1 - 1 = b by omega, black]
  cases diagonal x (b - 1) t <;> rfl

def boundaryPair (x : Int → Bool) (j : Int) (t u : Nat) : Int :=
  spinValP2 (diagonal x j t) * spinValP2 (diagonal x (j+1) u)

/-- The second landing reads the complement of the same free bit. -/
theorem paired_boundary {x : Int → Bool} {b : Int} {s t u v : Nat}
    (black : ∀ k ≥ s, diagonal x b k = true) (ht : s ≤ t) (hu : s ≤ u) (hv : s ≤ v) :
    boundaryPair x (b-1) t u + boundaryPair x b v (t+1) = 0 := by
  unfold boundaryPair
  rw [show b-1+1=b by omega, black u hu, black v hv, complement_across_black (black t ht)]
  cases diagonal x (b-1) t <;> decide

theorem weighted_pair {x : Int → Bool} {b observation shift : Int} {s t u v : Nat}
    (black : ∀ k ≥ s, diagonal x b k = true) (ht : s ≤ t) (hu : s ≤ u) (hv : s ≤ v)
    (weight : Int → Int) :
    weight observation * boundaryPair x (b-1) t u +
      weight (observation+shift) * boundaryPair x b v (t+1) =
      (weight observation - weight (observation+shift)) * boundaryPair x (b-1) t u := by
  have h := paired_boundary black ht hu hv
  have e : boundaryPair x b v (t+1) = -boundaryPair x (b-1) t u := by omega
  rw [e, Int.mul_neg, ← Int.sub_eq_add_neg, Int.sub_mul]

/-- The ray depth and date of each landing. Here α is the cut index minus the observation column,
k is the first landing date and L is the time offset of the second site. -/
theorem adjacent_landing_times (α k L : Int) :
    let t := 2*k-α
    let u := t+1-2*L
    (t-α) / 2 = k-α ∧ (t-α) % 2 = 0 ∧ t - (t-α)/2 = k ∧
      (u-α) / 2 = k-α-L ∧ (u-α) % 2 = 1 ∧ u - (u-α)/2 + L = k+1 := by
  dsimp
  omega

/-- A residue class pairs the two readings exactly when the modulus divides their time separation. -/
theorem paired_residue (t L M : Int) :
    (t+1-2*L) % M = t % M ↔ M ∣ (1-2*L) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  rw [show t+1-2*L-t=1-2*L by omega]

/-- The product on two specified spacetime sites. -/
def spinPair (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  spinValP2 (evol x t c) * spinValP2 (evol x u d)

/-- At each ray step, exactly one flipped OR mask reverses the pair. -/
def pairDefect (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  if xor (evol x t c || evol x t (c + 1)) (evol x u d || evol x u (d + 1)) then
    -spinPair x t u (c-1) (d-1)
  else 0

private theorem local_pair (l₀ l₁ m₀ m₁ : Bool) :
    spinValP2 (xor l₀ m₀) * spinValP2 (xor l₁ m₁) -
      spinValP2 l₀ * spinValP2 l₁ =
      2 * (if xor m₀ m₁ then -(spinValP2 l₀ * spinValP2 l₁) else 0) := by
  cases l₀ <;> cases l₁ <;> cases m₀ <;> cases m₁ <;> decide

theorem pair_step (x : Int → Bool) (t u : Nat) (c d : Int) :
    spinPair x (t+1) (u+1) c d =
      spinPair x t u (c-1) (d-1) + 2 * pairDefect x t u c d := by
  have h := local_pair (evol x t (c-1)) (evol x u (d-1)) (evol x t c || evol x t (c+1))
    (evol x u d || evol x u (d+1))
  change spinPair x (t+1) (u+1) c d - spinPair x t u (c-1) (d-1) =
    2 * pairDefect x t u c d at h
  omega

def pairRayDefect (x : Int → Bool) : Nat → Nat → Int → Int → Nat → Int
  | _, _, _, _, 0 => 0
  | t, u, c, d, m+1 => pairDefect x (t-1) (u-1) c d + pairRayDefect x (t-1) (u-1) (c-1) (d-1) m

theorem pair_ray (x : Int → Bool) (m t u : Nat) (c d : Int) (ht : m ≤ t) (hu : m ≤ u) :
    spinPair x t u c d =
      spinPair x (t-m) (u-m) (c-m) (d-m) + 2 * pairRayDefect x t u c d m := by
  induction m generalizing t u c d with
  | zero => simp [pairRayDefect]
  | succ m ih =>
    obtain ⟨t', rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ k, u = k+1 := ⟨u-1, by omega⟩
    rw [pair_step, pairRayDefect]
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    have next := ih t' u' (c-1) (d-1) (by omega) (by omega)
    rw [show c - ((m+1 : Nat) : Int) = c-1-m by omega,
      show d - ((m+1 : Nat) : Int) = d-1-m by omega]
    omega

open Rule30WedgeParity (Y rule30Coef rule30_g)

/-- Extend the kit's two-diagonal reconstruction to prescribed infinite traces. -/
def rowFromDiagonals (b : Int) (edge west : Nat → Bool) : Int → Bool :=
  fun i => if i ≤ b then Y rule30Coef edge west (b-i).toNat 0 else false

theorem realizes_diagonals (b : Int) (edge west : Nat → Bool) :
    ∀ t j : Nat, diagonal (rowFromDiagonals b edge west) (b-j) t = Y rule30Coef edge west j t
  | 0, j => by
    change rowFromDiagonals b edge west (b-j-((0 : Nat) : Int)) = _
    unfold rowFromDiagonals
    rw [ite_eq_left (by omega), show (b - (b-j-((0 : Nat) : Int))).toNat = j by omega]
  | t+1, j => by
    rw [diagonal_step, show b - (j : Int) - 2 = b - ((j+2 : Nat) : Int) by omega,
      show b - (j : Int) - 1 = b - ((j+1 : Nat) : Int) by omega,
      realizes_diagonals b edge west t (j+2), realizes_diagonals b edge west t (j+1),
      realizes_diagonals b edge west t j]
    rw [show Y rule30Coef edge west (j+2) t =
      xor (Y rule30Coef edge west j (t+1)) (rule30Coef.g (Y rule30Coef edge west (j+1) t)
        (Y rule30Coef edge west j t)) by rfl, rule30_g]
    cases Y rule30Coef edge west j (t+1) <;>
      cases Y rule30Coef edge west (j+1) t <;> cases Y rule30Coef edge west j t <;> decide

/-- Every stream next to a permanently black diagonal has a Rule 30 realization. -/
theorem arbitrary_next_to_black (b : Int) (west : Nat → Bool) :
    ∃ x, ∀ t, diagonal x b t = true ∧ diagonal x (b-1) t = west t := by
  refine ⟨rowFromDiagonals b (fun _ => true) west, fun t => ⟨?_, ?_⟩⟩
  · simpa [Y] using realizes_diagonals b (fun _ => true) west t 0
  · simpa [Y] using realizes_diagonals b (fun _ => true) west t 1

/-- A lag-two product on the three-diagonal band about a black diagonal. -/
def spanTwo (x : Int → Bool) (j : Int) (t u : Nat) : Int :=
  spinValP2 (diagonal x j t) * spinValP2 (diagonal x (j+2) u)

def consecutive (x : Int → Bool) (j : Int) (k : Nat) : Int :=
  spinValP2 (diagonal x j k) * spinValP2 (diagonal x j (k+1))

theorem lag_two_even {x : Int → Bool} {b : Int} {s t u : Nat}
    (black : ∀ k ≥ s, diagonal x b k = true) (ht : s ≤ t) (hu : s ≤ u) :
    spanTwo x (b-2) t u = -1 := by
  unfold spanTwo
  rw [show b-2+2=b by omega, white_two_west black ht, black u hu]
  decide

/-- The odd landings of temporal and spatial lag two differ by a first difference. -/
theorem lag_two_odd_difference {x : Int → Bool} {b : Int} {s k : Nat}
    (black : ∀ t ≥ s, diagonal x b t = true) (hk : s ≤ k) :
    spanTwo x (b-1) (k+1) (k+3) - spanTwo x (b-1) (k+1) (k+1) =
      consecutive x (b-1) k - consecutive x (b-1) (k+1) := by
  have h₀ := complement_across_black (black k hk)
  have h₂ := complement_across_black (black (k+2) (by omega))
  unfold spanTwo consecutive
  simp only [show k+1+1=k+2 by omega]
  rw [show b-1+2=b+1 by omega, show k+3=k+2+1 by omega, h₀, h₂,
    Rule30WesternCut.spin_not, Rule30WesternCut.spin_not, Int.mul_neg, Int.mul_neg,
    Int.mul_comm (spinValP2 (diagonal x (b-1) (k+1))) (spinValP2 (diagonal x (b-1) k))]
  omega

/-- Absolute sum on the odd landings is bounded by the two ends of the window. -/
theorem lag_two_odd_sum {x : Int → Bool} {b : Int} {s a : Nat}
    (black : ∀ t ≥ s, diagonal x b t = true) (ha : s ≤ a) (n : Nat) :
    sumTo (fun i => spanTwo x (b-1) (a+i+1) (a+i+3) -
      spanTwo x (b-1) (a+i+1) (a+i+1)) n =
      consecutive x (b-1) a - consecutive x (b-1) (a+n) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih, lag_two_odd_difference black (by omega : s ≤ a+n)]
    rw [show a+(n+1)=a+n+1 by omega]
    omega

theorem lag_two_odd_bound {x : Int → Bool} {b : Int} {s a : Nat}
    (black : ∀ t ≥ s, diagonal x b t = true) (ha : s ≤ a) (n : Nat) :
    (sumTo (fun i => spanTwo x (b-1) (a+i+1) (a+i+3) -
      spanTwo x (b-1) (a+i+1) (a+i+1)) n).natAbs ≤ 2 := by
  rw [lag_two_odd_sum black ha]
  have one (k : Nat) : (consecutive x (b-1) k).natAbs = 1 := by
    unfold consecutive
    cases diagonal x (b-1) k <;> cases diagonal x (b-1) (k+1) <;> decide
  calc
    _ ≤ (consecutive x (b-1) a).natAbs + (consecutive x (b-1) (a+n)).natAbs :=
      Int.natAbs_sub_le _ _
    _ = 2 := by rw [one, one]


/-- The temporal lag-two product on the other parity is a SINGLE spin,
three wheels west of the black wall. -/
theorem lag_two_reads_west {x : Int → Bool} {b : Int} {s k : Nat}
    (black : ∀ t ≥ s, diagonal x b t = true) (hk : s ≤ k) :
    spanTwo x (b-1) k (k+2) = spinValP2 (diagonal x (b-3) k) := by
  have e := diagonal_step x (b-1) k
  rw [show b-1-2=b-3 by omega, show b-1-1=b-2 by omega, white_two_west black hk] at e
  unfold spanTwo
  rw [show b-1+2=b+1 by omega, show k+2=k+1+1 by omega,
      complement_across_black (black (k+1) (by omega)), e]
  cases diagonal x (b-3) k <;> cases diagonal x (b-1) k <;> decide

end Ruliology.CellularAutomata.Rule30WesternPairs
