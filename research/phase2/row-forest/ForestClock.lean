import Init

namespace RowForest.Clock

/-- Number of white cells encountered after d columns by the sweep born at age r.
After d steps it stands at (age, site) = (r+waits, d-r), hence on wheel d+waits.
A black reading leaves its age unchanged. A white reading advances it one tick. -/
def waits (black : Nat → Nat → Bool) (r : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let w := waits black r d
    w + if black (d+w) (r+w) then 0 else 1

theorem waits_bounds (black : Nat → Nat → Bool) (r d k : Nat) :
    waits black r d ≤ waits black r (d+k) ∧
    waits black r (d+k) ≤ waits black r d + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, waits]
    split <;> omega

/-- Only the wheels actually read before depth d need to have clock P. -/
theorem shift_at_depth {black : Nat → Nat → Bool} {P r d : Nat}
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + P) =
                              black (i + waits black r i) t) :
    waits black (r+P) d = waits black r d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := ih (fun i hi => clock i (by omega))
    have atd := clock d (by omega) (r + waits black r d)
    simp only [waits, prev]
    rw [show r + P + waits black r d = r + waits black r d + P by omega, atd]

/-- Roots P apart at the same physical column (depth d for r, d+P for r+P)
are P to 2P ticks apart. The last P steps need no clock assumption. -/
theorem block_height {black : Nat → Nat → Bool} {P r d : Nat}
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + P) =
                              black (i + waits black r i) t) :
    r + waits black r d + P ≤ r + P + waits black (r+P) (d+P) ∧
    r + P + waits black (r+P) (d+P) ≤ r + waits black r d + 2*P := by
  have shift := shift_at_depth clock
  have bounds := waits_bounds black (r+P) d P
  omega

/-- If the fifteen intermediate roots have joined the first one, the only
remaining strip has the whole height of the block. Depth d+15 for root r+15
and depth d+16 for root r+16 are the same physical column as depth d for r. -/
theorem free_height_sixteen {black : Nat → Nat → Bool} {r d : Nat}
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + 16) =
                              black (i + waits black r i) t)
    (joined : r + 15 + waits black (r+15) (d+15) = r + waits black r d) :
    r + 15 + waits black (r+15) (d+15) + 16 ≤ r + 16 + waits black (r+16) (d+16) ∧
    r + 16 + waits black (r+16) (d+16) ≤ r + 15 + waits black (r+15) (d+15) + 32 := by
  have h := block_height clock
  omega

/-- Monotonicity at a common column: the older sweep can catch the younger,
but cannot pass it. Equal ages read the same cell on the next step. -/
theorem adjacent_order (black : Nat → Nat → Bool) (r d : Nat) :
    r + waits black r d ≤ r+1 + waits black (r+1) (d+1) := by
  induction d with
  | zero => simp [waits]; omega
  | succ d ih =>
    have lo := waits_bounds black r d 1
    have hi := waits_bounds black (r+1) (d+1) 1
    by_cases equal : r + waits black r d = r+1 + waits black (r+1) (d+1)
    · have wheel : d + waits black r d = d+1 + waits black (r+1) (d+1) := by omega
      -- Unfold just the last step of each sweep.
      change r + (waits black r d + (if black (d+waits black r d) (r+waits black r d) then 0 else 1)) ≤
        r+1 + (waits black (r+1) (d+1) +
          (if black (d+1+waits black (r+1) (d+1)) (r+1+waits black (r+1) (d+1)) then 0 else 1))
      rw [wheel, equal]
      omega
    · omega

/-- Height for the pair born at r and r+1, after d+1 steps of the latter. -/
def height (black : Nat → Nat → Bool) (r d : Nat) : Nat :=
  (r+1 + waits black (r+1) (d+1)) - (r + waits black r d)

def lastWhite (black : Nat → Nat → Bool) (r d : Nat) : Nat :=
  waits black r (d+1) - waits black r d

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem add_heights (black : Nat → Nat → Bool) (r d k : Nat) :
    total (fun i => height black (r+i) d) k + waits black r d =
    k + total (fun i => lastWhite black (r+i+1) d) k + waits black (r+k) d := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have horder := adjacent_order black (r+k) d
    have hstep := waits_bounds black (r+k+1) d 1
    simp only [total, Nat.add_succ r k, Nat.succ_eq_add_one]
    simp only [height, lastWhite] at *
    omega

private theorem bound_whites (black : Nat → Nat → Bool) (r d k : Nat) :
    total (fun i => lastWhite black (r+i+1) d) k ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have hstep := waits_bounds black (r+k+1) d 1
    simp only [total, lastWhite] at *
    omega

/-- At equal relative depth, the sum over a full clock is exactly the period
plus the number of white last steps. Each summand may be at a different
physical column. -/
theorem period_height_sum {black : Nat → Nat → Bool} {r d P : Nat}
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + P) =
                              black (i + waits black r i) t) :
    total (fun i => height black (r+i) d) P =
    P + total (fun i => lastWhite black (r+i+1) d) P := by
  have h := add_heights black r d P
  have hs := shift_at_depth clock
  omega

private theorem total_congr {f g : Nat → Nat} (n : Nat) (eqv : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi => eqv i (by omega)), eqv n (by omega)]

/-- At a common relative depth, if thirty of the 32 adjacent pairs have
coalesced, the two remaining heights together are between 32 and 64. -/
theorem two_free_heights {black : Nat → Nat → Bool} {r d : Nat}
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + 32) =
                              black (i + waits black r i) t)
    (joins : ∀ i < 32, i ≠ 0 → i ≠ 16 → height black (r+i) d = 0) :
    32 ≤ height black r d + height black (r+16) d ∧
    height black r d + height black (r+16) d ≤ 64 := by
  let pair := fun i => if i = 0 then height black r d else if i = 16 then height black (r+16) d else 0
  have eqv : ∀ i < 32, height black (r+i) d = pair i := by
    intro i hi
    by_cases h : i=0
    · simp [h, pair]
    by_cases h' : i=16
    · simp [h', pair]
    · simp [pair, h, h', joins i hi h h']
  have sum := period_height_sum clock
  rw [total_congr 32 eqv] at sum
  have sum_pair : total pair 32 = height black r d + height black (r+16) d := by
    simp +decide [total, pair]
  have bound := bound_whites black r d 32
  omega

/-- With a single surviving residue on a P-clock prefix, its height at
this relative depth lies in [P,2P], however far the prefix extends. -/
theorem sole_height {black : Nat → Nat → Bool} {r d P : Nat} (positive : 0 < P)
    (clock : ∀ i < d, ∀ t, black (i + waits black r i) (t + P) =
                              black (i + waits black r i) t)
    (joins : ∀ i < P, 0 < i → height black (r+i) d = 0) :
    P ≤ height black r d ∧ height black r d ≤ 2*P := by
  have one : ∀ k, 0 < k → k ≤ P →
      total (fun i => height black (r+i) d) k = height black r d := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      cases k with
      | zero => simp [total]
      | succ k =>
        rw [total, ih (by omega) (by omega), joins _ (by omega) (by omega), Nat.add_zero]
  have eq := period_height_sum clock
  rw [one P positive (by omega)] at eq
  have bound := bound_whites black r d P
  omega

#print axioms shift_at_depth
#print axioms block_height
#print axioms free_height_sixteen
#print axioms period_height_sum
#print axioms two_free_heights

end RowForest.Clock
