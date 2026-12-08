import PairRateChannel

/-! The exact conditional channel on temporal words is doubly stochastic
after division by 2^k. This file verifies both collision inequalities for
arbitrary nonnegative integer weights on adjacent words. -/
namespace PairRateChannel

instance bitsDecEq : (k : Nat) → DecidableEq (Bits k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => @instDecidableEqProd Bool (Bits k) inferInstance (bitsDecEq k)

def sumB : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f ()
  | k+1, f => sumB k (fun s => f (false,s)) + sumB k (fun s => f (true,s))

private theorem sum_add (n : Nat) (f g : Bits n → Nat) :
    sumB n (fun x => f x+g x) = sumB n f + sumB n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumB,ih]; omega

private theorem sum_mono (n : Nat) (f g : Bits n → Nat) (h : ∀ x, f x ≤ g x) :
    sumB n f ≤ sumB n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact Nat.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

private theorem sum_mul (n : Nat) (c : Nat) (f : Bits n → Nat) :
    sumB n (fun x => c*f x) = c*sumB n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumB,ih,Nat.mul_add]

private theorem sum_const (n c : Nat) : sumB n (fun _ => c) = (2^n)*c := by
  induction n with
  | zero => simp [sumB]
  | succ n ih => simp [sumB,ih,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]

private theorem sum_swap (m n : Nat) (f : Bits m → Bits n → Nat) :
    sumB m (fun x => sumB n (f x)) = sumB n (fun y => sumB m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumB, sum_add, ih]

private theorem sum_point (n : Nat) (a : Bits n) (c : Nat) :
    sumB n (fun b => if b=a then c else 0) = c := by
  induction n with
  | zero => cases a; exact ite_eq_left rfl
  | succ n ih =>
    rcases a with ⟨h,a⟩
    have branch (u : Bool) (z : Bits n) :
        (if ((u,z) : Bits (n+1)) = (h,a) then c else 0) =
          if u=h then (if z=a then c else 0) else 0 := by
      change (if (u,z) = (h,a) then c else 0) = _
      by_cases hu : u=h <;> by_cases hz : z=a <;> simp [Prod.mk.injEq, hu, hz]
    calc
      _ = sumB n (fun z => if false=h then (if z=a then c else 0) else 0) +
          sumB n (fun z => if true=h then (if z=a then c else 0) else 0) :=
        congr (congrArg Nat.add (congrArg _ (funext (branch false)))) (congrArg _ (funext (branch true)))
      _ = _ := by cases h <;> simp [ih,sum_const]

private def grid (n k : Nat) (f : Bits n × Bits k → Nat) :=
  sumB n (fun x => sumB k (fun z => f (x,z)))

private theorem grid_point (n k : Nat) (p : Bits n × Bits k) (c : Nat) :
    grid n k (fun q => if q=p then c else 0) = c := by
  rcases p with ⟨x,z⟩
  unfold grid
  have inner (y : Bits n) :
      sumB k (fun v => if (y,v)=(x,z) then c else 0) = if y=x then c else 0 := by
    by_cases hy : y=x
    · subst y; simp [sum_point]
    · simp [hy, sum_const]
  simp only [inner,sum_point]

private theorem grid_swap (n k : Nat) (f : (Bits n × Bits k) → (Bits n × Bits k) → Nat) :
    grid n k (fun p => grid n k (f p)) = grid n k (fun q => grid n k (fun p => f p q)) := by
  unfold grid
  calc
    _ = sumB n (fun x => sumB n (fun y => sumB k (fun z => sumB k (fun v => f (x,z) (y,v))))) :=
      congrArg _ (funext (fun x => sum_swap k n _))
    _ = sumB n (fun y => sumB n (fun x => sumB k (fun z => sumB k (fun v => f (x,z) (y,v))))) :=
      sum_swap n n _
    _ = sumB n (fun y => sumB n (fun x => sumB k (fun v => sumB k (fun z => f (x,z) (y,v))))) :=
      congrArg _ (funext (fun y => congrArg _ (funext (fun x => sum_swap k k _))))
    _ = _ := congrArg _ (funext (fun y => sum_swap n k _))

theorem sum_scan (n k : Nat) (b : Bits n) (f : Bits n × Bits k → Nat) :
    grid n k (fun p => f (scan k n b p)) = grid n k f := by
  have eq (p q : Bits n × Bits k) : q = scan k n b p ↔ p = unscan k n b q := by
    constructor
    · rintro rfl; exact (block_inverse k n b p).1.symm
    · rintro rfl; exact (block_inverse k n b q).2.symm
  have entry (p q : Bits n × Bits k) :
      (if q=scan k n b p then f q else 0) =
      (if p=unscan k n b q then f q else 0) := by
    by_cases h : q=scan k n b p
    · rw [ite_eq_left h,ite_eq_left ((eq p q).mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun e => h ((eq p q).mpr e))]
  have collapse (t : Bits n × Bits k) :
      grid n k (fun q => if q=t then f q else 0) = f t := by
    calc
      _ = grid n k (fun q => if q=t then f t else 0) := by
        apply congrArg _
        funext q
        by_cases h : q=t <;> simp [h]
      _ = f t := grid_point n k t (f t)
  calc
    _ = grid n k (fun p => grid n k (fun q => if q=scan k n b p then f q else 0)) := by simp only [collapse]
    _ = grid n k (fun q => grid n k (fun p => if q=scan k n b p then f q else 0)) := grid_swap n k _
    _ = _ := by simp only [entry,grid_point]

private theorem sq_add (a b : Nat) : (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  have h (x y : Nat) : (x+(x+y))*(x+(x+y)) ≤ 2*(x*x+(x+y)*(x+y)) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.mul_comm y x]
    omega
  rcases Nat.le_total a b with ab | ba
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ab
    exact h a y
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ba
    simpa [Nat.add_comm] using h b y

private theorem sq_sum (k : Nat) (f : Bits k → Nat) :
    sumB k (fun z => f z*f z) ≤ sumB k f * sumB k f ∧
    sumB k f * sumB k f ≤ 2^k * sumB k (fun z => f z*f z) := by
  induction k with
  | zero => simp [sumB]
  | succ k ih =>
    have a := ih (fun z => f (false,z))
    have b := ih (fun z => f (true,z))
    constructor
    · simp only [sumB, Nat.add_mul,Nat.mul_add]
      omega
    · exact Nat.le_trans (sq_add _ _) (by simpa only [sumB,Nat.pow_succ,Nat.mul_assoc,
        Nat.mul_add,Nat.two_mul] using Nat.mul_le_mul_left 2 (Nat.add_le_add a.2 b.2))

/-- Unnormalized remote weights, with M=2^k possible starting interiors
for a fixed distant trace. The physical weights are Q/M. -/
def remoteWeight (n k : Nat) (b : Bits n) (w : Bits n → Nat) (v : Bits n) :=
  sumB k (fun z => w (scan k n b (v,z)).1)

theorem collision_bounds (n k : Nat) (b : Bits n) (w : Bits n → Nat) :
    let q := remoteWeight n k b w
    let s := sumB n (fun x => w x*w x)
    2^k*s ≤ sumB n (fun x => q x*q x) ∧
      sumB n (fun x => q x*q x) ≤ 2^k*(2^k*s) := by
  let f (v : Bits n) (z : Bits k) := w (scan k n b (v,z)).1
  have total : sumB n (fun v => sumB k (fun z => f v z*f v z)) =
      2^k * sumB n (fun x => w x*w x) := by
    calc
      _ = grid n k (fun q => w q.1*w q.1) := sum_scan n k b _
      _ = _ := by simp only [grid,sum_const,sum_mul]
  constructor
  · rw [←total]
    exact sum_mono _ _ _ (fun v => (sq_sum k (f v)).1)
  · rw [← total, ← sum_mul]
    exact sum_mono _ _ _ (fun v => (sq_sum k (f v)).2)


/-- For a binary next answer, the unnormalized Bayes error is the sum over
histories of the smaller of its two answer masses. Passing both answers
through the same channel cannot reduce this error after normalization. -/
theorem forecast_bound (n k : Nat) (b : Bits n) (zero one : Bits n → Nat) :
    2^k * sumB n (fun x => min (zero x) (one x)) ≤
      sumB n (fun v => min (remoteWeight n k b zero v) (remoteWeight n k b one v)) := by
  let z (v : Bits n) (s : Bits k) := zero (scan k n b (v,s)).1
  let o (v : Bits n) (s : Bits k) := one (scan k n b (v,s)).1
  calc
    _ = grid n k (fun p => min (zero p.1) (one p.1)) := by simp only [grid,sum_const,sum_mul]
    _ = sumB n (fun v => sumB k (fun s => min (z v s) (o v s))) := (sum_scan n k b _).symm
    _ ≤ _ := sum_mono _ _ _ (fun v => Nat.le_min.mpr
      ⟨sum_mono _ _ _ (fun s => Nat.min_le_left (z v s) (o v s)),
       sum_mono _ _ _ (fun s => Nat.min_le_right (z v s) (o v s))⟩)

end PairRateChannel
