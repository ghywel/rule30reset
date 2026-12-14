/-!
Propagation of a common physical period through the two-time sum of emitted
corrections. The inputs are a periodic driving term and periodic kernels
on a prefix (see README for their construction). All times are parent times.
-/
namespace SourceClock

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity f n) (f n)

def repeats (p : Nat) (f : Nat → Bool) := ∀ t, f (t+p) = f t

private theorem same {f g : Nat → Bool} (n : Nat) (h : ∀ j, j < n → f j = g j) :
    parity f n = parity g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity, parity, h n (by omega), ih (fun j hj => h j (by omega))]

private theorem split (f : Nat → Bool) (n m : Nat) :
    parity f (n+m) = xor (parity f n) (parity (fun j => f (n+j)) m) := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    rw [← Nat.add_assoc, parity, ih, parity]
    cases parity f n <;> cases parity (fun j => f (n+j)) m <;> cases f (n+m) <;> rfl

private theorem twice {f : Nat → Bool} {p : Nat} (h : repeats p f) :
    repeats (2*p) (parity f) := by
  intro t
  rw [Nat.two_mul, ← Nat.add_assoc, split _ (t+p), split _ t]
  have eq : (fun j => f (t+p+j)) = (fun j => f (t+j)) := by
    funext j
    rw [show t+p+j=t+j+p by omega, h]
  rw [eq]
  cases parity f t <;> cases parity (fun j => f (t+j)) p <;> rfl

private theorem liftPeriod {p q : Nat} {f : Nat → Bool} (h : repeats p f) (d : p ∣ q) :
    repeats q f := by
  obtain ⟨k,rfl⟩ := d
  intro t
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

/-- At level j only k≤j-2 can supply a within-wave pair. Kernel K j k r t
is extended periodically to all r,t. Only r<t contributes to the recursion. -/
theorem schedule (C A : Nat → Nat → Bool) (K : Nat → Nat → Nat → Nat → Bool)
    (P : Nat → Nat)
    (eqn : ∀ j t, C j t = xor (A j t) (parity (fun k =>
      parity (fun r => C k r && K j k r t) t) (j-1)))
    (base : ∀ j, repeats (P j) (A j))
    (time : ∀ j k, k < j-1 → ∀ r, repeats (P j) (K j k r))
    (launch : ∀ j k, k < j-1 → ∀ t, repeats (P j) (fun r => K j k r t))
    (div : ∀ j k, k < j-1 → 2*P k ∣ P j) :
    ∀ j, repeats (2*P j) (C j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro t
    have hp : P j ∣ 2*P j := Nat.dvd_mul_left _ _
    rw [eqn j (t+2*P j), eqn j t, liftPeriod (base j) hp t]
    congr 1
    apply same
    intro k hk
    have hc := liftPeriod (ih k (by omega)) (div j k hk)
    have h : repeats (P j) (fun r => C k r && K j k r t) := by
      intro r
      dsimp only
      have hl := launch j k hk t r
      dsimp only at hl
      rw [hc, hl]
    have ht : (fun r => C k r && K j k r (t+2*P j)) =
        (fun r => C k r && K j k r t) := by
      funext r
      rw [liftPeriod (time j k hk r) hp t]
    rw [ht]
    exact twice h t

end SourceClock
