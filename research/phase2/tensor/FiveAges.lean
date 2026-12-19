module

public import Ages
public import Five

/-!
# One recording length for every copy

Discard any common prefix of the sampled streams. At arbitrarily large
N each copy alone identifies the start among 0,…,N−1 from N−1 samples.
This also holds after a common finite chain of positive-lag differences.
These filtered streams coincide and have linear complexity strictly
above half their length at common arbitrarily large lengths. The
unfiltered streams simultaneously reach at least half, rounded up.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30WhitePhaseComplexity Rule30BerlekampMassey

/-- The reference stream is itself among the copies. -/
theorem westCopy (a P : Nat) : Copy a P (-1) 4 :=
  ⟨false, fun _ => (Bool.false_xor _).symm⟩

/-- Discard s initial samples, then read site i at offset d. -/
abbrev recording (a P s : Nat) (i : Int) (d : Nat) :=
  fun k => cell (a+P*(s+k)+d) i

private theorem copyEq {a P : Nat} {i : Int} {d : Nat} (c : Copy a P i d) (s : Nat) :
    ∃ z : Bool, ∀ k, recording a P s i d k = (z ^^ dropSamples s (west (a+4) P) k) := by
  obtain ⟨z, h⟩ := c
  refine ⟨z, fun k => ?_⟩
  change cell (a+P*(s+k)+d) i = (z ^^ cell (a+4+P*(s+k)) (-1))
  rw [h, show a+P*(s+k)+4 = a+4+P*(s+k) by omega]

private theorem liveTail {a P : Nat} (h : Five a P) (s : Nat) :
    ¬ EventuallyPeriodic (dropSamples s (west (a+4) P)) := by
  rintro ⟨u, q, hq, per⟩
  apply h.1
  refine ⟨s+u, q, hq, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  rw [Nat.add_assoc]
  exact per k (by omega)

/-- The length N works simultaneously for all the sites and offsets.
The observer sees just one of the streams. -/
theorem fiveAges {a P : Nat} (h : Five a P) (s M : Nat) :
    ∃ N ≥ M, ∀ (i : Int) (d : Nat), Copy a P i d →
      ∀ j < N, ∀ l < N, (∀ k, k+1 < N →
        cell (a+P*(s+(j+k))+d) i = cell (a+P*(s+(l+k))+d) i) → j = l := by
  obtain ⟨N, hN, unique⟩ := ages _ (liveTail h s) M
  refine ⟨N, hN, fun i d c j hj l hl same => unique j hj l hl (fun k hk => ?_)⟩
  obtain ⟨z, e⟩ := copyEq c s
  apply (Bool.xor_right_inj (x := z)).mp
  rw [← e, ← e]
  exact same k hk

-- In the kit's convention an entry d in a difference chain means lag d+1.
private theorem cancelSign {f g : Nat → Bool} {z : Bool}
    (h : ∀ k, f k = (z ^^ g k)) (b : Nat) (bs : List Nat) :
    differences (b::bs) f = differences (b::bs) g := by
  induction bs generalizing b with
  | nil =>
    funext k
    simp only [differences, h]
    have cancel : ∀ x y z : Bool, (z ^^ x ^^ (z ^^ y)) = (x ^^ y) := by decide
    exact cancel _ _ _
  | cons d ds ih =>
    rw [differences, ih d]
    rfl

/-- The same nonempty difference chain removes every complement. -/
theorem copyDifferences {a P : Nat} {i : Int} {d : Nat} (c : Copy a P i d)
    (s b : Nat) (bs : List Nat) :
    differences (b::bs) (recording a P s i d) =
      differences (b::bs) (dropSamples s (west (a+4) P)) := by
  obtain ⟨_, e⟩ := copyEq c s
  exact cancelSign e b bs

private theorem highTail {a P : Nat} (h : Five a P) (s b : Nat) (bs : List Nat) (M : Nat) :
    ∃ n ≥ M, n < 2 * linComp (differences (b::bs) (dropSamples s (west (a+4) P))) n := by
  apply Classical.byContradiction
  intro no
  apply h.1
  exact (low_iff _).mp ⟨s, b, bs, M, fun n hn =>
    Nat.le_of_not_gt (fun gt => no ⟨n, hn, gt⟩)⟩

/-- For every fixed chain and deletion, one prefix length certifies
strictly above half linear complexity at every copy. -/
theorem fiveHigh {a P : Nat} (h : Five a P) (s b : Nat) (bs : List Nat) (M : Nat) :
    ∃ n ≥ M, ∀ (i : Int) (d : Nat), Copy a P i d →
      n < 2 * linComp (differences (b::bs) (recording a P s i d)) n := by
  obtain ⟨n, hn, high⟩ := highTail h s b bs M
  refine ⟨n, hn, fun i d c => ?_⟩
  rwa [copyDifferences c]

-- Sliding the recurrence forward one tick and taking its XOR with the
-- original recurrence generates the one-step differences with the same taps.
private theorem diffDiscrepancy (f c : Nat → Bool) (L t : Nat) (ht : L ≤ t) :
    lfsrDiscrepancy (differences [0] f) L c t =
      (lfsrDiscrepancy f L c t ^^ lfsrDiscrepancy f L c (t+1)) := by
  have dist : ∀ x y a u v : Bool,
      ((x ^^ y) ^^ (a && (u ^^ v))) = ((x ^^ (a && u)) ^^ (y ^^ (a && v))) := by decide
  have step (m : Nat) (hm : m ≤ L+1) :
      xorRange m (fun i => tapCoeff L c i && (f (t-i) ^^ f (t-i+1))) =
        (xorRange m (fun i => tapCoeff L c i && f (t-i)) ^^
          xorRange m (fun i => tapCoeff L c i && f (t+1-i))) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [xorRange, ih (by omega), show t+1-m = t-m+1 by omega]
      exact dist _ _ _ _ _
  exact step (L+1) (Nat.le_refl _)

/-- Differencing n+1 samples gives n samples with no larger linear complexity. -/
theorem diffLinComp (f : Nat → Bool) (n : Nat) :
    linComp (differences [0] f) n ≤ linComp f (n+1) := by
  have gen := (berlekamp_massey_exact_minimality f (n+1)).2.1
  apply (berlekamp_massey_exact_minimality _ _).2.2.1 _ (bmRun f (n+1)).c
  intro t ht lt
  rw [diffDiscrepancy _ _ _ _ ht, gen t ht (by omega), gen (t+1) (by omega) (by omega)]
  rfl

/-- At common unbounded lengths, even the raw streams reach at least
half the length in linear complexity, with the half rounded up. -/
theorem fiveRawHigh {a P : Nat} (h : Five a P) (s M : Nat) :
    ∃ N ≥ M, ∀ (i : Int) (d : Nat), Copy a P i d →
      N ≤ 2 * linComp (recording a P s i d) N := by
  obtain ⟨n, hn, high⟩ := fiveHigh h s 0 [] M
  refine ⟨n+1, by omega, fun i d c => ?_⟩
  have := high i d c
  have := diffLinComp (recording a P s i d) n
  omega

/-- The age conclusion also applies to the filtered samples. The length
can depend on the common chain and need not be a high-complexity length. -/
theorem fiveDifferenceAges {a P : Nat} (h : Five a P) (s b : Nat) (bs : List Nat) (M : Nat) :
    ∃ N ≥ M, ∀ (i : Int) (d : Nat), Copy a P i d →
      ∀ j < N, ∀ l < N, (∀ k, k+1 < N →
        differences (b::bs) (recording a P s i d) (j+k) =
          differences (b::bs) (recording a P s i d) (l+k)) → j = l := by
  have live : ¬ EventuallyPeriodic (differences (b::bs) (dropSamples s (west (a+4) P))) := by
    intro per
    obtain ⟨B, bounded⟩ := (unbounded_linear_complexity_iff_problem1.1 _).mpr per
    obtain ⟨n, hn, high⟩ := highTail h s b bs (2*B)
    have := bounded n
    omega
  obtain ⟨N, hN, unique⟩ := ages _ live M
  refine ⟨N, hN, fun i d c => ?_⟩
  rwa [copyDifferences c]

end Ruliology.CellularAutomata.Rule30Entry
