import ColumnControl

namespace Rule30ColumnControl

/-- The changes of F on long intervals are uniformly sublinear in their length.
Each column and each desired slope may use its own additive constant. -/
def Flat (F : Nat → Int) : Prop :=
  ∀ M : Nat, ∃ b : Nat, ∀ t n : Nat,
    -((n:Int) + b) ≤ M * (F (t+n) - F t) ∧ M * (F (t+n) - F t) ≤ (n:Int) + b

private theorem bandMax (f : Nat → Int) (w : Nat) (hw : 0 < w) : ∃ m, m < w ∧ ∀ i, i < w → f i ≤ f m := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : w = 0
    · subst h; exact ⟨0, by omega, fun i hi => by rw [show i=0 by omega]; exact Int.le_refl _⟩
    · obtain ⟨m, hm, top⟩ := ih (by omega)
      by_cases c : f w ≤ f m
      · exact ⟨m, by omega, fun i hi => by
          by_cases e : i = w
          · subst e; exact c
          · exact top i (by omega)⟩
      · exact ⟨w, by omega, fun i hi => by
          by_cases e : i = w
          · subst e; exact Int.le_refl _
          · have := top i (by omega); omega⟩

private theorem window (F : Int → Nat → Int) (flat : ∀ i, Flat (F i)) (r : Nat) :
    ∃ q : Nat, 0 < q ∧ ∀ i : Int, -(r:Int) ≤ i → i ≤ r → ∀ t k : Nat, k ≤ q →
      -(q:Int) ≤ scale r * (F i (t+k) - F i t) ∧ scale r * (F i (t+k) - F i t) ≤ q := by
  let M := (2 * scale r).toNat
  have pos := scale_pos r
  have mc : (M:Int) = 2 * scale r := by unfold M; omega
  let b (i : Int) := Classical.choose (flat i M)
  obtain ⟨j, _, top⟩ := bandMax (fun j => (b ((j:Int) - r) : Int)) (2*r+1) (by omega)
  refine ⟨b ((j:Int) - r) + 1, by omega, fun i lo hi t k hk => ?_⟩
  have maxi := top (i+r).toNat (by omega)
  rw [show ((i+r).toNat:Int) - r = i by omega] at maxi
  have h : -((k:Int) + b i) ≤ M * (F i (t+k) - F i t) ∧
      M * (F i (t+k) - F i t) ≤ (k:Int) + b i := Classical.choose_spec (flat i M) t k
  rw [mc, Int.mul_assoc] at h
  omega

private theorem smooth (f : Nat → Int) (q a n : Nat)
    (small : ∀ t k : Nat, k ≤ q → -(q:Int) ≤ f (t+k) - f t ∧ f (t+k) - f t ≤ q) :
    let p := fun t => f (t+q) - f t;
    -(2*(q:Int)*q) ≤ sumFrom p a n - q * (f (a+n) - f a) ∧
      sumFrom p a n - q * (f (a+n) - f a) ≤ 2*(q:Int)*q := by
  have offset (t : Nat) :
      -((q:Int)*q) ≤ sumFrom f t q - q*f t ∧ sumFrom f t q - q*f t ≤ (q:Int)*q := by
    have h := abs_sum (f := fun j => f j - f t) (c := q) (k := t) (n := q) fun j h1 h2 => by
      simpa [Nat.add_sub_of_le h1] using small t (j-t) (by omega)
    simp only [Int.sub_eq_add_neg, sumFrom_add, sumFrom_const, Int.mul_neg] at h
    omega
  have eq := sumFrom_split f a n q
  rw [Nat.add_comm n q, sumFrom_split] at eq
  have x := offset a
  have y := offset (a+n)
  dsimp
  simp only [Int.sub_eq_add_neg, sumFrom_add, sumFrom_neg, sumFrom_shift]
  constructor <;> grind

/-- If the extra error incurred on stage r is at most B r, choose common start dates
late enough that cumulative error is little-o of g, even for columns joining late. -/
private theorem slowStages (B : Nat → Int) (bp : ∀ r, 0 ≤ B r) (g : Nat → Nat)
    (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ T : Nat → Nat, (∀ r, T r < T (r+1)) ∧ ∀ E : Nat → Int, ∀ m : Nat,
      (∀ r, m ≤ r → ∀ k, T r + k ≤ T (r+1) →
        -B r ≤ E (T r + k) - E (T r) ∧ E (T r + k) - E (T r) ≤ B r) →
      ∀ M : Nat, ∃ N, ∀ n, N ≤ n → -(g n : Int) ≤ M * E n ∧ M * E n ≤ g n := by
  let S (r : Nat) := sumFrom B 0 r
  have step (r : Nat) : S (r+1) = S r + B r := by simp only [S, sumFrom_last, Nat.zero_add]
  have nn (r : Nat) : 0 ≤ S r := by
    induction r with
    | zero => exact Int.le_refl _
    | succ r ih => rw [step]; have := bp r; omega
  let need (r : Nat) := Classical.choose (grow ((r:Int)*(r + S (r+1))).toNat)
  let T : Nat → Nat := fun r => Nat.rec 0 (fun j t => t+1+need (j+1)) r
  have eq (r : Nat) : T (r+1) = T r + 1 + need (r+1) := rfl
  have up (r : Nat) : T r < T (r+1) := by rw [eq]; omega
  refine ⟨T, up, fun E m h M => ?_⟩
  have start (d : Nat) : -(E (T m)).natAbs - S (m+d) ≤ E (T (m+d)) ∧
      E (T (m+d)) ≤ (E (T m)).natAbs + S (m+d) := by
    induction d with
    | zero => simp only [Nat.add_zero]; have := nn m; omega
    | succ d ih =>
      have u := up (m+d)
      have a := h (m+d) (by omega) (T (m+d+1) - T (m+d)) (by omega)
      rw [Nat.add_sub_of_le (Nat.le_of_lt u)] at a
      rw [← Nat.add_assoc, step]; omega
  refine ⟨T (m+M+(E (T m)).natAbs+1), fun n hn => ?_⟩
  obtain ⟨r, hr, lo, hi⟩ := locate (T := T) (s := m+M+(E (T m)).natAbs+1) (n := n) up hn
  have e := h r (by omega) (n-T r) (by omega)
  rw [Nat.add_sub_of_le lo] at e
  have a := start (r-m)
  rw [Nat.add_sub_of_le (show m ≤ r by omega)] at a
  have b : -((r:Int)+S (r+1)) ≤ E n ∧ E n ≤ (r:Int)+S (r+1) := by rw [step]; omega
  have c : need r ≤ n := by cases r with
    | zero => omega
    | succ r => rw [eq] at lo; omega
  have late := Classical.choose_spec (grow ((r:Int)*(r+S (r+1))).toNat) n c
  have size := Int.mul_le_mul_of_nonneg_right (show (M:Int) ≤ r by omega)
    (show 0 ≤ (r:Int)+S (r+1) by have := nn (r+1); omega)
  have l := Int.mul_le_mul_of_nonneg_left b.1 (show 0 ≤ (M:Int) by omega)
  have u := Int.mul_le_mul_of_nonneg_left b.2 (show 0 ≤ (M:Int) by omega)
  rw [Int.mul_neg] at l
  omega

/-- Prescribe a different integer lead curve for every physical column. If the changes
are uniformly sublinear on long intervals, one history tracks each curve to error o(g(n))
for ANY divergent allowance g. Thresholds may depend on the column. -/
theorem trackCurves (F : Int → Nat → Int) (flat : ∀ i, Flat (F i))
    (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
    ∀ i : Int, ∀ M : Nat, ∃ N, ∀ n : Nat, N ≤ n →
      -(g n : Int) ≤ M * (lead x i n - F i n) ∧ M * (lead x i n - F i n) ≤ g n := by
  let q (r : Nat) := Classical.choose (window F flat r)
  have win (r : Nat) := Classical.choose_spec (window F flat r)
  have pos (r : Nat) : 0 < (q r : Int) := by exact_mod_cast (win r).1
  let B (r : Nat) := slack r + 2*(q r:Int)
  have bp (r : Nat) : 0 ≤ B r := by have := slack_nonneg r; unfold B; omega
  obtain ⟨T, up, slow⟩ := slowStages B bp g grow
  let p (r : Nat) (i : Int) (t : Nat) := F i (t+q r) - F i t
  obtain ⟨x, right, fit⟩ := stages T (fun r => Nat.le_of_lt (up r)) (fun r => q r) pos p
    (fun r i t lo hi _ => (win r).2 i lo hi t (q r) (Nat.le_refl _)) R
  refine ⟨x, right, fun i => slow (fun n => lead x i n - F i n) i.natAbs ?_⟩
  intro r hr k hk
  have W := (win r).2 i (by omega) (by omega)
  have localBound : ∀ t j : Nat, j ≤ q r → -(q r:Int) ≤ F i (t+j) - F i t ∧
      F i (t+j) - F i t ≤ q r := by
    intro t j hj
    have h := W t j hj
    change -(q r:Int) ≤ scale r * _ ∧ scale r * _ ≤ (q r:Int) at h
    have z := Int.mul_nonneg (show 0 ≤ scale r - 1 by have := scale_pos r; omega)
      (show 0 ≤ (q r:Int) by omega)
    constructor <;> apply cancel_scale (r := r) <;> grind
  have a := smooth (F i) (q r) (T r) k localBound
  have b := fit r i (by omega) (by omega) k hk
  simp only [p] at b
  dsimp only at a
  unfold lead B
  rw [sumFrom_split, Nat.zero_add]
  constructor <;> apply Int.le_of_mul_le_mul_left _ (pos r) <;> grind

end Rule30ColumnControl
#print axioms Rule30ColumnControl.trackCurves
