import OnePhase

/-! Agreement between two observation streams bounds a pair of ranks.
    After the bounds saturate, unequal kicks force a six-periodic tail. -/
namespace OnePhase
open Ruliology.CellularAutomata Rule30Jen Rule30Ether
open Rule30AlternatingArrivals Rule30AlternatingArrivalsTables Rule30UniformEntry
open Rule30DrivenPrefix (step)

abbrev Path (x : Nat → Nat) := ∀ k, (x k,x (k+1)) ∈ edges
def W (T k : Nat) := T+2*k+1
def row (T k : Nat) := code trueRight (W T k) 7
theorem walk {T : Nat} (h : AltCenter T) {k : Nat} (hk : 35 ≤ k) :
    (row T k, row T (k+1)) ∈ edges := by
  have mem : code trueRight (W T k) 12 ∈ closedSet := uniform_entry trueRight_isR30 h.alt hk
  have a := List.all_eq_true.mp covers _ mem
  simp only [List.contains_iff_mem] at a
  have h0 : trueRight (W T k) 0 = false := (h k).2
  have h1 : trueRight (W T k+1) 0 = true := by
    rw [show W T k+1 = T+2*(k+1) by unfold W; omega]
    exact (h (k+1)).1
  have b := fits_code trueRight (W T k) 12
  have d := fits_step (L := 10) trueRight_isR30 h1 (fits_step (L := 11) trueRight_isR30 h0 b)
  have g : 128 = 2^7 := by decide
  unfold row
  rw [show W T (k+1) = W T k+2 by unfold W; omega,
    ← code_of_fits b (show 7 ≤ 12 by decide), ← code_of_fits d (show 7 ≤ 10 by decide), ← g]
  exact a

theorem gate_bit (T k : Nat) : gate trueRight T k = decide (row T k % 2 = 1) := by
  have h := fits_code trueRight (W T k) 7 0 (by decide)
  show trueRight (W T k) 1 = _
  rw [← h]
  apply Bool.eq_iff_iff.mpr
  simp [row,Nat.testBit]
  exact ⟨fun g => decide_eq_true g, fun g => of_decide_eq_true g⟩

variable {c : Cert} {x y : Nat → Nat}
abbrev atPair (c : Cert) (x y : Nat → Nat) (k : Nat) := field c (x k) (y k)

theorem local_step (hc : valid c) (px : Path x) (py : Path y) (k : Nat)
    (h : matchAt c (x k) (y k)) :
    let a := atPair c x y k
    let b := atPair c x y (k+1)
    (0 < past a ∧ 0 < future a) ∧
    (full c a → ((cycleCode a = 0 → x k%2 = y k%2) ∧
      (cycleCode a ≠ 0 → cycleCode a%2 = x k%2))) ∧
    (matchAt c (x (k+1)) (y (k+1)) →
      (c.L < past b ∨ past a < past b) ∧ (c.R < future a ∨ future b < future a) ∧
      (full c a → full c b → cycleCode a ≠ 0 → cycleCode b = rotate (cycleCode a))) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp hc _ (px k)) _ (py k)
  simp only [validStep, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at t
  dsimp only [atPair]
  refine ⟨t.1.1, fun fa => ?_, fun hb => ?_⟩
  · have p := t.1.2.resolve_left (by simp [fa])
    split at p <;> simp_all only [beq_iff_eq] <;> grind
  · have p := t.2.resolve_left (by simp [hb])
    refine ⟨p.1.1,p.1.2,fun fa fb ne => ?_⟩
    exact p.2.resolve_left (by simp [fa,fb,ne])

theorem saturates (hc : valid c) (px : Path x) (py : Path y) (k : Nat)
    (same : ∀ j, k ≤ j → j ≤ k+c.L+c.R → matchAt c (x j) (y j)) :
    full c (atPair c x y (k+c.L)) := by
  have f := local_step hc px py
  have past_ok : ∀ d, d ≤ c.L → d < past (atPair c x y (k+d)) := by
    intro d hd
    induction d with
    | zero => exact (f k (same _ (by omega) (by omega))).1.1
    | succ d ih =>
      have g := ((f (k+d) (same _ (by omega) (by omega))).2.2 (same _ (by omega) (by omega))).1
      specialize ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have future_ok : ∀ d j, k+c.L ≤ j → j+d = k+c.L+c.R → d < future (atPair c x y j) := by
    intro d
    induction d with
    | zero => intro j a b; exact (f j (same _ (by omega) (by omega))).1.2
    | succ d ih =>
      intro j a b
      specialize ih (j+1) (by omega) (by omega)
      have g := ((f j (same _ (by omega) (by omega))).2.2 (same _ (by omega) (by omega))).2.1
      omega
  exact decide_eq_true ⟨past_ok _ (by omega), future_ok c.R _ (by omega) rfl⟩

/-- A certificate with no cycle tags gives a bounded decoder even on a finite match. -/
theorem window (hc : valid c) (hi : instant c) (px : Path x) (py : Path y)
    (same : ∀ j, j ≤ c.L+c.R → matchAt c (x j) (y j)) :
    x c.L%2 = y c.L%2 := by
  have u := saturates hc px py 0 (fun j _ hj => same j (by omega))
  rw [Nat.zero_add] at u
  have g := List.all_eq_true.mp (List.all_eq_true.mp hi _ (px c.L)) _ (py c.L)
  exact ((local_step hc px py c.L (same _ (by omega))).2.1 u).1 (eq_of_beq g)

theorem roll : ∀ i : Fin 64, i.val ≠ 0 → rotate i.val ≠ 0 ∧
    rotate (rotate (rotate (rotate (rotate (rotate i.val))))) = i.val := by decide +kernel

theorem compare_paths (hc : valid c) (px : Path x) (py : Path y)
    (same : ∀ j, matchAt c (x j) (y j)) :
    (∀ j, c.L ≤ j → x j%2 = y j%2) ∨ (∃ N, ∀ j, N ≤ j → x (j+6)%2 = x j%2) := by
  let v := fun j => cycleCode (atPair c x y j)
  have hv (j) : v j < 64 := by
    unfold v cycleCode atPair field
    omega
  have sat (j) (h : c.L ≤ j) : full c (atPair c x y j) := by
    have t := saturates hc px py (j-c.L) (fun i _ _ => same i)
    rwa [Nat.sub_add_cancel h] at t
  have stepv (j) (h : c.L ≤ j) (h' : v j ≠ 0) : v (j+1) = rotate (v j) :=
    ((local_step hc px py j (same j)).2.2 (same _)).2.2 (sat _ h) (sat _ (by omega)) h'
  by_cases h : ∃ n, c.L ≤ n ∧ v n ≠ 0
  · obtain ⟨n,hn,ne⟩ := h
    have nz (j) (hj : n ≤ j) : v j ≠ 0 := by
      induction hj with
      | refl => exact ne
      | @step i hi ih =>
        rw [stepv i (Nat.le_trans hn hi) ih]
        exact (roll ⟨_,hv i⟩ ih).1
    have value (j) (hj : n ≤ j) : v j%2 = x j%2 :=
      ((local_step hc px py j (same j)).2.1 (sat _ (by omega))).2 (nz j hj)
    refine Or.inr ⟨n,fun j hj => ?_⟩
    have f (k) (hk : j ≤ k) := stepv k (by omega) (nz k (by omega))
    rw [← value _ (by omega), ← value j hj, f (j+5) (by omega), f (j+4) (by omega),
      f (j+3) (by omega), f (j+2) (by omega), f (j+1) (by omega), f j (by omega)]
    exact congrArg (· % 2) (roll ⟨_,hv j⟩ (nz j hj)).2
  · exact Or.inl fun j hj => ((local_step hc px py j (same j)).2.1 (sat j hj)).1
      (Classical.byContradiction fun ne => h ⟨j,hj,ne⟩)

theorem obstruction {T : Nat} (h : AltCenter T) (hc : valid c) (s : Nat → Bool)
    (align : ∀ i j, 35 ≤ i → 35 ≤ j → s i = s j → matchAt c (row T i) (row T j)) :
    ¬ EventuallyPeriodic s := by
  rintro ⟨N,p,hp,hper⟩
  let m := N+35
  let x := fun k => row T (m+k)
  let y := fun k => row T (m+p+k)
  have px : Path x := fun k => walk h (k := m+k) (by unfold m; omega)
  have py : Path y := fun k => walk h (k := m+p+k) (by unfold m; omega)
  have same : ∀ j, matchAt c (x j) (y j) := by
    intro j
    apply align _ _ (by unfold m; omega) (by unfold m; omega)
    rw [show m+p+j = m+j+p by omega, hper (m+j) (by unfold m; omega)]
  apply gate_not_periodic h
  rcases compare_paths hc px py same with q | ⟨n,q⟩
  · refine ⟨m+c.L,p,hp,fun k hk => ?_⟩
    specialize q (k-m) (by omega)
    unfold x y at q
    rw [show m+(k-m) = k by omega, show m+p+(k-m) = k+p by omega] at q
    rw [gate_bit, gate_bit, q]
  · refine ⟨m+n,6,by decide,fun k hk => ?_⟩
    specialize q (k-m) (by omega)
    unfold x at q
    rw [show m+(k-m) = k by omega, show m+(k-m+6) = k+6 by omega] at q
    rw [gate_bit,gate_bit,q]

open SecondReading
theorem nonempty {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k) : row T k ≠ 0 := by
  have mem : code trueRight (W T k) 12 ∈ closedSet := uniform_entry trueRight_isR30 h.alt hk
  have b := of_decide_eq_true (List.all_eq_true.mp bounded _ mem)
  unfold row
  rw [← code_of_fits (fits_code trueRight (W T k) 12) (show 7 ≤ 12 by decide)]
  exact b

def first (x n : Nat) : Bool :=
  x.testBit (zeros x n) && (List.range (zeros x n)).all fun j => !x.testBit j

theorem both_first : ∀ i : Fin 128, i.val ≠ 0 →
    (zeros i.val 7 < 7 ∧ first i.val 7 = true) ∧
    (zeros (step false i.val) 6 < 6 ∧ first (step false i.val) 6 = true) ∧
    (zeros i.val 7 % 2 + zeros (step false i.val) 6 % 2 + i.val%2 = 1) := by decide +kernel

theorem from_first {x t n : Nat} (hf : Fits trueRight t x n)
    (a : zeros x n < n ∧ first x n = true) : runLen t 0 = zeros x n := by
  have b := Bool.and_eq_true_iff.mp a.2
  have cellAt (j) (hj : j < n) : cell t (0+(j: Int)+1) = x.testBit j := by
    rw [hf j hj]
    simp [trueRight]
  apply runLen_eq
  · intro j hj
    rw [cellAt j (by have := a.1; omega)]
    have hh := List.all_eq_true.mp b.2 _ (List.mem_range.mpr hj)
    simpa using hh
  · rw [cellAt _ a.1]; exact b.1

theorem phase_lengths {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k) :
    runLen (W T k) 0 = zeros (row T k) 7 ∧
    runLen (W T k+1) 0 = zeros (step false (row T k)) 6 := by
  have hx := both_first ⟨row T k,code_lt ..⟩ (nonempty h hk)
  have f := fits_code trueRight (W T k) 7
  exact ⟨from_first f hx.1,from_first (fits_step trueRight_isR30 (show trueRight (W T k) 0 = false from
    (h k).2) f) hx.2.1⟩

theorem sum_one {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k) :
    runLen (W T k) 0 % 2 + runLen (W T k+1) 0 % 2 + (row T k)%2 = 1 := by
  rw [(phase_lengths h hk).1,(phase_lengths h hk).2]
  exact (both_first ⟨row T k,code_lt ..⟩ (nonempty h hk)).2.2

theorem digit_parity {t u : Nat} (ht : 0 < t) (hu : 0 < u) (clock : t%2 = u%2)
    (same : cell t 0 = cell u 0) (eq : binaryDigit 0 t = binaryDigit 0 u) :
    runLen t 0 % 2 = runLen u 0 % 2 := by
  rw [binaryDigit_eq (by omega) (by omega), binaryDigit_eq (by omega) (by omega)] at eq
  unfold binaryReading eastDepthOdd at eq
  rw [same] at eq
  cases cell u 0 <;> simp at eq <;> omega

theorem compatible {a b : Bool} (h : a = b) : (obs a &&& obs b) != 0 := by
  subst b
  cases a <;> rfl

theorem white_digit {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (fun k => binaryDigit 0 (W T k)) := by
  apply obstruction h white_ok
  intro i j hi hj eq
  have d := digit_parity (t := W T i) (u := W T j) (by unfold W; omega) (by unfold W; omega)
    (by unfold W; omega) ((h i).2.trans (h j).2.symm) eq
  rw [(phase_lengths h hi).1,(phase_lengths h hj).1] at d
  show (whiteObs _ &&& whiteObs _) != 0
  unfold whiteObs
  rw [d]
  exact compatible rfl

theorem black_digit {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (fun k => binaryDigit 0 (W T k+1)) := by
  apply obstruction h black_ok
  intro i j hi hj eq
  have blackAt (k) : cell (W T k+1) 0 = true := by
    rw [show W T k+1=T+2*(k+1) by unfold W; omega]; exact (h (k+1)).1
  have d := digit_parity (t := W T i+1) (u := W T j+1) (by omega) (by omega)
    (by unfold W; omega) ((blackAt i).trans (blackAt j).symm) eq
  rw [(phase_lengths h hi).2,(phase_lengths h hj).2] at d
  show (blackObs _ &&& blackObs _) != 0
  unfold blackObs
  rw [d]
  exact compatible rfl

/-- Any choice of the missing bits, independently at every sample, is allowed. -/
def accepts (v : Nat) (b : Bool) := (v &&& obs b) != 0
theorem compatible_answers {a b : Nat} {p q : Bool} (ha : accepts a p) (hb : accepts b q)
    (h : p = q) : (a &&& b) != 0 := by
  subst q
  unfold accepts at ha hb
  cases p <;> replace ha := bne_iff_ne.mp ha <;> replace hb := bne_iff_ne.mp hb
  all_goals
    have aux {k n : Nat} (u : n &&& 2^k ≠ 0) : n.testBit k = true := by
      apply Classical.byContradiction
      intro nh
      apply u
      apply Nat.eq_of_testBit_eq
      intro j
      simp [Nat.testBit_and, Nat.testBit_two_pow]
      grind
    first
    | have ah := aux (k:=0) ha
      have bh := aux (k:=0) hb
      apply bne_iff_ne.mpr
      intro e
      have := congrArg (fun n : Nat => n.testBit 0) e
      simp only [Nat.testBit_and, ah, bh] at this
      contradiction
    | have ah := aux (k:=1) ha
      have bh := aux (k:=1) hb
      apply bne_iff_ne.mpr
      intro e
      have := congrArg (fun n : Nat => n.testBit 1) e
      simp only [Nat.testBit_and, ah, bh] at this
      contradiction

theorem sparse_both {T : Nat} (h : AltCenter T) (s : Nat → Bool) :
    ((∀ k, 35 ≤ k → accepts (sparseObs (row T k)) (s k)) → ¬ EventuallyPeriodic s) ∧
    ((∀ k, 35 ≤ k → accepts (sparseBObs (row T k)) (s k)) → ¬ EventuallyPeriodic s) := by
  constructor
  · intro q
    exact obstruction h sparse_ok s fun i j hi hj => compatible_answers (q i hi) (q j hj)
  · intro q
    exact obstruction h sparseB_ok s fun i j hi hj => compatible_answers (q i hi) (q j hj)

theorem simple {T : Nat} (h : AltCenter T) (hc : valid c) (b : Nat → Bool)
    (eq : ∀ x, c.read x = obs (b x)) :
    ¬ EventuallyPeriodic (fun k => b (row T k)) := by
  apply obstruction h hc
  intro i j _ _ same
  unfold matchAt
  rw [eq,eq,same]
  exact compatible rfl

theorem leading_tests {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (fun k => decide (row T k%4 = 2)) ∧
    ¬ EventuallyPeriodic (fun k => decide (row T k%4 = 0)) ∧
    ¬ EventuallyPeriodic (fun k => !((row T k).testBit 0) &&
      ((row T k).testBit 1 || !((row T k).testBit 2))) := by
  exact ⟨simple h short_ok (fun x => decide (x%4 = 2)) (fun _ => rfl),
         simple h pair_ok (fun x => decide (x%4 = 0)) (fun _ => rfl),
         simple h cut_ok (fun x => !x.testBit 0 && (x.testBit 1 || !x.testBit 2)) (fun _ => rfl)⟩

theorem lengths :
    (white.L, white.R) = (2,4) ∧ (sparse.L, sparse.R) = (4,6) ∧
    (pair.L, pair.R) = (5,3) ∧ (cut.L, cut.R) = (2,2) := by decide +kernel

theorem finite_windows :
    ∀ cert ∈ [white,sparse,pair,cut], ∀ a b : Nat → Nat, Path a → Path b →
    (∀ i, i ≤ cert.L+cert.R → matchAt cert (a i) (b i)) →
    a cert.L%2 = b cert.L%2 := by
  have h := no_loops
  simp only [Bool.and_eq_true] at h
  intro cert mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact fun _ _ => window white_ok h.1.1.1
  · exact fun _ _ => window sparse_ok h.1.1.2
  · exact fun _ _ => window pair_ok h.1.2
  · exact fun _ _ => window cut_ok h.2

end OnePhase
