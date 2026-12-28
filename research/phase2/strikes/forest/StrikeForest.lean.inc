/-! ### Dyadic period ideal, permanent-cluster fixed points, microscopic Euler laws, and barriers (E13.6) -/

/-! #### 1. Exact dyadic ideal of translation periods -/

/-- Any positive multiple of a translation period is also a translation period. -/
theorem follows_mul {q : Cell} {P : Nat} (h : Follows x q P) (k : Nat) (hk : 0 < k) :
    Follows x q (k * P) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun n hn => ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hm n hn
    | succ k' =>
      have prev := ih (by omega)
      have hmul : (k' + 1 + 1) * P = (k' + 1) * P + P := by rw [Nat.succ_mul]
      have e : n + 2 * ((k' + 1 + 1) * P) = (n + 2 * ((k' + 1) * P)) + 2 * P := by rw [hmul]; omega
      rw [e, hm _ (by omega), prev]
      exact Prod.ext (by omega) (by omega)

private theorem follows_sub {q : Cell} {P Q : Nat} (hP : Follows x q P) (hQ : Follows x q Q)
    (hle : P ≤ Q) : Follows x q (Q - P) := by
  obtain ⟨m1, hm1⟩ := hP
  obtain ⟨m2, hm2⟩ := hQ
  refine ⟨max m1 m2, fun n hn => ?_⟩
  have h1 := hm1 (n + 2 * (Q - P)) (by omega)
  have h2 := hm2 n (by omega)
  rw [show n + 2 * (Q - P) + 2 * P = n + 2 * Q by omega] at h1
  rw [h2] at h1
  have fst := congrArg Prod.fst h1
  have snd := congrArg Prod.snd h1
  simp only at fst snd
  exact Prod.ext (by omega) (by omega)

private theorem gcd_sub_right {a b : Nat} (h : a ≤ b) : Nat.gcd a (b - a) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left a (b - a)) ?_
    have h1 := Nat.gcd_dvd_left a (b - a)
    have h2 := Nat.gcd_dvd_right a (b - a)
    have := Nat.dvd_add h1 h2
    rwa [Nat.add_sub_of_le h] at this
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left a b) ?_
    exact Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)

/-- Translation periods are closed under greatest common divisor, with no boundary hypothesis. -/
theorem follows_gcd {q : Cell} {P Q : Nat} (hP : Follows x q P) (hQ : Follows x q Q) :
    Follows x q (Nat.gcd P Q) := by
  have aux : ∀ s P Q, P + Q = s → Follows x q P → Follows x q Q → Follows x q (Nat.gcd P Q) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro P Q hs hP hQ
      by_cases hp0 : P = 0
      · subst hp0; simpa using hQ
      by_cases hq0 : Q = 0
      · subst hq0; simpa using hP
      by_cases hle : P ≤ Q
      · rw [← gcd_sub_right hle]
        exact ih (P + (Q - P)) (by omega) P (Q - P) rfl hP (follows_sub hP hQ hle)
      · rw [Nat.gcd_comm, ← gcd_sub_right (show Q ≤ P by omega)]
        exact ih (Q + (P - Q)) (by omega) Q (P - Q) rfl hQ (follows_sub hQ hP (by omega))
  exact aux (P + Q) P Q rfl hP hQ

private theorem dvd_two_pow : ∀ {e d : Nat}, d ∣ 2 ^ e → ∃ j, j ≤ e ∧ d = 2 ^ j
  | 0, d, hd => by
    have : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨0, Nat.le_refl 0, this⟩
  | e + 1, d, hd => by
    by_cases hodd : d % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have hk : k ∣ 2 ^ e := by
        obtain ⟨c, hc⟩ := hd
        refine ⟨c, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc] at hc
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc
      obtain ⟨j, hj, rfl⟩ := dvd_two_pow hk
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have cop : Nat.gcd d 2 = 1 := by
        have h1 : Nat.gcd d 2 ∣ 2 := Nat.gcd_dvd_right d 2
        have h2 : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
        have hle : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) h1
        have hne0 : Nat.gcd d 2 ≠ 0 := by intro e0; rw [e0] at h1; exact absurd (Nat.eq_zero_of_zero_dvd h1) (by decide)
        have hne2 : Nat.gcd d 2 ≠ 2 := by
          intro e2; rw [e2] at h2; obtain ⟨k, hk⟩ := h2; omega
        omega
      have hcopPow : ∀ m, Nat.gcd d (2 ^ m) = 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.pow_succ]
          exact Nat.Coprime.mul_right ihm cop
      have hg := Nat.gcd_eq_left hd
      rw [hcopPow (e + 1)] at hg
      exact ⟨0, Nat.zero_le _, hg.symm⟩

private theorem least_pow_aux {q : Cell} : ∀ e, Follows x q (2 ^ e) →
    ∃ e0, e0 ≤ e ∧ Follows x q (2 ^ e0) ∧ ∀ k, k < e0 → ¬Follows x q (2 ^ k)
  | 0, h => ⟨0, Nat.le_refl 0, h, fun _ hk => by omega⟩
  | e + 1, h => by
    by_cases hprev : Follows x q (2 ^ e)
    · obtain ⟨e0, hle, hf, hmin⟩ := least_pow_aux e hprev
      exact ⟨e0, Nat.le_trans hle (Nat.le_succ _), hf, hmin⟩
    · refine ⟨e + 1, Nat.le_refl _, h, fun k hk hf => hprev ?_⟩
      have hd : 2 ^ k ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hd
      have hc0 : 0 < c := by
        by_cases h0 : c = 0
        · rw [h0, Nat.mul_zero] at hc
          have := Nat.two_pow_pos e; omega
        · omega
      rw [hc, Nat.mul_comm]
      exact follows_mul hf c hc0

private theorem follows_iff_dvd_of_least_pow {q : Cell} {e0 : Nat}
    (hf : Follows x q (2 ^ e0)) (hmin : ∀ k, k < e0 → ¬Follows x q (2 ^ k)) :
    ∀ P, 0 < P → (Follows x q P ↔ 2 ^ e0 ∣ P) := by
  intro P hP
  constructor
  · intro hFP
    have hg := follows_gcd hFP hf
    obtain ⟨j, hj, heq⟩ := dvd_two_pow (Nat.gcd_dvd_right P (2 ^ e0))
    by_cases hlt : j < e0
    · rw [heq] at hg
      exact absurd hg (hmin j hlt)
    · have hje : j = e0 := by omega
      rw [hje] at heq
      rw [← heq]
      exact Nat.gcd_dvd_left P (2 ^ e0)
  · rintro ⟨k, rfl⟩
    have hk : 0 < k := by
      by_cases h0 : k = 0
      · subst h0; simp at hP
      · omega
    rw [Nat.mul_comm]
    exact follows_mul hf k hk

/-- Every confined strike of a left-bounded row has a unique power of two `2 ^ e` whose multiples
are precisely its translation periods. -/
theorem confined_least_dyadic {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) (bound : Confined x q) :
    ∃ e : Nat, (∀ P, 0 < P → (Follows x q P ↔ 2 ^ e ∣ P)) ∧
      ∀ e', (∀ P, 0 < P → (Follows x q P ↔ 2 ^ e' ∣ P)) → e' = e := by
  obtain ⟨e, he⟩ := confined_dyadic left root b bound
  obtain ⟨e0, _, hf, hmin⟩ := least_pow_aux e he
  refine ⟨e0, follows_iff_dvd_of_least_pow hf hmin, fun e' he' => ?_⟩
  have h1 : 2 ^ e' ∣ 2 ^ e0 := (he' (2 ^ e0) (Nat.two_pow_pos _)).1 hf
  have h2 : 2 ^ e0 ∣ 2 ^ e' := (follows_iff_dvd_of_least_pow hf hmin (2 ^ e') (Nat.two_pow_pos _)).1
    ((he' (2 ^ e') (Nat.two_pow_pos _)).2 (Nat.dvd_refl _))
  have eqp : 2 ^ e' = 2 ^ e0 := Nat.dvd_antisymm h1 h2
  apply Classical.byContradiction
  intro hne
  by_cases hlt : e' < e0
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show e0 < e' by omega); omega

private theorem left_edge_black {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true) :
    ∀ t : Nat, evol x t (lo - t) = true
  | 0 => by simpa [evol] using root
  | t + 1 => by
    show rule (evol x t (lo - ↑(t + 1) - 1)) (evol x t (lo - ↑(t + 1))) (evol x t (lo - ↑(t + 1) + 1)) = true
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
      Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
      show lo - ↑(t + 1) + 1 = lo - t by omega, left_edge_black left root t]
    rfl

/-- Every power of two `2 ^ e` occurs arbitrarily late as the exact least translation period of a
black strike in any left-bounded row. -/
theorem attains_every_dyadic_least_period {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) (e N : Nat) :
    ∃ q : Cell, N ≤ q.1 ∧ Black x q ∧ ∀ P, 0 < P → (Follows x q P ↔ 2 ^ e ∣ P) := by
  cases e with
  | zero =>
    let q : Cell := (N, lo - N)
    have bq : Black x q := left_edge_black left root N
    have pr : PrefixReturn x q 1 := by
      intro z hz
      change z ≤ lo - N at hz
      change evol x (N + 1) (z - 1) = evol x N z
      by_cases ez : z = lo - N
      · rw [ez, show lo - N - 1 = lo - ↑(N + 1) by omega,
          left_edge_black left root (N + 1), left_edge_black left root N]
      · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left (N + 1) _ (by omega),
          Rule30FiniteConfigs.evol_eq_false_of_lt left N _ (by omega)]
    have f1 := follows_of_return left root bq (by decide) pr
    refine ⟨q, Nat.le_refl _, bq, fun P hP => ⟨fun _ => Nat.one_dvd P, fun _ => ?_⟩⟩
    simpa [Nat.mul_one] using follows_mul f1 P hP
  | succ e =>
    obtain ⟨q, hN, bq, h2, hn1⟩ := double_without_single left root (Nat.two_pow_pos e) N
    have hpow : 2 * 2 ^ e = 2 ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at h2
    refine ⟨q, hN, bq, follows_iff_dvd_of_least_pow h2 fun k hk hf => hn1 ?_⟩
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show k ≤ e by omega)
    have hc0 : 0 < c := by
      by_cases h0 : c = 0
      · rw [h0, Nat.mul_zero] at hc
        have := Nat.two_pow_pos e; omega
      · omega
    rw [hc, Nat.mul_comm]
    exact follows_mul hf c hc0

/-! #### 2. Escape transience and infinitely many confined clusters -/

/-- An unconfined strike does not merely reach unbounded depths; past a finite date it stays
strictly east of every fixed moving-edge depth. -/
theorem unconfined_past_every_wall {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) (esc : ¬Confined x q) (M : Nat) :
    ∃ T : Nat, ∀ n, T ≤ (strike x q n).1 → lo + M < diag (strike x q n) := by
  obtain ⟨j, T, hj, hw⟩ := walls left root (M + 1)
  refine ⟨T, fun n hn => ?_⟩
  have bn := strike_black b n
  have neWall : diag (strike x q n) ≠ lo + j := by
    intro eq
    unfold Black at bn
    unfold diag at eq
    rw [show (strike x q n).2 = lo + j - (strike x q n).1 by omega, (hw _ hn).1] at bn
    contradiction
  have notWest : ¬(diag (strike x q n) < lo + j) := by
    intro west
    apply esc
    refine confined_tail n ⟨lo + j, fun k => Int.le_of_lt ?_⟩
    have sw := side (J := lo + j) bn (fun t ht => (hw t (Nat.le_trans hn ht)).1) k
    exact sw.1 west
  omega

/-- All black strikes are confined iff any fixed column carries infinitely many pairwise unlinked
confined black starts. -/
theorem all_iff_infinitely_many_confined_on_column {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) (c : Int) :
    (∀ p, Black x p → Confined x p) ↔
      ∃ f : Nat → Cell, (∀ i, (f i).2 = c ∧ Black x (f i) ∧ Confined x (f i)) ∧
        ∀ i j, i ≠ j → ¬Linked (Black x) (f i) (f j) := by
  constructor
  · intro hall
    have step : ∀ T : Nat, ∃ p : Cell, T ≤ p.1 ∧ p.2 = c ∧ Black x p ∧ Confined x p := by
      intro T
      obtain ⟨t, ht, bt, ct⟩ := (all_iff_column left root c).1 hall T
      exact ⟨(t, c), ht, rfl, bt, ct⟩
    have leave : ∀ p : Cell, Black x p → Confined x p →
        ∃ T : Nat, ∀ t, T ≤ t → ¬Linked (Black x) p (t, c) := by
      intro p bp ⟨B, hB⟩
      exact bounded_strike_leaves_columns left root bp hB c
    -- Build a strictly growing sequence of pairwise unlinked confined cells on column c.
    let nextPair : (Nat × Cell) → (Nat × Cell) := fun st =>
      let p := Classical.choose (step st.1)
      let hp := Classical.choose_spec (step st.1)
      let T := Classical.choose (leave p hp.2.2.1 hp.2.2.2)
      (max (st.1 + 1) (max (p.1 + 1) T), p)
    let p0 := Classical.choose (step 0)
    let hp0 := Classical.choose_spec (step 0)
    let T0 := Classical.choose (leave p0 hp0.2.2.1 hp0.2.2.2)
    let seq : Nat → Nat × Cell := fun i => Nat.rec (max (p0.1 + 1) T0, p0) (fun _ st => nextPair st) i
    have hseq : ∀ i, (seq i).2.2 = c ∧ Black x (seq i).2 ∧ Confined x (seq i).2 ∧
        (seq i).2.1 < (seq i).1 ∧
        (∀ t, (seq i).1 ≤ t → ¬Linked (Black x) (seq i).2 (t, c)) ∧
        (∀ k, (seq i).1 ≤ (seq (i + 1 + k)).2.1) := by
      have mono1 : ∀ i, (seq i).1 ≤ (seq (i + 1)).1 := fun i => by
        change (seq i).1 ≤ (nextPair (seq i)).1
        unfold nextPair; exact Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)
      have mono : ∀ i k, (seq i).1 ≤ (seq (i + k)).1 := by
        intro i k; induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => exact Nat.le_trans ih (mono1 (i + k))
      have rowGe : ∀ i, (seq i).1 ≤ (seq (i + 1)).2.1 := fun i => by
        change (seq i).1 ≤ (Classical.choose (step (seq i).1)).1
        exact (Classical.choose_spec (step (seq i).1)).1
      intro i
      have core : (seq i).2.2 = c ∧ Black x (seq i).2 ∧ Confined x (seq i).2 ∧
          (seq i).2.1 < (seq i).1 ∧ ∀ t, (seq i).1 ≤ t → ¬Linked (Black x) (seq i).2 (t, c) := by
        cases i with
        | zero =>
          refine ⟨hp0.2.1, hp0.2.2.1, hp0.2.2.2, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _), ?_⟩
          intro t ht
          exact Classical.choose_spec (leave p0 hp0.2.2.1 hp0.2.2.2) t (Nat.le_trans (Nat.le_max_right _ _) ht)
        | succ i =>
          have hs := Classical.choose_spec (step (seq i).1)
          have hl := Classical.choose_spec (leave _ hs.2.2.1 hs.2.2.2)
          refine ⟨hs.2.1, hs.2.2.1, hs.2.2.2, ?_, ?_⟩
          · change (Classical.choose (step (seq i).1)).1 < (nextPair (seq i)).1
            unfold nextPair
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · intro t ht
            exact hl t (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) ht)
      refine ⟨core.1, core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2, fun k => ?_⟩
      exact Nat.le_trans (mono i k) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using rowGe (i + k))
    refine ⟨fun i => (seq i).2, fun i => ⟨(hseq i).1, (hseq i).2.1, (hseq i).2.2.1⟩, fun i j hij l => ?_⟩
    by_cases hlt : i < j
    · obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
      have hrow := (hseq i).2.2.2.2.2 k
      have hcol := (hseq (i + 1 + k)).1
      have hnl := (hseq i).2.2.2.2.1 (seq (i + 1 + k)).2.1 hrow
      have eqc : (seq (i + 1 + k)).2 = ((seq (i + 1 + k)).2.1, c) := Prod.ext rfl hcol
      dsimp only at l
      rw [eqc] at l
      exact hnl l
    · obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - j - 1, by omega⟩
      have hrow := (hseq j).2.2.2.2.2 k
      have hcol := (hseq (j + 1 + k)).1
      have hnl := (hseq j).2.2.2.2.1 (seq (j + 1 + k)).2.1 hrow
      have eqc : (seq (j + 1 + k)).2 = ((seq (j + 1 + k)).2.1, c) := Prod.ext rfl hcol
      dsimp only at l
      rw [eqc] at l
      exact hnl l.symm
  · rintro ⟨f, hf, hsep⟩
    refine (all_iff_column left root c).2 fun T => ?_
    apply Classical.byContradiction
    intro no
    have small : ∀ i, (f i).1 < T := by
      intro i
      apply Nat.lt_of_not_ge
      intro hge
      have hfi := hf i
      have eqc : f i = ((f i).1, c) := Prod.ext rfl hfi.1
      apply no
      refine ⟨(f i).1, hge, ?_, ?_⟩
      · rw [← eqc]; exact hfi.2.1
      · rw [← eqc]; exact hfi.2.2
    have inj : ∀ i j, i < T + 1 → j < T + 1 → (f i).1 = (f j).1 → i = j := by
      intro i j _ _ hr
      apply Classical.byContradiction
      intro hne
      have eqf : f i = f j := Prod.ext hr ((hf i).1.trans (hf j).1.symm)
      exact hsep i j hne (eqf ▸ Linked.refl (hf i).2.1)
    have := Rule30LeftUnbounded.pigeonhole T (T + 1) (fun i => (f i).1) (fun i _ => small i) inj
    omega

/-! #### 3. Exact permanent-cluster bijection via the P-row arrival map -/

/-- Left endpoint (in moving-edge coordinates) of the horizontal black run containing `j` on row `t`. -/
def leftEnd (x : Int → Bool) (lo : Int) (t : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if evol x t (lo - t + j) then leftEnd x lo t j else j + 1

/-- One-row first-arrival map in moving-edge coordinates (`arrive` in `census.cpp`). -/
def arrive1 (x : Int → Bool) (lo : Int) (t j : Nat) : Nat := leftEnd x lo t j + 1

/-- Multi-row first-arrival map over `m` rows starting from row `t`. -/
def arriveRows (x : Int → Bool) (lo : Int) : Nat → Nat → Nat → Nat
  | _, 0, j => j
  | t, m + 1, j => arriveRows x lo (t + 1) m (arrive1 x lo t j)

/-- Iterate a function on `Nat` `n` times. -/
def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => f (iterNat f n a)

private theorem iterNat_fixed {f : Nat → Nat} {u : Nat} (hu : f u = u) :
    ∀ r, iterNat f r u = u
  | 0 => rfl
  | r + 1 => by simp only [iterNat, iterNat_fixed hu r, hu]

private theorem leftEnd_le (lo : Int) (t : Nat) : ∀ j, leftEnd x lo t j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    unfold leftEnd; split
    · exact Nat.le_trans (leftEnd_le lo t j) (Nat.le_succ j)
    · exact Nat.le_refl _

/-- `leftEnd` is order-preserving on moving-edge indices. -/
theorem leftEnd_mono (lo : Int) (t : Nat) {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    leftEnd x lo t j₁ ≤ leftEnd x lo t j₂ := by
  induction j₂ with
  | zero =>
    obtain rfl : j₁ = 0 := by omega
    exact Nat.le_refl 0
  | succ j₂ ih =>
    by_cases heq : j₁ = j₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hle : j₁ ≤ j₂ := by omega
      change leftEnd x lo t j₁ ≤ if evol x t (lo - t + j₂) then leftEnd x lo t j₂ else j₂ + 1
      split
      · exact ih hle
      · exact Nat.le_trans (leftEnd_le lo t j₁) (Nat.le_succ_of_le hle)

/-- `arrive1` is order-preserving on moving-edge indices. -/
theorem arrive1_mono (lo : Int) (t : Nat) {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    arrive1 x lo t j₁ ≤ arrive1 x lo t j₂ :=
  Nat.succ_le_succ (leftEnd_mono lo t h)

/-- `arriveRows` is order-preserving for every row count `m`. -/
theorem arriveRows_mono (lo : Int) : ∀ m t {j₁ j₂ : Nat}, j₁ ≤ j₂ →
    arriveRows x lo t m j₁ ≤ arriveRows x lo t m j₂
  | 0, _, _, _, h => h
  | m + 1, t, _, _, h => arriveRows_mono lo m (t + 1) (arrive1_mono lo t h)

private theorem strike_leftEnd {lo : Int} (left : ∀ z, z < lo → x z = false) (t : Nat) :
    ∀ j : Nat, Black x (t, lo - t + j) →
      ∃ n, strike x (t, lo - t + j) n = (t, lo - t + leftEnd x lo t j) ∧
        evol x t (lo - t + leftEnd x lo t j - 1) = false ∧
        ∀ k, k ≤ n → (strike x (t, lo - t + j) k).1 = t
  | 0, _ => ⟨0, rfl,
      by simp only [leftEnd]; exact Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
      fun k hk => by cases k with | zero => rfl | succ _ => omega⟩
  | j + 1, hb => by
    cases hprev : evol x t (lo - t + j) with
    | false =>
      refine ⟨0, ?_, ?_, fun k hk => by cases k with | zero => rfl | succ _ => omega⟩
      · simp [strike, leftEnd, hprev]
      · simp only [leftEnd, hprev, Bool.false_eq_true, ite_false]
        rwa [show lo - t + ↑(j + 1) - 1 = lo - t + j by omega]
    | true =>
      obtain ⟨n, heq, hw, hrow⟩ := strike_leftEnd left t j hprev
      have h1 : strike x (t, lo - t + ↑(j + 1)) 1 = (t, lo - t + j) := by
        show next x (t, lo - t + ↑(j + 1)) = (t, lo - t + j)
        unfold next
        simp only [show lo - t + ↑(j + 1) - 1 = lo - t + j by omega, hprev, ite_true]
      refine ⟨1 + n, ?_, ?_, fun k hk => ?_⟩
      · rw [strike_add, h1]
        simpa [leftEnd, hprev] using heq
      · simpa [leftEnd, hprev] using hw
      · cases k with
        | zero => rfl
        | succ k =>
          rw [show k + 1 = 1 + k by omega, strike_add, h1]
          exact hrow k (by omega)

private theorem strike_arrive1_first {lo : Int} (left : ∀ z, z < lo → x z = false)
    {t j : Nat} (hb : Black x (t, lo - t + j)) :
    ∃ n, strike x (t, lo - t + j) n = (t + 1, lo - ↑(t + 1) + arrive1 x lo t j) ∧
      ∀ k, k < n → (strike x (t, lo - t + j) k).1 < t + 1 := by
  obtain ⟨n, heq, hw, hrow⟩ := strike_leftEnd left t j hb
  refine ⟨n + 1, ?_, fun k hk => by rw [hrow k (by omega)]; omega⟩
  rw [strike, heq]
  unfold next arrive1
  simp only [hw, Bool.false_eq_true, ite_false]
  exact Prod.ext rfl (by omega)

private theorem strike_arriveRows_first {lo : Int} (left : ∀ z, z < lo → x z = false) :
    ∀ m t j : Nat, Black x (t, lo - t + j) →
      ∃ n, strike x (t, lo - t + j) n = (t + m, lo - ↑(t + m) + arriveRows x lo t m j) ∧
        ∀ k, k < n → (strike x (t, lo - t + j) k).1 < t + m
  | 0, t, j, _ => ⟨0, by simp [strike, arriveRows], fun _ hk => by omega⟩
  | m + 1, t, j, hb => by
    obtain ⟨n1, he1, hlt1⟩ := strike_arrive1_first left hb
    have hb1 : Black x (t + 1, lo - ↑(t + 1) + arrive1 x lo t j) := by
      have := strike_black hb n1; rwa [he1] at this
    obtain ⟨n2, he2, hlt2⟩ := strike_arriveRows_first left m (t + 1) (arrive1 x lo t j) hb1
    refine ⟨n1 + n2, ?_, fun k hk => ?_⟩
    · rw [strike_add, he1, he2]
      exact Prod.ext (by omega) (by simp only [arriveRows]; omega)
    · by_cases hk1 : k < n1
      · exact Nat.lt_of_lt_of_le (hlt1 k hk1) (by omega)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n1 ≤ k by omega)
        rw [strike_add, he1]
        have := hlt2 r (by omega)
        omega

private theorem arriveRows_add (lo : Int) :
    ∀ m1 m2 t j, arriveRows x lo t (m1 + m2) j = arriveRows x lo (t + m1) m2 (arriveRows x lo t m1 j)
  | 0, m2, t, j => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | m1 + 1, m2, t, j => by
    rw [show m1 + 1 + m2 = (m1 + m2) + 1 by omega]
    simp only [arriveRows]
    rw [show m1 + m2 = m1 + m2 from rfl, arriveRows_add lo m1 m2 (t + 1) (arrive1 x lo t j),
      show t + 1 + m1 = t + (m1 + 1) by omega]

/-- Every orbit of a bounded order-preserving self-map on `Nat` reaches a fixed point in at most
`J` steps. -/
theorem monotone_iter_fixed {f : Nat → Nat} (mono : ∀ a b, a ≤ b → f a ≤ f b)
    {J j : Nat} (bdd : ∀ r, iterNat f r j < J) :
    ∃ r, r ≤ J ∧ f (iterNat f r j) = iterNat f r j := by
  by_cases h0 : f j = j
  · exact ⟨0, Nat.zero_le _, h0⟩
  · by_cases hup : j < f j
    · have inc : ∀ r, iterNat f r j ≤ iterNat f (r + 1) j := by
        intro r; induction r with
        | zero => exact Nat.le_of_lt hup
        | succ r ih => exact mono _ _ ih
      apply Classical.byContradiction
      intro no
      have strict : ∀ r, r ≤ J → j + r ≤ iterNat f r j := by
        intro r
        induction r with
        | zero => intro _; simp [iterNat]
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := inc r
          have hne : iterNat f (r + 1) j ≠ iterNat f r j := fun heq => no ⟨r, by omega, heq⟩
          omega
      have := strict J (Nat.le_refl _); have := bdd J; omega
    · have hdown : f j < j := by omega
      have dec : ∀ r, iterNat f (r + 1) j ≤ iterNat f r j := by
        intro r; induction r with
        | zero => exact Nat.le_of_lt hdown
        | succ r ih => exact mono _ _ ih
      apply Classical.byContradiction
      intro no
      have strict : ∀ r, r ≤ J → iterNat f r j + r ≤ j := by
        intro r
        induction r with
        | zero => intro _; simp [iterNat]
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := dec r
          have hne : iterNat f (r + 1) j ≠ iterNat f r j := fun heq => no ⟨r, by omega, heq⟩
          omega
      have := strict J (Nat.le_refl _); have := bdd 0; simp only [iterNat] at this; omega

/-- A verified white-walled `P`-periodic western strip `[0, J)` from tick `T` onward.
`return_wall` produces such a strip for every `P > 0`, and `cuts.py` verifies it directly on the
single seed at `(J, T, P) = (87866, 176968, 16)`. -/
structure PeriodicStrip (x : Int → Bool) (lo : Int) (J T P : Nat) : Prop where
  pos : 0 < P
  wall : ∀ t : Nat, T ≤ t → Ld x lo J t = false
  ret : ∀ q : Cell, T ≤ q.1 → diag q ≤ lo + J → PrefixReturn x q P
  cap : ∀ q : Cell, Black x q → PrefixReturn x q P → diag q < lo + J

/-- `return_wall` yields a `PeriodicStrip` for every left-bounded row and every positive clock `P`. -/
theorem exists_periodic_strip {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P : Nat} (pos : 0 < P) : ∃ J T, J ≤ 2 ^ P * 2 ^ P ∧ PeriodicStrip x lo J T P := by
  obtain ⟨J, T, hJ, hw, hcap, hret, _⟩ := return_wall left root pos
  exact ⟨J, T, hJ, ⟨pos, hw, hret, hcap⟩⟩

private theorem strip_evol_period {lo : Int} {J T P : Nat} (S : PeriodicStrip x lo J T P)
    {t j : Nat} (ht : T ≤ t) (hj : j ≤ J) :
    evol x (t + P) (lo - ↑(t + P) + j) = evol x t (lo - t + j) := by
  have hr := S.ret (t, lo - t + J) ht (by simp [diag]; omega) (lo - t + j) (by simp only; omega)
  simp only at hr
  rwa [show lo - t + j - P = lo - ↑(t + P) + j by omega] at hr

private theorem strip_evol_mul_period {lo : Int} {J T P : Nat} (S : PeriodicStrip x lo J T P)
    {t j : Nat} (ht : T ≤ t) (hj : j ≤ J) :
    ∀ k, evol x (t + k * P) (lo - ↑(t + k * P) + j) = evol x t (lo - t + j)
  | 0 => by simp
  | k + 1 => by
    rw [show t + (k + 1) * P = (t + k * P) + P by rw [Nat.succ_mul]; omega,
      strip_evol_period S (by omega) hj, strip_evol_mul_period S ht hj k]

private theorem strip_leftEnd_period {lo : Int} {J T P : Nat} (S : PeriodicStrip x lo J T P)
    {t : Nat} (ht : T ≤ t) : ∀ j, j ≤ J → leftEnd x lo (t + P) j = leftEnd x lo t j
  | 0, _ => rfl
  | j + 1, hj => by
    unfold leftEnd
    rw [strip_evol_period S ht (by omega)]
    split
    · exact strip_leftEnd_period S ht j (by omega)
    · rfl

private theorem strip_arriveRows_lt {lo : Int} (left : ∀ z, z < lo → x z = false)
    {J T P : Nat} (S : PeriodicStrip x lo J T P) {t m j : Nat}
    (ht : T ≤ t) (hj : j < J) (hb : Black x (t, lo - t + j)) :
    arriveRows x lo t m j < J := by
  obtain ⟨n, heq, _⟩ := strike_arriveRows_first left m t j hb
  have sw := side (J := lo + J) hb (fun u hu => by
    rw [show lo + J - u = lo - u + J by omega]
    exact S.wall u (Nat.le_trans ht hu)) n
  have h1 := sw.1 (by simp only; omega)
  rw [heq] at h1
  simp only at h1
  omega

private theorem strip_arriveRows_period {lo : Int} (left : ∀ z, z < lo → x z = false)
    {J T P : Nat} (S : PeriodicStrip x lo J T P) :
    ∀ m t j, T ≤ t → j < J → Black x (t, lo - t + j) →
      arriveRows x lo (t + P) m j = arriveRows x lo t m j
  | 0, _, _, _, _, _ => rfl
  | m + 1, t, j, ht, hj, hb => by
    simp only [arriveRows]
    have ha1 : arrive1 x lo (t + P) j = arrive1 x lo t j :=
      congrArg (· + 1) (strip_leftEnd_period S ht j (Nat.le_of_lt hj))
    rw [ha1]
    have hj1 : arrive1 x lo t j < J := by
      have := strip_arriveRows_lt left S (m := 1) ht hj hb
      simpa [arriveRows] using this
    have hb1 : Black x (t + 1, lo - ↑(t + 1) + arrive1 x lo t j) := by
      obtain ⟨n, heq, _⟩ := strike_arrive1_first left hb
      have := strike_black hb n; rwa [heq] at this
    rw [show t + P + 1 = (t + 1) + P by omega]
    exact strip_arriveRows_period left S m (t + 1) (arrive1 x lo t j) (by omega) hj1 hb1

private theorem strip_arriveRows_mul_period {lo : Int} (left : ∀ z, z < lo → x z = false)
    {J T P : Nat} (S : PeriodicStrip x lo J T P) :
    ∀ k t j, T ≤ t → j < J → Black x (t, lo - t + j) →
      arriveRows x lo (t + k * P) P j = arriveRows x lo t P j
  | 0, t, j, _, _, _ => by simp
  | k + 1, t, j, ht, hj, hb => by
    have hbk : Black x (t + k * P, lo - ↑(t + k * P) + j) := by
      unfold Black; simp only
      rw [strip_evol_mul_period S ht (Nat.le_of_lt hj) k]
      exact hb
    rw [show t + (k + 1) * P = (t + k * P) + P by rw [Nat.succ_mul]; omega,
      strip_arriveRows_period left S P (t + k * P) j (by omega) hj hbk,
      strip_arriveRows_mul_period left S k t j ht hj hb]

private theorem strip_iter_eq_arriveRows {lo : Int} (left : ∀ z, z < lo → x z = false)
    {J T P : Nat} (S : PeriodicStrip x lo J T P) {t j : Nat}
    (ht : T ≤ t) (hj : j < J) (hb : Black x (t, lo - t + j)) :
    ∀ r, iterNat (arriveRows x lo t P) r j = arriveRows x lo t (r * P) j ∧
      iterNat (arriveRows x lo t P) r j < J ∧
      Black x (t, lo - t + iterNat (arriveRows x lo t P) r j)
  | 0 => ⟨by simp [iterNat, arriveRows], hj, hb⟩
  | r + 1 => by
    obtain ⟨ihEq, ihLt, ihBlk⟩ := strip_iter_eq_arriveRows left S ht hj hb r
    have hEq : iterNat (arriveRows x lo t P) (r + 1) j = arriveRows x lo t ((r + 1) * P) j := by
      simp only [iterNat]
      rw [Nat.succ_mul, arriveRows_add, ← ihEq, strip_arriveRows_mul_period left S r t _ ht ihLt ihBlk]
    have hLt : iterNat (arriveRows x lo t P) (r + 1) j < J := by
      rw [hEq]; exact strip_arriveRows_lt left S ht hj hb
    have hBlk : Black x (t, lo - t + iterNat (arriveRows x lo t P) (r + 1) j) := by
      obtain ⟨n, heq, _⟩ := strike_arriveRows_first left ((r + 1) * P) t j hb
      have bn := strike_black hb n
      rw [heq, ← hEq] at bn
      unfold Black at bn ⊢; simp only at bn ⊢
      rwa [strip_evol_mul_period S ht (Nat.le_of_lt hLt) (r + 1)] at bn
    exact ⟨hEq, hLt, hBlk⟩

/-- **Exact permanent-cluster bijection (`census.cpp` reduction, kernel-checked).**
Inside any verified white-walled `P`-periodic strip `(J, T, P)`:
1. Distinct fixed points of the `P`-row arrival map `F = arriveRows x lo T P` at row `T` lie in
   distinct black clusters (`¬Linked`).
2. Every black cell `p` anywhere in the infinite spacetime diagram (before or after `T`) that
   follows period `P` is `Linked` to a unique fixed point of `F` in row `T` west of `J`. -/
theorem permanent_cluster_bijection {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) {J T P : Nat} (S : PeriodicStrip x lo J T P) :
    let F := arriveRows x lo T P
    let IsFixed (j : Nat) : Prop := j < J ∧ Black x (T, lo - T + j) ∧ F j = j
    (∀ j₁ j₂, IsFixed j₁ → IsFixed j₂ →
      Linked (Black x) (T, lo - T + j₁) (T, lo - T + j₂) → j₁ = j₂) ∧
    (∀ p, Black x p → Follows x p P →
      ∃ j, IsFixed j ∧ Linked (Black x) p (T, lo - T + j)) := by
  intro F IsFixed
  have uniq : ∀ j₁ j₂, IsFixed j₁ → IsFixed j₂ →
      Linked (Black x) (T, lo - T + j₁) (T, lo - T + j₂) → j₁ = j₂ := by
    intro j₁ j₂ ⟨h1lt, hb1, hf1⟩ ⟨h2lt, hb2, hf2⟩ hlink
    obtain ⟨a, b, hab⟩ := (linked_iff_meet hb1 hb2).1 hlink
    let q := strike x (T, lo - T + j₁) a
    have hq2 : strike x (T, lo - T + j₂) b = q := hab.symm
    let r := (q.1 - T) / P + 1
    have hgt : q.1 < T + r * P := by
      have := Nat.div_add_mod (q.1 - T) P
      have hmod := Nat.mod_lt (q.1 - T) S.pos
      have hmul : (q.1 - T) / P * P = P * ((q.1 - T) / P) := Nat.mul_comm _ _
      simp only [r, Nat.succ_mul]
      omega
    obtain ⟨n1, he1, hlt1⟩ := strike_arriveRows_first left (r * P) T j₁ hb1
    obtain ⟨n2, he2, hlt2⟩ := strike_arriveRows_first left (r * P) T j₂ hb2
    have haLt : a < n1 := by
      apply Nat.lt_of_not_ge; intro hge
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      have := (row_bounds (x := x) (strike x (T, lo - T + j₁) n1) d).1
      rw [← strike_add, he1] at this; simp only at this; change T + r * P ≤ q.1 at this; omega
    have hbLt : b < n2 := by
      apply Nat.lt_of_not_ge; intro hge
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      have := (row_bounds (x := x) (strike x (T, lo - T + j₂) n2) d).1
      rw [← strike_add, he2] at this; simp only at this; rw [hq2] at this; omega
    have hd1 : strike x q (n1 - a) = strike x (T, lo - T + j₁) n1 := by
      dsimp [q]; rw [← strike_add, Nat.add_sub_of_le (Nat.le_of_lt haLt)]
    have hd2 : strike x q (n2 - b) = strike x (T, lo - T + j₂) n2 := by
      rw [← hq2, ← strike_add, Nat.add_sub_of_le (Nat.le_of_lt hbLt)]
    have eqd : n1 - a = n2 - b := by
      by_cases h12 : n1 - a < n2 - b
      · have hstep := hlt2 (b + (n1 - a)) (by omega)
        rw [strike_add, hq2, hd1, he1] at hstep; simp only at hstep; omega
      · by_cases h21 : n2 - b < n1 - a
        · have hstep := hlt1 (a + (n2 - b)) (by omega)
          rw [strike_add, hd2, he2] at hstep; simp only at hstep; omega
        · omega
    have sameCell : strike x (T, lo - T + j₁) n1 = strike x (T, lo - T + j₂) n2 := by
      rw [← hd1, eqd, hd2]
    rw [he1, he2] at sameCell
    have eqCol := congrArg Prod.snd sameCell
    simp only at eqCol
    have eqArr : arriveRows x lo T (r * P) j₁ = arriveRows x lo T (r * P) j₂ := by omega
    have e1 := (strip_iter_eq_arriveRows left S (Nat.le_refl T) h1lt hb1 r).1
    have e2 := (strip_iter_eq_arriveRows left S (Nat.le_refl T) h2lt hb2 r).1
    have hf1' : arriveRows x lo T P j₁ = j₁ := hf1
    have hf2' : arriveRows x lo T P j₂ = j₂ := hf2
    rw [iterNat_fixed hf1' r] at e1
    rw [iterNat_fixed hf2' r] at e2
    omega
  refine ⟨uniq, fun p bp hfp => ?_⟩
  obtain ⟨n0, hr0⟩ := (follows_iff_return left root bp S.pos).1 hfp
  let q0 := strike x p n0
  have bq0 : Black x q0 := strike_black bp n0
  obtain ⟨n1, hlate⟩ := reaches_age left bq0 T
  let q1 := strike x q0 n1
  have bq1 : Black x q1 := strike_black bq0 n1
  have hr1 : PrefixReturn x q1 P := return_along bq0 hr0 n1
  have hdiag1 : lo ≤ diag q1 := by
    apply Int.le_of_not_gt; intro low
    unfold Black at bq1; unfold diag at low
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega)] at bq1
    contradiction
  let j1 : Nat := (diag q1 - lo).toNat
  have hq1_eq : q1 = (q1.1, lo - q1.1 + j1) := by
    unfold diag at hdiag1
    refine Prod.ext rfl ?_
    simp only [j1, diag]; omega
  let k := (q1.1 - T) / P + 1
  have hk_ge : q1.1 ≤ T + k * P := by
    have := Nat.div_add_mod (q1.1 - T) P
    have hmod := Nat.mod_lt (q1.1 - T) S.pos
    have hmul : (q1.1 - T) / P * P = P * ((q1.1 - T) / P) := Nat.mul_comm _ _
    simp only [k, Nat.succ_mul]; omega
  let dm := T + k * P - q1.1
  have bq1' : Black x (q1.1, lo - q1.1 + j1) := hq1_eq ▸ bq1
  obtain ⟨n2, he2, _⟩ := strike_arriveRows_first left dm q1.1 j1 bq1'
  let j0 := arriveRows x lo q1.1 dm j1
  have hc0_eq : strike x q1 n2 = (T + k * P, lo - ↑(T + k * P) + j0) := by
    rw [hq1_eq, he2]
    exact Prod.ext (by omega) (by simp only [j0]; omega)
  have bc0 : Black x (T + k * P, lo - ↑(T + k * P) + j0) := by
    have := strike_black bq1 n2; rwa [hc0_eq] at this
  have hrc0 : PrefixReturn x (T + k * P, lo - ↑(T + k * P) + j0) P := by
    have := return_along bq1 hr1 n2; rwa [hc0_eq] at this
  have hj0_lt : j0 < J := by
    have := S.cap _ bc0 hrc0; simp only [diag] at this; omega
  have bj0_T : Black x (T, lo - T + j0) := by
    unfold Black at bc0 ⊢; simp only at bc0 ⊢
    rwa [strip_evol_mul_period S (Nat.le_refl T) (Nat.le_of_lt hj0_lt) k] at bc0
  have hb_all : ∀ r, iterNat F r j0 < J := fun r =>
    (strip_iter_eq_arriveRows left S (Nat.le_refl T) hj0_lt bj0_T r).2.1
  obtain ⟨r, _, hfix⟩ := monotone_iter_fixed (fun _ _ h => arriveRows_mono lo P T h) hb_all
  let u := iterNat F r j0
  have hu_lt : u < J := hb_all r
  have hu_blk : Black x (T, lo - T + u) :=
    (strip_iter_eq_arriveRows left S (Nat.le_refl T) hj0_lt bj0_T r).2.2
  have hu_fix : IsFixed u := ⟨hu_lt, hu_blk, hfix⟩
  -- Both `(T + k*P, j0)` and `(T, u)` arrive at `(T + (k+r)*P, u)`.
  obtain ⟨m1, hm1, _⟩ := strike_arriveRows_first left (r * P) (T + k * P) j0 bc0
  obtain ⟨m2, hm2, _⟩ := strike_arriveRows_first left ((k + r) * P) T u hu_blk
  have arr1 : arriveRows x lo (T + k * P) (r * P) j0 = u := by
    have h1 := (strip_iter_eq_arriveRows left S (Nat.le_add_right T (k * P)) hj0_lt bc0 r).1
    have hstep : ∀ s, iterNat (arriveRows x lo (T + k * P) P) s j0 = iterNat F s j0 := by
      intro s; induction s with
      | zero => rfl
      | succ s ih =>
        simp only [iterNat, ih]
        have hs := strip_iter_eq_arriveRows left S (Nat.le_refl T) hj0_lt bj0_T s
        exact strip_arriveRows_mul_period left S k T _ (Nat.le_refl T) hs.2.1 hs.2.2
    rw [← h1, hstep r]
  have arr2 : arriveRows x lo T ((k + r) * P) u = u := by
    have h2 := (strip_iter_eq_arriveRows left S (Nat.le_refl T) hu_lt hu_blk (k + r)).1
    rw [iterNat_fixed hfix (k + r)] at h2
    exact h2.symm
  have lp_c0 : Linked (Black x) p (T + k * P, lo - ↑(T + k * P) + j0) := by
    have l1 := linked_strike bp n0
    have l2 := linked_strike bq0 n1
    have l3 := linked_strike bq1 n2
    rw [hc0_eq] at l3
    exact (l1.trans l2).trans l3
  have lc0_meet : Linked (Black x) (T + k * P, lo - ↑(T + k * P) + j0)
      (T + (k + r) * P, lo - ↑(T + (k + r) * P) + u) := by
    have l := linked_strike bc0 m1
    rw [hm1, arr1] at l
    have htEq : T + k * P + r * P = T + (k + r) * P := by rw [Nat.add_assoc, ← Nat.add_mul]
    rwa [htEq] at l
  have lu_meet : Linked (Black x) (T, lo - T + u)
      (T + (k + r) * P, lo - ↑(T + (k + r) * P) + u) := by
    have l := linked_strike hu_blk m2
    rwa [hm2, arr2] at l
  exact ⟨u, hu_fix, (lp_c0.trans lc0_meet).trans lu_meet.symm⟩

/-- Two black cells in row `T` west of the white wall `J` belong to the same permanent cluster iff
their orbits under the `P`-row arrival map `F = arriveRows x lo T P` reach the same fixed point. -/
theorem linked_row_T_iff_same_fixed {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) {J T P : Nat} (S : PeriodicStrip x lo J T P)
    {j₁ j₂ : Nat} (h1 : j₁ < J) (h2 : j₂ < J)
    (b1 : Black x (T, lo - T + j₁)) (b2 : Black x (T, lo - T + j₂)) :
    let F := arriveRows x lo T P
    Linked (Black x) (T, lo - T + j₁) (T, lo - T + j₂) ↔
      ∃ r₁ r₂ u, F u = u ∧ iterNat F r₁ j₁ = u ∧ iterNat F r₂ j₂ = u := by
  intro F
  have hbdd1 : ∀ r, iterNat F r j₁ < J := fun r =>
    (strip_iter_eq_arriveRows left S (Nat.le_refl T) h1 b1 r).2.1
  have hbdd2 : ∀ r, iterNat F r j₂ < J := fun r =>
    (strip_iter_eq_arriveRows left S (Nat.le_refl T) h2 b2 r).2.1
  have link_iter : ∀ {j : Nat} (hj : j < J) (bj : Black x (T, lo - T + j)) (r : Nat),
      F (iterNat F r j) = iterNat F r j →
      Linked (Black x) (T, lo - T + j) (T, lo - T + iterNat F r j) := by
    intro j hj bj r hfix
    let u := iterNat F r j
    have hu := strip_iter_eq_arriveRows left S (Nat.le_refl T) hj bj r
    obtain ⟨m1, hm1, _⟩ := strike_arriveRows_first left (r * P) T j bj
    obtain ⟨m2, hm2, _⟩ := strike_arriveRows_first left (r * P) T u hu.2.2
    have l1 := linked_strike bj m1
    rw [hm1, ← hu.1] at l1
    have l2 := linked_strike hu.2.2 m2
    have hu_arr : arriveRows x lo T (r * P) u = u := by
      have := (strip_iter_eq_arriveRows left S (Nat.le_refl T) hu.2.1 hu.2.2 r).1
      rw [iterNat_fixed hfix r] at this
      exact this.symm
    rw [hm2, hu_arr] at l2
    exact l1.trans l2.symm
  constructor
  · intro hlink
    obtain ⟨r₁, _, hf1⟩ := monotone_iter_fixed (fun _ _ h => arriveRows_mono lo P T h) hbdd1
    obtain ⟨r₂, _, hf2⟩ := monotone_iter_fixed (fun _ _ h => arriveRows_mono lo P T h) hbdd2
    let u₁ := iterNat F r₁ j₁
    let u₂ := iterNat F r₂ j₂
    have l1 := link_iter h1 b1 r₁ hf1
    have l2 := link_iter h2 b2 r₂ hf2
    have hu1 := strip_iter_eq_arriveRows left S (Nat.le_refl T) h1 b1 r₁
    have hu2 := strip_iter_eq_arriveRows left S (Nat.le_refl T) h2 b2 r₂
    have huniq := (permanent_cluster_bijection left root S).1 u₁ u₂
      ⟨hu1.2.1, hu1.2.2, hf1⟩ ⟨hu2.2.1, hu2.2.2, hf2⟩ ((l1.symm.trans hlink).trans l2)
    exact ⟨r₁, r₂, u₁, hf1, rfl, huniq.symm⟩
  · rintro ⟨r₁, r₂, u, hfu, hr1, hr2⟩
    have l1 := link_iter h1 b1 r₁ (by rw [hr1]; exact hfu)
    have l2 := link_iter h2 b2 r₂ (by rw [hr2]; exact hfu)
    rw [hr1] at l1; rw [hr2] at l2
    exact l1.trans l2.symm

/-! #### 4. Microscopic strike-forest laws (in-degree, Euler/cluster-count law, K138 vertical descents, 8-connected barriers) -/

/-- A black cell `(t + 1, z)` has in-degree 0 in the strike forest (a strike leaf / source) iff
row `t` at `(z - 1, z, z + 1, z + 2)` reads `1 0 0 0`. -/
theorem leaf_iff_1000 (t : Nat) (z : Int) :
    (Black x (t + 1, z) ∧ ∀ p, Black x p → next x p ≠ (t + 1, z)) ↔
      (evol x t (z - 1) = true ∧ evol x t z = false ∧
       evol x t (z + 1) = false ∧ evol x t (z + 2) = false) := by
  constructor
  · rintro ⟨hb, hno⟩
    have hdown : ¬(evol x t z = true ∧ evol x t (z - 1) = false) := by
      rintro ⟨h1, h0⟩
      exact hno (t, z) h1 (by simp [next, h0])
    have hright : evol x (t + 1) (z + 1) = false := by
      cases hr : evol x (t + 1) (z + 1) with
      | false => rfl
      | true =>
        exfalso
        have hb' : evol x (t + 1) z = true := hb
        exact hno (t + 1, z + 1) hr (by simp [next, show z + 1 - 1 = z by omega, hb'])
    have hstep1 : evol x (t + 1) z = rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) := rfl
    have hstep2 : evol x (t + 1) (z + 1) =
        rule (evol x t z) (evol x t (z + 1)) (evol x t (z + 2)) := by
      show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = _
      rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega]
    unfold Black at hb; simp only at hb
    rw [hstep1] at hb; rw [hstep2] at hright
    revert hb hright hdown
    cases evol x t (z - 1) <;> cases evol x t z <;> cases evol x t (z + 1) <;> cases evol x t (z + 2) <;>
      simp [rule]
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : Black x (t + 1, z) := by
      show rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) = true
      rw [h1, h2, h3]; rfl
    refine ⟨hb, fun p bp hnp => ?_⟩
    unfold next at hnp
    split at hnp
    · have hp1 : p.1 = t + 1 := congrArg Prod.fst hnp
      have hp2 : p.2 - 1 = z := congrArg Prod.snd hnp
      unfold Black at bp
      rw [hp1, show p.2 = z + 1 by omega] at bp
      have : evol x (t + 1) (z + 1) = rule (evol x t z) (evol x t (z + 1)) (evol x t (z + 2)) := by
        show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = _
        rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega]
      rw [this, h2, h3, h4] at bp; exact absurd bp (by decide)
    · have hp1 : p.1 + 1 = t + 1 := congrArg Prod.fst hnp
      have hp2 : p.2 = z := congrArg Prod.snd hnp
      unfold Black at bp
      rw [show p.1 = t by omega, hp2, h2] at bp
      exact absurd bp (by decide)

/-- A black cell `(t + 1, z)` has in-degree 2 in the strike forest (a binary merge / fork: both
`(t, z)` and `(t + 1, z + 1)` step into it) iff row `t` at `(z - 1, z, z + 1, z + 2)` reads `0 1 0 0`. -/
theorem fork_iff_0100 (t : Nat) (z : Int) :
    (Black x (t + 1, z) ∧
     (Black x (t, z) ∧ next x (t, z) = (t + 1, z)) ∧
     (Black x (t + 1, z + 1) ∧ next x (t + 1, z + 1) = (t + 1, z))) ↔
      (evol x t (z - 1) = false ∧ evol x t z = true ∧
       evol x t (z + 1) = false ∧ evol x t (z + 2) = false) := by
  constructor
  · rintro ⟨_, ⟨bup, hup⟩, ⟨br, _⟩⟩
    have hm1 : evol x t (z - 1) = false := by
      cases h : evol x t (z - 1) with
      | false => rfl
      | true => simp [next, h] at hup
    have hstep2 : evol x (t + 1) (z + 1) =
        rule (evol x t z) (evol x t (z + 1)) (evol x t (z + 2)) := by
      show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = _
      rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega]
    unfold Black at bup br; simp only at bup br
    rw [hstep2, bup] at br
    revert br
    cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> simp [rule, hm1, bup]
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : Black x (t + 1, z) := by
      show rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) = true
      rw [h1, h2, h3]; rfl
    have br : Black x (t + 1, z + 1) := by
      show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = true
      rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega, h2, h3, h4]; rfl
    refine ⟨hb, ⟨h2, by simp [next, h1]⟩, ⟨br, ?_⟩⟩
    unfold Black at hb; simp only at hb
    simp [next, show z + 1 - 1 = z by omega, hb]

/-- An isolated newborn strike cluster at `(t + 1, z)` (black with white left, right, and upper
neighbours) occurs iff row `t` at `(z - 2, z - 1, z, z + 1, z + 2)` reads `1 1 0 0 0`. -/
theorem birth_iff_11000 (t : Nat) (z : Int) :
    (Black x (t + 1, z) ∧ ¬Black x (t + 1, z - 1) ∧ ¬Black x (t + 1, z + 1) ∧ ¬Black x (t, z)) ↔
      (evol x t (z - 2) = true ∧ evol x t (z - 1) = true ∧ evol x t z = false ∧
       evol x t (z + 1) = false ∧ evol x t (z + 2) = false) := by
  have sl : evol x (t + 1) (z - 1) = rule (evol x t (z - 2)) (evol x t (z - 1)) (evol x t z) := by
    show rule (evol x t (z - 1 - 1)) (evol x t (z - 1)) (evol x t (z - 1 + 1)) = _
    rw [show z - 1 - 1 = z - 2 by omega, show z - 1 + 1 = z by omega]
  have sc : evol x (t + 1) z = rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) := rfl
  have sr : evol x (t + 1) (z + 1) = rule (evol x t z) (evol x t (z + 1)) (evol x t (z + 2)) := by
    show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = _
    rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega]
  unfold Black; simp only [sl, sc, sr]
  cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
    cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> simp [rule]

/-- No two adjacent black cells in row `t + 1` can both have white parents directly above them
without the right one's eastern neighbour being black above: every horizontal black run of length
at least 2 in row `t + 1` connects vertically to row `t`. -/
theorem no_wide_newborn_run (t : Nat) (z : Int)
    (b0 : Black x (t + 1, z)) (b1 : Black x (t + 1, z + 1))
    (w0 : ¬Black x (t, z)) (w1 : ¬Black x (t, z + 1)) :
    Black x (t, z + 2) ∧ Black x (t + 1, z + 2) := by
  have sc : evol x (t + 1) z = rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) := rfl
  have sr : evol x (t + 1) (z + 1) = rule (evol x t z) (evol x t (z + 1)) (evol x t (z + 2)) := by
    show rule (evol x t (z + 1 - 1)) (evol x t (z + 1)) (evol x t (z + 1 + 1)) = _
    rw [show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega]
  have s2 : evol x (t + 1) (z + 2) = rule (evol x t (z + 1)) (evol x t (z + 2)) (evol x t (z + 3)) := by
    show rule (evol x t (z + 2 - 1)) (evol x t (z + 2)) (evol x t (z + 2 + 1)) = _
    rw [show z + 2 - 1 = z + 1 by omega, show z + 2 + 1 = z + 3 by omega]
  unfold Black at *; simp only [sc, sr, s2] at *
  revert b0 b1 w0 w1
  cases evol x t (z - 1) <;> cases evol x t z <;> cases evol x t (z + 1) <;>
    cases evol x t (z + 2) <;> cases evol x t (z + 3) <;> simp [rule]

/-- Indicator of a horizontal black run start at `(t, z)`. -/
def runStart (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if evol x t z && !evol x t (z - 1) then 1 else 0

/-- Indicator of pattern `1000` at `(z - 1, z, z + 1, z + 2)` (strike leaf at `(t + 1, z)`). -/
def pat1000 (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if evol x t (z - 1) && !evol x t z && !evol x t (z + 1) && !evol x t (z + 2) then 1 else 0

/-- Indicator of pattern `0100` at `(z - 1, z, z + 1, z + 2)` (strike fork at `(t + 1, z)`). -/
def pat0100 (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if !evol x t (z - 1) && evol x t z && !evol x t (z + 1) && !evol x t (z + 2) then 1 else 0

/-- Indicator of pattern `11000` at `(z - 2 .. z + 2)` (newborn cluster at `(t + 1, z)`). -/
def pat11000 (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if evol x t (z - 2) && evol x t (z - 1) && !evol x t z && !evol x t (z + 1) && !evol x t (z + 2) then 1 else 0

/-- Indicator of pattern `01001` at `(z - 1 .. z + 3)` (two-cluster merger at `(t + 1, z)`). -/
def pat01001 (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if !evol x t (z - 1) && evol x t z && !evol x t (z + 1) && !evol x t (z + 2) && evol x t (z + 3) then 1 else 0

/-- Exact 4-bit `{0, 1}` boundary potential for the strike-forest Euler law. -/
def eulerPhi (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  let a := evol x t (z - 2)
  let b := evol x t (z - 1)
  let c := evol x t z
  let d := evol x t (z + 1)
  if (!a && !b && c) || (!a && b && !c && !d) || (a && !b && !c && d) then 1 else 0

/-- Indicator of pattern `01000` at `(z - 2 .. z + 2)` (attached twig leaf at `(t + 1, z)`). -/
def pat01000 (x : Int → Bool) (t : Nat) (z : Int) : Nat :=
  if !evol x t (z - 2) && evol x t (z - 1) && !evol x t z && !evol x t (z + 1) && !evol x t (z + 2) then 1 else 0

/-- Pointwise exact Euler conservation at every cell `(t, z)` of an arbitrary Rule 30 row:
`runStart(t+1, z) + pat0100(t, z) + eulerPhi(t, z) = runStart(t, z) + pat1000(t, z) + eulerPhi(t, z+1)`. -/
theorem euler_pointwise (t : Nat) (z : Int) :
    runStart x (t + 1) z + pat0100 x t z + eulerPhi x t z =
      runStart x t z + pat1000 x t z + eulerPhi x t (z + 1) := by
  have sl : evol x (t + 1) (z - 1) = rule (evol x t (z - 2)) (evol x t (z - 1)) (evol x t z) := by
    show rule (evol x t (z - 1 - 1)) (evol x t (z - 1)) (evol x t (z - 1 + 1)) = _
    rw [show z - 1 - 1 = z - 2 by omega, show z - 1 + 1 = z by omega]
  have sc : evol x (t + 1) z = rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) := rfl
  unfold runStart pat0100 pat1000 eulerPhi
  simp only [sl, sc, show z + 1 - 2 = z - 1 by omega, show z + 1 - 1 = z by omega,
    show z + 1 + 1 = z + 2 by omega]
  cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
    cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> rfl

private theorem pat1000_0100_split (t : Nat) (z : Int) :
    pat1000 x t z + pat01001 x t z + pat01000 x t (z + 1) =
      pat11000 x t z + pat0100 x t z + pat01000 x t z := by
  unfold pat1000 pat01001 pat11000 pat0100 pat01000
  simp only [show z + 1 - 2 = z - 1 by omega, show z + 1 - 1 = z by omega,
    show z + 1 + 1 = z + 2 by omega, show z + 1 + 2 = z + 3 by omega]
  cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
    cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> cases evol x t (z + 3) <;> rfl

/-- Sum of `f (a + i)` for `0 ≤ i < N`. -/
def winSum (f : Int → Nat) (a : Int) : Nat → Nat
  | 0 => 0
  | N + 1 => winSum f a N + f (a + N)

/-- Exact window strike-forest Euler law (leaves `1000` vs forks `0100`) on any interval `[a, a+N)`
of any Rule 30 row, with `{0, 1}` boundary potential `eulerPhi`. -/
theorem euler_window (t : Nat) (a : Int) : ∀ N : Nat,
    winSum (runStart x (t + 1)) a N + winSum (pat0100 x t) a N + eulerPhi x t a =
      winSum (runStart x t) a N + winSum (pat1000 x t) a N + eulerPhi x t (a + N)
  | 0 => by simp [winSum]
  | N + 1 => by
    have ih := euler_window t a N
    have pt := euler_pointwise (x := x) t (a + N)
    simp only [winSum, show a + ↑(N + 1) = a + N + 1 by omega]
    omega

/-- Exact window cluster-count law (cluster births `11000` vs two-cluster mergers `01001`) on any
interval `[a, a+N)` of any Rule 30 row. -/
theorem euler_window_births_mergers (t : Nat) (a : Int) (N : Nat) :
    winSum (runStart x (t + 1)) a N + winSum (pat01001 x t) a N + eulerPhi x t a + pat01000 x t (a + N) =
      winSum (runStart x t) a N + winSum (pat11000 x t) a N + eulerPhi x t (a + N) + pat01000 x t a := by
  have splitSum : ∀ M,
      winSum (pat1000 x t) a M + winSum (pat01001 x t) a M + pat01000 x t (a + M) =
        winSum (pat11000 x t) a M + winSum (pat0100 x t) a M + pat01000 x t a := by
    intro M; induction M with
    | zero => simp [winSum]
    | succ M ih =>
      have pt := pat1000_0100_split (x := x) t (a + M)
      simp only [winSum, show a + ↑(M + 1) = a + M + 1 by omega]
      omega
  have e1 := euler_window (x := x) t a N
  have e2 := splitSum N
  omega

/-- Exact finite-support cluster-count law: if row `t` is white outside `[a + 2, a + N - 3]`
(equivalently, padded by white cells at both ends of `[a, a + N)`), then
`R(t + 1) + #(01001) = R(t) + #(11000)` and `R(t + 1) + #(0100) = R(t) + #(1000)` with zero
boundary error. -/
theorem euler_padded_window (t : Nat) (a : Int) (N : Nat)
    (hl : ∀ k : Int, -2 ≤ k → k ≤ 2 → evol x t (a + k) = false)
    (hr : ∀ k : Int, -2 ≤ k → k ≤ 2 → evol x t (a + N + k) = false) :
    winSum (runStart x (t + 1)) a N + winSum (pat0100 x t) a N =
      winSum (runStart x t) a N + winSum (pat1000 x t) a N ∧
    winSum (runStart x (t + 1)) a N + winSum (pat01001 x t) a N =
      winSum (runStart x t) a N + winSum (pat11000 x t) a N := by
  have hphiL : eulerPhi x t a = 0 := by
    unfold eulerPhi
    rw [show a - 2 = a + (-2) by omega, hl (-2) (by omega) (by omega),
        show a - 1 = a + (-1) by omega, hl (-1) (by omega) (by omega),
        hl 1 (by omega) (by omega),
        show a = a + 0 by omega, hl 0 (by omega) (by omega)]
    rfl
  have hphiR : eulerPhi x t (a + N) = 0 := by
    unfold eulerPhi
    rw [show a + N - 2 = a + N + (-2) by omega, hr (-2) (by omega) (by omega),
        show a + N - 1 = a + N + (-1) by omega, hr (-1) (by omega) (by omega),
        hr 1 (by omega) (by omega),
        show a + N = a + N + 0 by omega, hr 0 (by omega) (by omega)]
    rfl
  have h0L : pat01000 x t a = 0 := by
    unfold pat01000
    rw [show a - 2 = a + (-2) by omega, hl (-2) (by omega) (by omega),
        show a - 1 = a + (-1) by omega, hl (-1) (by omega) (by omega)]
    rfl
  have h0R : pat01000 x t (a + N) = 0 := by
    unfold pat01000
    rw [show a + N - 2 = a + N + (-2) by omega, hr (-2) (by omega) (by omega),
        show a + N - 1 = a + N + (-1) by omega, hr (-1) (by omega) (by omega)]
    rfl
  have e1 := euler_window (x := x) t a N
  have e2 := euler_window_births_mergers (x := x) t a N
  rw [hphiL, hphiR] at e1 e2
  rw [h0L, h0R] at e2
  exact ⟨by omega, by omega⟩

/-- On any spatially periodic ring of period `L` (`∀ z, evol x t (z + L) = evol x t z`), the
boundary potentials cancel identically, giving exact `R(t + 1) + #(01001) = R(t) + #(11000)`. -/
theorem euler_spatial_periodic (t L : Nat) (a : Int)
    (hper : ∀ z, evol x t (z + L) = evol x t z) :
    winSum (runStart x (t + 1)) a L + winSum (pat0100 x t) a L =
      winSum (runStart x t) a L + winSum (pat1000 x t) a L ∧
    winSum (runStart x (t + 1)) a L + winSum (pat01001 x t) a L =
      winSum (runStart x t) a L + winSum (pat11000 x t) a L := by
  have hphi : eulerPhi x t (a + L) = eulerPhi x t a := by
    unfold eulerPhi
    rw [show a + L - 2 = (a - 2) + L by omega, hper,
        show a + L - 1 = (a - 1) + L by omega, hper,
        hper,
        show a + L + 1 = (a + 1) + L by omega, hper]
  have h0 : pat01000 x t (a + L) = pat01000 x t a := by
    unfold pat01000
    rw [show a + L - 2 = (a - 2) + L by omega, hper,
        show a + L - 1 = (a - 1) + L by omega, hper,
        hper,
        show a + L + 1 = (a + 1) + L by omega, hper,
        show a + L + 2 = (a + 2) + L by omega, hper]
  have e1 := euler_window (x := x) t a L
  have e2 := euler_window_births_mergers (x := x) t a L
  rw [hphi] at e1 e2
  rw [h0] at e2
  exact ⟨by omega, by omega⟩

/-- Sum of `f (T + k)` for `0 ≤ k < K`. -/
def timeSum (f : Nat → Nat) (T : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => timeSum f T K + f (T + K)

/-- Exact zero-error cluster-count law inside a white-walled western strip `[0, J)` at any tick `t`
where diagonal `J` is white at both `t` and `t + 1` (regardless of anything east of `J`). -/
theorem euler_strip_step {lo : Int} (left : ∀ z, z < lo → x z = false) {J t : Nat}
    (w0 : Ld x lo J t = false) (w1 : Ld x lo J (t + 1) = false) :
    winSum (runStart x (t + 1)) (lo - t - 1) (J + 1) + winSum (pat0100 x t) (lo - t - 1) (J + 1) =
      winSum (runStart x t) (lo - t - 1) (J + 1) + winSum (pat1000 x t) (lo - t - 1) (J + 1) ∧
    winSum (runStart x (t + 1)) (lo - t - 1) (J + 1) + winSum (pat01001 x t) (lo - t - 1) (J + 1) =
      winSum (runStart x t) (lo - t - 1) (J + 1) + winSum (pat11000 x t) (lo - t - 1) (J + 1) := by
  have hphiL : eulerPhi x t (lo - t - 1) = 0 := by
    unfold eulerPhi
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega)]
    cases evol x t (lo - t - 1 + 1) <;> rfl
  have h0L : pat01000 x t (lo - t - 1) = 0 := by
    unfold pat01000
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega)]
    rfl
  have hwall0 : evol x t (lo - t + J) = false := w0
  have hwall1 : evol x (t + 1) (lo - t + J - 1) = false := by
    unfold Ld at w1
    rwa [show lo - ↑(t + 1) + J = lo - t + J - 1 by omega] at w1
  have hab : evol x t (lo - t + J - 2) = evol x t (lo - t + J - 1) := by
    have hs : evol x (t + 1) (lo - t + J - 1) =
        rule (evol x t (lo - t + J - 2)) (evol x t (lo - t + J - 1)) (evol x t (lo - t + J)) := by
      show rule (evol x t (lo - t + J - 1 - 1)) (evol x t (lo - t + J - 1)) (evol x t (lo - t + J - 1 + 1)) = _
      rw [show lo - t + J - 1 - 1 = lo - t + J - 2 by omega, show lo - t + J - 1 + 1 = lo - t + J by omega]
    rw [hs, hwall0] at hwall1
    revert hwall1
    cases evol x t (lo - t + J - 2) <;> cases evol x t (lo - t + J - 1) <;> simp [rule]
  have hpt : lo - t - 1 + ↑(J + 1) = lo - t + J := by omega
  have hphiR : eulerPhi x t (lo - t - 1 + ↑(J + 1)) = 0 := by
    rw [hpt]
    unfold eulerPhi
    rw [hwall0, hab]
    cases evol x t (lo - t + J - 1) <;> cases evol x t (lo - t + J + 1) <;> rfl
  have h0R : pat01000 x t (lo - t - 1 + ↑(J + 1)) = 0 := by
    rw [hpt]
    unfold pat01000
    rw [hwall0, hab]
    cases evol x t (lo - t + J - 1) <;> rfl
  have e1 := euler_window (x := x) t (lo - t - 1) (J + 1)
  have e2 := euler_window_births_mergers (x := x) t (lo - t - 1) (J + 1)
  rw [hphiL, hphiR] at e1 e2
  rw [h0L, h0R] at e2
  exact ⟨by omega, by omega⟩

private theorem winSum_congr {f g : Int → Nat} {a b : Int} : ∀ N,
    (∀ i : Nat, i < N → f (a + i) = g (b + i)) → winSum f a N = winSum g b N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [winSum]
    rw [winSum_congr N (fun i hi => h i (by omega)), h N (Nat.lt_succ_self N)]

/-- Exact temporal balance over one full period `P` of any white-walled `PeriodicStrip`:
total leaves `1000` equal total forks `0100`, and total cluster births `11000` equal total
two-cluster mergers `01001`. -/
theorem euler_periodic_strip {lo : Int} (left : ∀ z, z < lo → x z = false)
    {J T P : Nat} (S : PeriodicStrip x lo J T P) :
    timeSum (fun t => winSum (pat1000 x t) (lo - t - 1) (J + 1)) T P =
      timeSum (fun t => winSum (pat0100 x t) (lo - t - 1) (J + 1)) T P ∧
    timeSum (fun t => winSum (pat11000 x t) (lo - t - 1) (J + 1)) T P =
      timeSum (fun t => winSum (pat01001 x t) (lo - t - 1) (J + 1)) T P := by
  let R (t : Nat) : Nat := winSum (runStart x t) (lo - t) J
  have rShift : ∀ t, T ≤ t → winSum (runStart x t) (lo - t - 1) (J + 1) = R t := by
    intro t _
    have h0 : runStart x t (lo - t - 1) = 0 := by
      unfold runStart
      rw [Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega)]
      rfl
    have split1 : ∀ (f : Int → Nat) (a : Int) (M : Nat),
        winSum f a (M + 1) = f a + winSum f (a + 1) M := by
      intro f a M; induction M with
      | zero => simp [winSum]
      | succ M ih =>
        show winSum f a (M + 1) + f (a + ↑(M + 1)) = f a + (winSum f (a + 1) M + f (a + 1 + M))
        rw [ih, show a + ↑(M + 1) = a + 1 + M by omega]
        omega
    rw [split1, h0, Nat.zero_add, show lo - t - 1 + 1 = lo - t by omega]
  have rNext : ∀ t, T ≤ t → winSum (runStart x (t + 1)) (lo - t - 1) (J + 1) = R (t + 1) := by
    intro t ht
    have hJ : runStart x (t + 1) (lo - t - 1 + J) = 0 := by
      unfold runStart
      have hw := S.wall (t + 1) (by omega)
      unfold Ld at hw
      rw [show lo - t - 1 + J = lo - ↑(t + 1) + J by omega, hw]
      rfl
    show winSum (runStart x (t + 1)) (lo - t - 1) J + runStart x (t + 1) (lo - t - 1 + J) =
      winSum (runStart x (t + 1)) (lo - ↑(t + 1)) J
    rw [hJ, Nat.add_zero]
    exact winSum_congr J fun i _ => by rw [show lo - t - 1 + i = lo - ↑(t + 1) + i by omega]
  have tele : ∀ K,
      R (T + K) + timeSum (fun t => winSum (pat0100 x t) (lo - t - 1) (J + 1)) T K =
        R T + timeSum (fun t => winSum (pat1000 x t) (lo - t - 1) (J + 1)) T K ∧
      R (T + K) + timeSum (fun t => winSum (pat01001 x t) (lo - t - 1) (J + 1)) T K =
        R T + timeSum (fun t => winSum (pat11000 x t) (lo - t - 1) (J + 1)) T K := by
    intro K; induction K with
    | zero => simp [timeSum]
    | succ K ih =>
      have st := euler_strip_step left (S.wall (T + K) (by omega)) (S.wall (T + K + 1) (by omega))
      rw [rShift (T + K) (by omega), rNext (T + K) (by omega)] at st
      simp only [timeSum, show T + (K + 1) = T + K + 1 by omega]
      omega
  have rPer : R (T + P) = R T := by
    show winSum (runStart x (T + P)) (lo - ↑(T + P)) J = winSum (runStart x T) (lo - T) J
    refine winSum_congr J fun i hi => ?_
    unfold runStart
    have h1 := strip_evol_period S (Nat.le_refl T) (Nat.le_of_lt hi)
    have h2 : evol x (T + P) (lo - ↑(T + P) + i - 1) = evol x T (lo - T + i - 1) := by
      cases i with
      | zero =>
        rw [Rule30FiniteConfigs.evol_eq_false_of_lt left (T + P) _ (by omega),
            Rule30FiniteConfigs.evol_eq_false_of_lt left T _ (by omega)]
      | succ i' =>
        have := strip_evol_period S (Nat.le_refl T) (show i' ≤ J by omega)
        rwa [show lo - ↑(T + P) + ↑(i' + 1) - 1 = lo - ↑(T + P) + i' by omega,
             show lo - T + ↑(i' + 1) - 1 = lo - T + i' by omega]
    rw [h1, h2]
  have hP := tele P
  rw [rPer] at hP
  exact ⟨by omega, by omega⟩

/-- Alternating black-ending suffix of width `m` at `(t, c)`: `evol x t (c - k) = (k % 2 == 0)` for
all `k ≤ m` (`K138`). -/
def AltSuffix (x : Int → Bool) (t : Nat) (c : Int) (m : Nat) : Prop :=
  ∀ k, k ≤ m → evol x t (c - k) = decide (k % 2 = 0)

private theorem alt_stripe_forward {t : Nat} {c : Int} {m : Nat} (h : AltSuffix x t c m) :
    ∀ u k, u + k ≤ m → evol x (t + u) (c - k) = decide (k % 2 = 0)
  | 0, k, hk => by simpa using h k (by omega)
  | u + 1, 0, hk => by
    have h1 := alt_stripe_forward h u 1 (by omega)
    have h0 := alt_stripe_forward h u 0 (by omega)
    show rule (evol x (t + u) (c - (0 : Nat) - 1)) (evol x (t + u) (c - (0 : Nat))) _ = _
    rw [show c - ((0 : Nat) : Int) - 1 = c - ((1 : Nat) : Int) by omega, h1, h0]
    rfl
  | u + 1, k + 1, hk => by
    have h2 := alt_stripe_forward h u (k + 2) (by omega)
    have h1 := alt_stripe_forward h u (k + 1) (by omega)
    have h0 := alt_stripe_forward h u k (by omega)
    show rule (evol x (t + u) (c - ↑(k + 1) - 1)) (evol x (t + u) (c - ↑(k + 1)))
      (evol x (t + u) (c - ↑(k + 1) + 1)) = _
    rw [show c - ↑(k + 1) - 1 = c - ↑(k + 2) by omega,
        show c - ↑(k + 1) + 1 = c - k by omega, h2, h1, h0]
    by_cases hp : k % 2 = 0
    · have hp1 : (k + 1) % 2 ≠ 0 := by omega
      have hp2 : (k + 2) % 2 = 0 := by omega
      simp [hp, hp1, hp2, rule]
    · have hp1 : (k + 1) % 2 = 0 := by omega
      have hp2 : (k + 2) % 2 ≠ 0 := by omega
      simp [hp, hp1, rule]

/-- **Exact `K138` vertical-descent law:** a strike launched at `(t, c)` descends vertically in
column `c` for `m` consecutive steps iff row `t` has an alternating black-ending suffix of width `m`
at `c`. -/
theorem vertical_strike_iff_alt_suffix (t : Nat) (c : Int) (m : Nat) :
    (Black x (t, c) ∧ ∀ k, k ≤ m → strike x (t, c) k = (t + k, c)) ↔ AltSuffix x t c m := by
  have back : ∀ (hb : ∀ u, u ≤ m → evol x (t + u) c = true)
      (hw : ∀ u, u < m → evol x (t + u) (c - 1) = false),
      ∀ k u, u + k ≤ m → evol x (t + u) (c - k) = decide (k % 2 = 0) := by
    intro hb hw k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hu
      match k with
      | 0 => simpa using hb u (by omega)
      | 1 => simpa using hw u (by omega)
      | k' + 2 =>
        have l := Rule30FiniteConfigs.evol_left x (t + u) (c - ↑(k' + 1))
        have h1u := ih (k' + 1) (by omega) u (by omega)
        have h1s := ih (k' + 1) (by omega) (u + 1) (by omega)
        have h0u := ih k' (by omega) u (by omega)
        rw [show c - ↑(k' + 1) - 1 = c - ↑(k' + 2) by omega,
            show t + u + 1 = t + (u + 1) by omega,
            show c - ↑(k' + 1) + 1 = c - k' by omega, h1s, h1u, h0u] at l
        rw [l]
        by_cases hp : k' % 2 = 0
        · have hp1 : (k' + 1) % 2 ≠ 0 := by omega
          have hp2 : (k' + 2) % 2 = 0 := by omega
          simp [hp, hp1, hp2]
        · have hp1 : (k' + 1) % 2 = 0 := by omega
          have hp2 : (k' + 2) % 2 ≠ 0 := by omega
          simp [hp, hp1]
  constructor
  · rintro ⟨hb, hst⟩
    have hcol : ∀ u, u ≤ m → evol x (t + u) c = true := fun u hu => by
      have := strike_black hb u; rwa [hst u hu] at this
    have hwest : ∀ u, u < m → evol x (t + u) (c - 1) = false := fun u hu => by
      have h1 := hst (u + 1) (by omega)
      rw [strike, hst u (by omega)] at h1
      cases hw : evol x (t + u) (c - 1) with
      | false => rfl
      | true => simp [next, hw] at h1
    intro k hk
    simpa using back hcol hwest k 0 (by omega)
  · intro halt
    have hb : Black x (t, c) := by simpa [Black] using halt 0 (Nat.zero_le m)
    refine ⟨hb, fun k hk => ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [strike, ih (by omega)]
      have hw := alt_stripe_forward halt k 1 (by omega)
      rw [show c - ((1 : Nat) : Int) = c - 1 by omega] at hw
      have hw' : evol x (t + k) (c - 1) = false := by
        simpa [show (1 : Nat) % 2 = 0 ↔ False by decide] using hw
      unfold next
      simp only [hw', Bool.false_eq_true, ite_false]
      exact Prod.ext (by omega) rfl

/-- Any non-all-black eventually `P`-periodic column caps vertical strike descents below `P` steps
past onset. -/
theorem periodic_column_caps_vertical_strike {c : Int} {T0 P : Nat} (hP : 0 < P)
    (hper : ∀ t, T0 ≤ t → evol x (t + P) c = evol x t c)
    (hwhite : ∃ t0, T0 ≤ t0 ∧ evol x t0 c = false) {t : Nat} (ht : T0 ≤ t) :
    ¬(Black x (t, c) ∧ ∀ k, k ≤ P → strike x (t, c) k = (t + k, c)) := by
  rintro ⟨hb, hst⟩
  obtain ⟨t0, ht0, hw0⟩ := hwhite
  have hmul : ∀ q s, T0 ≤ s → evol x (s + q * P) c = evol x s c := by
    intro q; induction q with
    | zero => intro s _; simp
    | succ q ih => intro s hs; rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih s hs]
  -- Pick `r < P` congruent to `t0 - t` modulo `P`: wait, shift `t0` forward by `q * P` above `t`.
  let q := t / P + 1
  let s := t0 + q * P
  have hge : t ≤ s := by
    have := Nat.div_add_mod t P
    have hmod := Nat.mod_lt t hP
    have hmul' : t / P * P = P * (t / P) := Nat.mul_comm _ _
    simp only [s, q, Nat.succ_mul]; omega
  let r := (s - t) % P
  have hr : r < P := Nat.mod_lt _ hP
  have hs_eq : t + r + ((s - t) / P) * P = s := by
    have := Nat.div_add_mod (s - t) P
    have hmul' : (s - t) / P * P = P * ((s - t) / P) := Nat.mul_comm _ _
    simp only [r]; omega
  have hblack_r : evol x (t + r) c = true := by
    have := strike_black hb r; rwa [hst r (by omega)] at this
  have h1 := hmul ((s - t) / P) (t + r) (by omega)
  rw [hs_eq, hmul q t0 ht0, hw0] at h1
  rw [hblack_r] at h1
  exact absurd h1 (by decide)

/-- **General 8-connected white barrier theorem** (generalizing `wheel_separates` from straight
white diagonals `W t = J - t` to arbitrary 8-connected white paths `|W (t + 1) - W t| ≤ 1`). -/
theorem white_barrier_separates {W : Nat → Int} {T : Nat}
    (white : ∀ t, T ≤ t → evol x t (W t) = false)
    (step8 : ∀ t, T ≤ t → W t - 1 ≤ W (t + 1) ∧ W (t + 1) ≤ W t + 1)
    {p q : Cell} (hp : T ≤ p.1) (hq : T ≤ q.1)
    (west : p.2 < W p.1) (east : W q.1 < q.2) :
    ¬Linked (Black x) p q := by
  have stay : ∀ {a : Cell}, Black x a → T ≤ a.1 → ∀ n,
      (a.2 < W a.1 ↔ (strike x a n).2 < W (strike x a n).1) := by
    intro a ha hTa n
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [ih]
      let u := strike x a n
      have hTu : T ≤ u.1 := Nat.le_trans hTa (row_bounds a n).1
      have bu : Black x u := strike_black ha n
      have bnu : Black x (next x u) := next_black bu
      have neU : u.2 ≠ W u.1 := fun e => by
        unfold Black at bu; rw [e, white u.1 hTu] at bu; contradiction
      have neNU : (next x u).2 ≠ W (next x u).1 := fun e => by
        unfold Black at bnu
        have hTnu : T ≤ (next x u).1 := Nat.le_trans hTa (row_bounds a (n + 1)).1
        rw [e, white _ hTnu] at bnu; contradiction
      change u.2 < W u.1 ↔ (next x u).2 < W (next x u).1
      have hs := step8 u.1 hTu
      unfold next at neNU ⊢
      split at neNU <;> split <;> simp only at neNU ⊢ <;> first | omega | contradiction
  intro hl
  obtain ⟨m, n, e⟩ := (linked_iff_meet hl.head hl.last).1 hl
  have h1 := (stay hl.head hp m).1 west
  have h2 := (stay hl.last hq n).2
  rw [← e] at h2
  have := h2 h1
  omega

/-- **Superluminal drift wall-collision exclusion:** east of a permanent white diagonal wall `J`,
no strike can drop its moving-edge depth by at least `Δ ≥ 1` per `P`-row block for enough blocks
to cover its initial clearance `diag q - J`. In particular, superluminal ethers (`ether3` with
`Δ = 3, P = 1`, `Molina 11100` with `Δ = 1, P = 1`, `ether4` with `Δ = 3, P = 4`, `WAVE25` with
`Δ = 2, P = 3`) cannot persist immediately east of any permanent white wall beyond their width
divided by `Δ/P`. -/
theorem superluminal_wall_collision {J : Int} {T : Nat}
    (white : ∀ t, T ≤ t → evol x t (J - t) = false)
    {q : Cell} (hq : Black x q) (hT : T ≤ q.1) (heast : J < diag q)
    {stepK Δ : Nat} (hΔ : 0 < Δ)
    (hdrop : ∀ m : Nat, m * Δ ≤ (diag q - J).toNat →
      diag (strike x q ((m + 1) * stepK)) + Δ ≤ diag (strike x q (m * stepK))) :
    False := by
  let M := (diag q - J).toNat / Δ + 1
  have hchain : ∀ m, m ≤ M → diag (strike x q (m * stepK)) + ↑(m * Δ) ≤ diag q := by
    intro m
    induction m with
    | zero => intro _; simp [strike]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hlt : m * Δ ≤ (diag q - J).toNat := by
        have hM : m ≤ (diag q - J).toNat / Δ := by simp only [M] at hm; omega
        exact Nat.le_trans (Nat.mul_le_mul_right Δ hM) (Nat.div_mul_le_self _ _)
      have h2 := hdrop m hlt
      have hmul : (m + 1) * Δ = m * Δ + Δ := by rw [Nat.succ_mul]
      omega
  have hM := hchain M (Nat.le_refl M)
  have hgt : (diag q - J).toNat < M * Δ := by
    have := Nat.div_add_mod (diag q - J).toNat Δ
    have hmod := Nat.mod_lt (diag q - J).toNat hΔ
    have hmul : (diag q - J).toNat / Δ * Δ = Δ * ((diag q - J).toNat / Δ) := Nat.mul_comm _ _
    simp only [M, Nat.succ_mul]; omega
  have hwest : diag (strike x q (M * stepK)) < J := by omega
  have sw := side (J := J) hq (fun t ht => white t (Nat.le_trans hT ht)) (M * stepK)
  have := sw.2 hwest
  unfold diag at heast this
  omega
