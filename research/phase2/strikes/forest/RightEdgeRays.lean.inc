/-! ### Right-edge ruler to western-wheel ray map and 2-adic split sieve (E15/E16) -/

/-- Every black cluster meeting the single seed's right edge `{(t, t)}` occupies a single
contiguous interval of right-edge launch times. -/
theorem edge_band_convex {t₁ t₂ t₃ : Nat} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (h : Linked (Black seed) (t₁, t₁) (t₃, t₃)) :
    Linked (Black seed) (t₁, t₁) (t₂, t₂) :=
  cluster_convex h (edge_black t₂) h12 (by omega) h23 (by omega)

/-- **Monotonicity of the right-edge-to-western-wheel map `Φ_E`:** inside any white-walled
`P`-periodic western strip `(J, T, P)` of the single seed, if right-edge launches `t₁ ≤ t₂` settle
to fixed points `u₁, u₂ < J` of the `P`-row arrival map `F = arriveRows seed 0 T P`, then
`u₁ ≤ u₂`. Together with `edge_band_convex` and `permanent_cluster_bijection`, the right-edge
launches following `P` partition into contiguous bands `[a_k, b_k]` mapped strictly monotonically
onto their settled western wheels. -/
theorem edge_wheel_mono {J T P : Nat} (S : PeriodicStrip seed 0 J T P)
    {t₁ t₂ u₁ u₂ : Nat} (h12 : t₁ ≤ t₂)
    (hu1 : u₁ < J) (hu2 : u₂ < J)
    (hb1 : Black seed (T, 0 - T + u₁)) (hb2 : Black seed (T, 0 - T + u₂))
    (hf1 : arriveRows seed 0 T P u₁ = u₁) (hf2 : arriveRows seed 0 T P u₂ = u₂)
    (hl1 : Linked (Black seed) (t₁, t₁) (T, 0 - T + u₁))
    (hl2 : Linked (Black seed) (t₂, t₂) (T, 0 - T + u₂)) : u₁ ≤ u₂ := by
  apply Nat.le_of_not_gt
  intro hgt
  obtain ⟨a₁, b₁, hab1⟩ := (linked_iff_meet (edge_black t₁) hb1).1 hl1
  obtain ⟨a₂, b₂, hab2⟩ := (linked_iff_meet (edge_black t₂) hb2).1 hl2
  let q1 := strike seed (t₁, t₁) a₁
  let q2 := strike seed (t₂, t₂) a₂
  let r := (max q1.1 q2.1 - T) / P + 1
  have hlt1 : q1.1 < T + r * P := by
    have := Nat.div_add_mod (max q1.1 q2.1 - T) P
    have hmod := Nat.mod_lt (max q1.1 q2.1 - T) S.pos
    have hmul : (max q1.1 q2.1 - T) / P * P = P * ((max q1.1 q2.1 - T) / P) := Nat.mul_comm _ _
    simp only [r, Nat.succ_mul]; omega
  have hlt2 : q2.1 < T + r * P := by
    have := Nat.div_add_mod (max q1.1 q2.1 - T) P
    have hmod := Nat.mod_lt (max q1.1 q2.1 - T) S.pos
    have hmul : (max q1.1 q2.1 - T) / P * P = P * ((max q1.1 q2.1 - T) / P) := Nat.mul_comm _ _
    simp only [r, Nat.succ_mul]; omega
  obtain ⟨m1, hm1, hfirst1⟩ := strike_arriveRows_first seed_left (r * P) T u₁ hb1
  obtain ⟨m2, hm2, hfirst2⟩ := strike_arriveRows_first seed_left (r * P) T u₂ hb2
  have ha1_lt : b₁ < m1 := by
    apply Nat.lt_of_not_ge; intro hge
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have := (row_bounds (x := seed) (strike seed (T, 0 - T + u₁) m1) d).1
    rw [← strike_add, hm1] at this; simp only at this
    change T + r * P ≤ (strike seed (T, 0 - T + u₁) (m1 + d)).1 at this
    rw [← hab1] at this; change T + r * P ≤ q1.1 at this; omega
  have ha2_lt : b₂ < m2 := by
    apply Nat.lt_of_not_ge; intro hge
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have := (row_bounds (x := seed) (strike seed (T, 0 - T + u₂) m2) d).1
    rw [← strike_add, hm2] at this; simp only at this
    change T + r * P ≤ (strike seed (T, 0 - T + u₂) (m2 + d)).1 at this
    rw [← hab2] at this; change T + r * P ≤ q2.1 at this; omega
  let n1 := a₁ + (m1 - b₁)
  let n2 := a₂ + (m2 - b₂)
  have he1 : strike seed (t₁, t₁) n1 = (T + r * P, (0 : Int) - ↑(T + r * P) + u₁) := by
    dsimp [n1]; rw [strike_add, hab1, ← strike_add, Nat.add_sub_of_le (Nat.le_of_lt ha1_lt), hm1]
    have e1 := (strip_iter_eq_arriveRows seed_left S (Nat.le_refl T) hu1 hb1 r).1
    rw [iterNat_fixed hf1 r] at e1
    rw [← e1]
    exact Prod.ext rfl (by omega)
  have he2 : strike seed (t₂, t₂) n2 = (T + r * P, (0 : Int) - ↑(T + r * P) + u₂) := by
    dsimp [n2]; rw [strike_add, hab2, ← strike_add, Nat.add_sub_of_le (Nat.le_of_lt ha2_lt), hm2]
    have e2 := (strip_iter_eq_arriveRows seed_left S (Nat.le_refl T) hu2 hb2 r).1
    rw [iterNat_fixed hf2 r] at e2
    rw [← e2]
    exact Prod.ext rfl (by omega)
  have hl_n1 := level (x := seed) (t₁, t₁) n1
  have hl_n2 := level (x := seed) (t₂, t₂) n2
  rw [he1] at hl_n1; rw [he2] at hl_n2
  simp only at hl_n1 hl_n2
  have hn12 : n1 < n2 := by omega
  -- `n2` is the first step where `strike seed (t₂, t₂)` reaches row `T + r * P`,
  -- contradicting `order` at step `n1 < n2`.
  have hord := order (x := seed) (p := (t₁, t₁)) (q := (t₂, t₂)) (by simp) h12 n1
  rw [he1] at hord; simp only at hord
  by_cases ha2_le : a₂ ≤ n1
  · have hlt := hfirst2 (b₂ + (n1 - a₂)) (by dsimp [n2] at hn12; omega)
    rw [strike_add, ← hab2, ← strike_add, Nat.add_sub_of_le ha2_le] at hlt
    omega
  · have hrb := (row_bounds (x := seed) (strike seed (t₂, t₂) n1) (a₂ - n1)).1
    rw [← strike_add, Nat.add_sub_of_le (by omega)] at hrb
    change (strike seed (t₂, t₂) n1).1 ≤ q2.1 at hrb
    omega

/-- **Exact Proposition-23 launch-gap identity:** on the single seed, row `a + 1` has a white run
of exact length `w` immediately behind the right edge (`R 1 (a+1) = ... = R w (a+1) = false`,
`R (w+1) (a+1) = true`) iff row `a` ends in a solid black run of exact length `w + 1`
(`R 0 a = ... = R w a = true`, `R (w+1) a = false`). -/
theorem right_edge_black_run_iff_white_run (a w : Nat) :
    ((∀ k, 1 ≤ k → k ≤ w → Rule30Diagonals.R k (a + 1) = false) ∧
      Rule30Diagonals.R (w + 1) (a + 1) = true) ↔
    ((∀ k, k ≤ w → Rule30Diagonals.R k a = true) ∧ Rule30Diagonals.R (w + 1) a = false) := by
  have stepR : ∀ k, (∀ j, j ≤ k → Rule30Diagonals.R j a = true) →
      Rule30Diagonals.R (k + 1) (a + 1) = !Rule30Diagonals.R (k + 1) a := by
    intro k hk
    cases k with
    | zero => exact Rule30Diagonals.R_one_succ a
    | succ k' =>
      rw [show k' + 1 + 1 = k' + 2 by omega, Rule30Diagonals.R_step, hk (k' + 1) (by omega),
          hk k' (by omega)]
      cases Rule30Diagonals.R (k' + 2) a <;> rfl
  constructor
  · rintro ⟨hw, h1⟩
    have hblk : ∀ k, k ≤ w → Rule30Diagonals.R k a = true := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        cases k with
        | zero => exact Rule30Diagonals.R_zero a
        | succ k' =>
          have hprev : ∀ j, j ≤ k' → Rule30Diagonals.R j a = true := fun j hj => ih j (by omega) (by omega)
          have hs := stepR k' hprev
          rw [hw (k' + 1) (by omega) hk] at hs
          cases h : Rule30Diagonals.R (k' + 1) a
          · rw [h] at hs; exact absurd hs (by decide)
          · rfl
    refine ⟨hblk, ?_⟩
    have hs := stepR w hblk
    rw [h1] at hs
    cases h : Rule30Diagonals.R (w + 1) a
    · rfl
    · rw [h] at hs; exact absurd hs (by decide)
  · rintro ⟨hblk, hw⟩
    refine ⟨fun k hk1 hkw => ?_, ?_⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hs := stepR k' (fun j hj => hblk j (by omega))
      rw [hs, hblk (k' + 1) hkw]; rfl
    · have hs := stepR w hblk
      rw [hs, hw]; rfl

/-- When row `a` ends in a solid black run of length `w + 1` (equivalently row `a + 1` begins with
a Proposition-23 right-edge white run of width `w`), the strike launched at `(a, a)` walks `w`
steps west on row `a` and drops onto `(a + 1, a - w)`, placing the entire white triangle of width
`w` directly between `(a, a)` and `(a + 1, a + 1)`. -/
theorem right_edge_launch_gap (a w : Nat)
    (hblk : ∀ k, k ≤ w → Rule30Diagonals.R k a = true)
    (hwhite : Rule30Diagonals.R (w + 1) a = false) :
    strike seed (a, a) (w + 1) = (a + 1, (a : Int) - w) := by
  have walk : ∀ k, k ≤ w → strike seed (a, a) k = (a, (a : Int) - k) := by
    intro k
    induction k with
    | zero => intro _; simp [strike]
    | succ k ih =>
      intro hk
      rw [strike, ih (by omega)]
      have hcell : evol seed a ((a : Int) - k - 1) = true := by
        rw [evol_seed, show (a : Int) - k - 1 = (a : Int) - ↑(k + 1) by omega]
        exact hblk (k + 1) hk
      unfold next
      simp only [hcell, ite_true]
      exact Prod.ext rfl (by omega)
  rw [strike, walk w (Nat.le_refl w)]
  have hwcell : evol seed a ((a : Int) - w - 1) = false := by
    rw [evol_seed, show (a : Int) - w - 1 = (a : Int) - ↑(w + 1) by omega]
    exact hwhite
  unfold next
  simp only [hwcell, Bool.false_eq_true, ite_false]

/-- **2-adic periodicity of right-edge strikes:** if `P` is a common period of right diagonals
`R 1, …, R n` (for instance `P = 2 ^ n` unconditionally via `Rule30Diagonals.R_periodic`, or
`P = 64` for `n ≤ 14`, or `P = 256` for `n ≤ 23`), then the first `n` steps of `strike seed (t, t)`
shift rigidly by `(P, P)` whenever `t` shifts by `P`. -/
theorem right_edge_strike_periodic {n P : Nat}
    (hper : ∀ j t, 1 ≤ j → j ≤ n → Rule30Diagonals.R j (t + P) = Rule30Diagonals.R j t) :
    ∀ t k, k ≤ n →
      strike seed (t + P, ↑(t + P)) k = ((strike seed (t, t) k).1 + P, (strike seed (t, t) k).2 + P) := by
  intro t k
  induction k with
  | zero => intro _; simp [strike]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    let q := strike seed (t, t) k
    have hl : (q.1 : Int) - q.2 = k := by
      have := level (x := seed) (t, t) k
      simpa [q] using this
    have hR : evol seed (q.1 + P) (q.2 + P - 1) = evol seed q.1 (q.2 - 1) := by
      rw [evol_seed, evol_seed,
          show q.2 + P - 1 = ↑(q.1 + P) - ↑(k + 1) by omega,
          show q.2 - 1 = ↑q.1 - ↑(k + 1) by omega]
      exact hper (k + 1) q.1 (by omega) hk
    rw [strike, hprev, strike]
    change next seed (q.1 + P, q.2 + P) = ((next seed q).1 + P, (next seed q).2 + P)
    unfold next
    simp only [hR]
    split
    · exact Prod.ext rfl (by omega)
    · exact Prod.ext (by omega) rfl

/-- **Exact 2-adic ruler split sieve theorem:** if two adjacent right-edge strikes `(a, a)` and
`(a + 1, a + 1)` meet within `n` steps, and `P` is a common period of `R 1, …, R n`, then for every
`m : Nat` the shifted pair `(a + m * P, a + m * P)` and `(a + 1 + m * P, a + 1 + m * P)` also
coalesces in `n` steps and therefore cannot be a right-edge band split. -/
theorem right_edge_merger_periodic {n P a : Nat}
    (hper : ∀ j t, 1 ≤ j → j ≤ n → Rule30Diagonals.R j (t + P) = Rule30Diagonals.R j t)
    (hmeet : strike seed (a, a) n = strike seed (a + 1, ↑(a + 1)) n) :
    ∀ m : Nat, Linked (Black seed) (a + m * P, ↑(a + m * P)) (a + 1 + m * P, ↑(a + 1 + m * P)) := by
  have shiftM : ∀ m t, strike seed (t + m * P, ↑(t + m * P)) n =
      ((strike seed (t, t) n).1 + m * P, (strike seed (t, t) n).2 + ↑(m * P)) := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have e : t + (m + 1) * P = (t + m * P) + P := by rw [Nat.succ_mul]; omega
      rw [e, right_edge_strike_periodic hper (t + m * P) n (Nat.le_refl n), ih t]
      exact Prod.ext (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  intro m
  refine (linked_iff_meet (edge_black _) (edge_black _)).2 ⟨n, n, ?_⟩
  rw [shiftM m a, shiftM m (a + 1), hmeet]

/-- Unconditional `2 ^ n`-periodic form of the ruler split sieve, directly from
`Rule30Diagonals.R_periodic`. -/
theorem right_edge_merger_periodic_two_pow {n a : Nat}
    (hmeet : strike seed (a, a) n = strike seed (a + 1, ↑(a + 1)) n) :
    ∀ m : Nat, Linked (Black seed) (a + m * 2 ^ n, ↑(a + m * 2 ^ n))
      (a + 1 + m * 2 ^ n, ↑(a + 1 + m * 2 ^ n)) := by
  refine right_edge_merger_periodic (P := 2 ^ n) (fun j t _ hjn => ?_) hmeet
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hjn
  have loop : ∀ r s, Rule30Diagonals.R j (s + r * 2 ^ j) = Rule30Diagonals.R j s := by
    intro r; induction r with
    | zero => intro s; simp
    | succ r ih =>
      intro s
      rw [show s + (r + 1) * 2 ^ j = (s + r * 2 ^ j) + 2 ^ j by rw [Nat.succ_mul]; omega,
          Rule30Diagonals.R_periodic, ih]
  rw [hc, Nat.mul_comm]
  exact loop c t

/-- **Parity law for right-edge band splits:** for every `m`, `(2m, 2m)` and `(2m + 1, 2m + 1)`
merge in one step at `(2m + 1, 2m)`. Hence every permanent right-edge band split `a ≥ 1` (including
every clock-doubling cut `E(2^e)`) is strictly even. -/
theorem right_edge_split_even {a : Nat} (ha : 1 ≤ a)
    (hsplit : ¬Linked (Black seed) (a - 1, ↑(a - 1)) (a, a)) : a % 2 = 0 := by
  by_cases hodd : a % 2 = 0
  · exact hodd
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have hm : strike seed (0, 0) 1 = strike seed (1, 1) 1 := by decide
    have hlink := right_edge_merger_periodic_two_pow (n := 1) (a := 0) hm m
    have e1 : 0 + m * 2 ^ 1 = 2 * m := by omega
    have e2 : 0 + 1 + m * 2 ^ 1 = 2 * m + 1 := by omega
    have e3 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [e1, e2] at hlink
    rw [e3] at hsplit
    exact hsplit hlink

/-! #### Exact mod-64 (75%) and mod-256 (77.34%) 2-adic ruler split sieves -/

/-- One step of the right-edge map on the 24-bit mask `R 0 .. R 23`. -/
def edgeStep24 (m : Nat) : Nat :=
  (m &&& 1) ||| ((((m >>> 1) &&& 1) ^^^ (m &&& 1)) <<< 1) |||
    ((m ^^^ ((m <<< 1) ||| (m <<< 2))) &&& 0xFFFFFC)

/-- 24-bit right-edge state at tick `t`. -/
def edgeMask24 : Nat → Nat
  | 0 => 1
  | t + 1 => edgeStep24 (edgeMask24 t)

private theorem edgeStep24_testBit (m j : Nat) (hj : j < 24) :
    (edgeStep24 m).testBit j =
      match j with
      | 0 => m.testBit 0
      | 1 => xor (m.testBit 1) (m.testBit 0)
      | k + 2 => xor (m.testBit (k + 2)) (m.testBit (k + 1) || m.testBit k) := by
  unfold edgeStep24
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  match j with
  | 0 =>
    simp [show Nat.testBit 0xFFFFFC 0 = false by decide,
          show Nat.testBit 1 0 = true by decide]
  | 1 =>
    simp [show Nat.testBit 0xFFFFFC 1 = false by decide,
          show Nat.testBit 1 1 = false by decide,
          show Nat.testBit 1 0 = true by decide]
  | k + 2 =>
    have h0 : Nat.testBit 1 (k + 2) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 2 by omega)
        omega)
      simp [this]
    have h1 : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
        omega)
      simp [this]
    have hmaskAll : ∀ i, i < 22 → Nat.testBit 0xFFFFFC (i + 2) = true := by decide
    have hmask : Nat.testBit 0xFFFFFC (k + 2) = true := hmaskAll k (by omega)
    have hge1 : 1 ≤ k + 2 := by omega
    have hge2 : 2 ≤ k + 2 := by omega
    simp only [h0, h1, hmask, Bool.and_false, Bool.false_or, Bool.and_true,
      decide_eq_true hge1, decide_eq_true hge2, Bool.true_and,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    cases m.testBit (k + 2) <;> cases m.testBit (k + 1) <;> cases m.testBit k <;> rfl

private theorem edgeMask24_testBit : ∀ t j, j < 24 → (edgeMask24 t).testBit j = Rule30Diagonals.R j t
  | 0, j, _ => by
    cases j with
    | zero => decide
    | succ j =>
      simp only [edgeMask24, Rule30Diagonals.R, Rule30Jen.cell]
      have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j + 1 by omega); omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      simp; omega
  | t + 1, j, hj => by
    rw [edgeMask24, edgeStep24_testBit _ _ hj]
    match j with
    | 0 =>
      dsimp only
      rw [edgeMask24_testBit t 0 (by omega), Rule30Diagonals.R_zero, Rule30Diagonals.R_zero]
    | 1 =>
      dsimp only
      rw [edgeMask24_testBit t 1 (by omega), edgeMask24_testBit t 0 (by omega),
          Rule30Diagonals.R_one_succ, Rule30Diagonals.R_zero]
      cases Rule30Diagonals.R 1 t <;> rfl
    | k + 2 =>
      dsimp only
      rw [edgeMask24_testBit t (k + 2) hj, edgeMask24_testBit t (k + 1) (by omega),
          edgeMask24_testBit t k (by omega), Rule30Diagonals.R_step]

private def edgePacked256 : Nat :=
  0xffffff249249db6db7451451baebaf6596591c71c7041041fbefbf489489b76b77511511aeeaef599599a86a87581581c7ec7f4123c9bedd375232d1ae0e2f59f9d9a8484757b7c1aa513f55af09ac54f763ab911e566fe9aa1998560787aa017a55ffa5ac495c63b7c41e513be9af089859f787c74a7a41b5a5bf8c5a8983c5777d3b111308eff0f7994f4c87b4c3818c3e7f7409c9cbf737364cd1d1b42f2e8bd9d976474711c1bcef3f539909b086f78f819174806fcb8019388007e780019a7fff86124981edb77e9451c96baf3716590cf1c7039041fe6fbf9214896deb77a295115d6aefb3159950ea87af9581626c7f1da3c9045d37fbb2d1488e2fb779d98cc8477437c1cbd13f352f090ad4f7f62b9191d66f6f2a1914d607ec2a0123d5ffdd2c4932e3b70d9e51f469af4c1859b407c78bfa417525bfcada893545770abb11f588ef4c7799c3cc873e438109be7ff689c99177376eccd1a2342f5e0bd9a9f6475691c1b16f3f8f19097906f7a7019161006f1f0019e900079700016cffffa392495e6db7b214518debaf8296597d71c7131041f0efbf4f9489c26b773e151109eaeff69599916a876f158114ec7fec23c923dd37dd32d1330e2fd0f9d92f4847d4b7c12b513fd8af094754f7bcab9153566fb0aa198f560774aa01cb55ff38ac49e763b7211e51dee9af299859d687c7317a410ea5bff95a8926c577da3b114608efc1f799404c87bfc381893e7f7709c9ccf737434cd1c0b42f3f8bd9d276472e11c1d9ef3f469909c186f73e819109806ff680199180076e8001197fff071249fcedb79394516e6bafa216595df1c7b290418d6fbf83148980eb777f9511126aefee159999ea87869581816c7f7ea3c9c95d3736b2d1d18e2f3079d90fc847f937c126d13fda2f0945d4f7bb2b9188d66f782a19a7d607612a011ed5fff22c494de3b7c29e513d69afd318592d07c7e2fa419e25bf69da8918457707bb11fc88ef93779970cc87cf438134be7f0b89c9f6773791ccd16f342f190bd906f6470191c1006f3f0019090006f700019100006f000019000007000001

private def edgeAt256 (r : Nat) : Nat := (edgePacked256 >>> (24 * (r % 256))) &&& 0xFFFFFF

private def allBin (f : Nat → Bool) : Nat → Nat → Bool
  | lo, 0 => f lo
  | lo, k + 1 => allBin f lo k && allBin f (lo + 2 ^ k) k

private theorem allBin_true {f : Nat → Bool} : ∀ k lo, allBin f lo k = true →
    ∀ r, lo ≤ r → r < lo + 2 ^ k → f r = true
  | 0, lo, h, r, h1, h2 => by
    have : r = lo := by omega
    subst this; exact h
  | k + 1, lo, h, r, h1, h2 => by
    simp only [allBin, Bool.and_eq_true] at h
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : r < lo + 2 ^ k
    · exact allBin_true k lo h.1 r h1 hlt
    · exact allBin_true k (lo + 2 ^ k) h.2 r (by omega) (by omega)

private theorem edgeAt256_zero : edgeAt256 0 = 1 := by decide +kernel

private theorem edgeAt256_step_all :
    allBin (fun r => edgeStep24 (edgeAt256 r) == edgeAt256 (r + 1)) 0 8 = true := by
  decide +kernel

private theorem edgeAt256_eq (t : Nat) : edgeAt256 t = edgeMask24 t := by
  induction t with
  | zero => exact edgeAt256_zero
  | succ t ih =>
    have hstep := allBin_true 8 0 edgeAt256_step_all (t % 256) (Nat.zero_le _) (Nat.mod_lt t (by decide))
    have heq : edgeStep24 (edgeAt256 (t % 256)) = edgeAt256 (t % 256 + 1) := beq_iff_eq.1 hstep
    have h1 : edgeAt256 (t % 256) = edgeAt256 t := by unfold edgeAt256; simp
    have h2 : edgeAt256 (t % 256 + 1) = edgeAt256 (t + 1) := by
      unfold edgeAt256; rw [show (t % 256 + 1) % 256 = (t + 1) % 256 by omega]
    rw [h1, h2, ih] at heq
    exact heq.symm

/-- Right-edge diagonals `R 0 .. R 23` are all strictly periodic with period `256`. -/
theorem R_period_256 (j t : Nat) (hj : j < 24) :
    Rule30Diagonals.R j (t + 256) = Rule30Diagonals.R j t := by
  rw [← edgeMask24_testBit (t + 256) j hj, ← edgeMask24_testBit t j hj,
      ← edgeAt256_eq (t + 256), ← edgeAt256_eq t]
  unfold edgeAt256
  rw [show (t + 256) % 256 = t % 256 by omega]

private theorem edgeAt256_mod64_all :
    allBin (fun r => (edgeAt256 r &&& 0x7FFF) == (edgeAt256 (r % 64) &&& 0x7FFF)) 0 8 = true := by
  decide +kernel

/-- Right-edge diagonals `R 0 .. R 14` are all strictly periodic with period `64`. -/
theorem R_period_64 (j t : Nat) (hj : j < 15) :
    Rule30Diagonals.R j (t + 64) = Rule30Diagonals.R j t := by
  have maskEq : ∀ s, (edgeAt256 s &&& 0x7FFF) = (edgeAt256 (s % 64) &&& 0x7FFF) := by
    intro s
    have h := allBin_true 8 0 edgeAt256_mod64_all (s % 256) (Nat.zero_le _) (Nat.mod_lt s (by decide))
    have h1 := beq_iff_eq.1 h
    have hL : edgeAt256 (s % 256) = edgeAt256 s := by unfold edgeAt256; simp
    rw [hL, show s % 256 % 64 = s % 64 by omega] at h1
    exact h1
  have hbit : Nat.testBit 0x7FFF j = true := by revert j hj; decide
  have eqMask : (edgeMask24 (t + 64) &&& 0x7FFF) = (edgeMask24 t &&& 0x7FFF) := by
    rw [← edgeAt256_eq (t + 64), ← edgeAt256_eq t, maskEq (t + 64), maskEq t,
        show (t + 64) % 64 = t % 64 by omega]
  have htb := congrArg (fun m => Nat.testBit m j) eqMask
  simp only [Nat.testBit_and, hbit, Bool.and_true] at htb
  rwa [edgeMask24_testBit _ _ (by omega), edgeMask24_testBit _ _ (by omega)] at htb

private def edgeStrikeRow (t0 : Nat) : Nat → Nat
  | 0 => t0
  | k + 1 =>
    let r := edgeStrikeRow t0 k
    if (edgeAt256 r).testBit (k + 1) then r else r + 1

private theorem strike_eq_edgeStrikeRow (t0 : Nat) : ∀ k, k < 24 →
    strike seed (t0, t0) k = (edgeStrikeRow t0 k, (edgeStrikeRow t0 k : Int) - k)
  | 0, _ => by simp [strike, edgeStrikeRow]
  | k + 1, hk => by
    have ih := strike_eq_edgeStrikeRow t0 k (by omega)
    rw [strike, ih]
    let r := edgeStrikeRow t0 k
    have hcell : evol seed r ((r : Int) - k - 1) = (edgeAt256 r).testBit (k + 1) := by
      rw [evol_seed, show (r : Int) - k - 1 = (r : Int) - ↑(k + 1) by omega,
          edgeAt256_eq, edgeMask24_testBit r (k + 1) hk]
      rfl
    change next seed (r, (r : Int) - k) =
      (if (edgeAt256 r).testBit (k + 1) then r else r + 1,
       ((if (edgeAt256 r).testBit (k + 1) then r else r + 1 : Nat) : Int) - ↑(k + 1))
    unfold next
    rw [hcell]
    split
    · exact Prod.ext rfl (by omega)
    · exact Prod.ext rfl (by omega)

/-- Bitmask of the 16 surviving right-edge split residues modulo 64
(`{0, 2, 4, 8, 12, 16, 18, 24, 26, 32, 36, 40, 44, 48, 52, 56}`). -/
def rulerMask64 : Nat := 0x111111105051115

/-- Bitmask of the 58 surviving right-edge split residues modulo 256. -/
def rulerMask256 : Nat := 0x11110105051115011111110505111101111101050510110111111105051115

private theorem check_sieve_64 :
    allBin (fun r =>
      rulerMask64.testBit r || (0 < r && (edgeStrikeRow (r - 1) 12 == edgeStrikeRow r 12))) 0 6 = true := by
  decide +kernel

private theorem check_sieve_256 :
    allBin (fun r =>
      rulerMask256.testBit r || (0 < r && (edgeStrikeRow (r - 1) 21 == edgeStrikeRow r 21))) 0 8 = true := by
  decide +kernel

/-- **Exact mod-64 right-edge ruler split sieve (75% of all right-edge ticks excluded for all time):**
every right-edge band split `a ≥ 1` (including every clock-doubling cut `E(2^e)`) satisfies
`a % 64 ∈ {0, 2, 4, 8, 12, 16, 18, 24, 26, 32, 36, 40, 44, 48, 52, 56}`. -/
theorem right_edge_split_mod64 {a : Nat} (ha : 1 ≤ a)
    (hsplit : ¬Linked (Black seed) (a - 1, ↑(a - 1)) (a, a)) :
    rulerMask64.testBit (a % 64) = true := by
  cases hb : rulerMask64.testBit (a % 64) with
  | true => rfl
  | false =>
    exfalso
    let r := a % 64
    let m := a / 64
    have hall := allBin_true 6 0 check_sieve_64 r (Nat.zero_le _) (Nat.mod_lt a (by decide))
    simp only [r, hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    obtain ⟨hrpos, hrow⟩ := hall
    have hmeet : strike seed (r - 1, ↑(r - 1)) 12 = strike seed (r, r) 12 := by
      rw [strike_eq_edgeStrikeRow (r - 1) 12 (by decide), strike_eq_edgeStrikeRow r 12 (by decide), hrow]
    have hlink := right_edge_merger_periodic (n := 12) (P := 64) (a := r - 1)
      (fun j t _ hj => R_period_64 j t (by omega))
      (by rwa [show r - 1 + 1 = r by omega]) m
    have ea1 : r - 1 + m * 64 = a - 1 := by
      have := Nat.div_add_mod a 64
      have hmul : a / 64 * 64 = 64 * (a / 64) := Nat.mul_comm _ _
      dsimp [r, m]; omega
    have ea2 : r - 1 + 1 + m * 64 = a := by
      have := Nat.div_add_mod a 64
      have hmul : a / 64 * 64 = 64 * (a / 64) := Nat.mul_comm _ _
      dsimp [r, m]; omega
    rw [ea1, ea2] at hlink
    exact hsplit hlink

/-- **Exact mod-256 right-edge ruler split sieve (198 / 256 = 77.34375% excluded for all time):**
every right-edge band split `a ≥ 1` lies in the 58-residue set `rulerMask256`. -/
theorem right_edge_split_mod256 {a : Nat} (ha : 1 ≤ a)
    (hsplit : ¬Linked (Black seed) (a - 1, ↑(a - 1)) (a, a)) :
    rulerMask256.testBit (a % 256) = true := by
  cases hb : rulerMask256.testBit (a % 256) with
  | true => rfl
  | false =>
    exfalso
    let r := a % 256
    let m := a / 256
    have hall := allBin_true 8 0 check_sieve_256 r (Nat.zero_le _) (Nat.mod_lt a (by decide))
    simp only [r, hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    obtain ⟨hrpos, hrow⟩ := hall
    have hmeet : strike seed (r - 1, ↑(r - 1)) 21 = strike seed (r, r) 21 := by
      rw [strike_eq_edgeStrikeRow (r - 1) 21 (by decide), strike_eq_edgeStrikeRow r 21 (by decide), hrow]
    have hlink := right_edge_merger_periodic (n := 21) (P := 256) (a := r - 1)
      (fun j t _ hj => R_period_256 j t (by omega))
      (by rwa [show r - 1 + 1 = r by omega]) m
    have ea1 : r - 1 + m * 256 = a - 1 := by
      have := Nat.div_add_mod a 256
      have hmul : a / 256 * 256 = 256 * (a / 256) := Nat.mul_comm _ _
      dsimp [r, m]; omega
    have ea2 : r - 1 + 1 + m * 256 = a := by
      have := Nat.div_add_mod a 256
      have hmul : a / 256 * 256 = 256 * (a / 256) := Nat.mul_comm _ _
      dsimp [r, m]; omega
    rw [ea1, ea2] at hlink
    exact hsplit hlink
