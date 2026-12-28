/-! ### Which clocks does a strike inherit? -/

/-- Compare a row up to the tip with a single later row shifted west.
For a left-bounded initial row this compares only finitely many bits. -/
def PrefixReturn (x : Int → Bool) (q : Cell) (P : Nat) : Prop :=
  ∀ z, z ≤ q.2 → evol x (q.1 + P) (z - P) = evol x q.1 z

/-- Period in rows, hence twice as many onward steps. -/
def Follows (x : Int → Bool) (q : Cell) (P : Nat) : Prop :=
  ∃ m, ∀ n, m ≤ n → strike x q (n + 2 * P) =
    ((strike x q n).1 + P, (strike x q n).2 - P)

private theorem prefix_tick {q : Cell} {P : Nat} (h : PrefixReturn x q P) (z : Int)
    (lt : z < q.2) : evol x (q.1 + 1 + P) (z - P) = evol x (q.1 + 1) z := by
  rw [show q.1 + 1 + P = q.1 + P + 1 by omega]
  show rule _ _ _ = rule _ _ _
  rw [show z - P - 1 = z - 1 - P by omega, show z - P + 1 = z + 1 - P by omega,
    h _ (by omega), h _ (by omega), h _ (by omega)]

private theorem prefix_step {q : Cell} {P : Nat} (b : Black x q) (h : PrefixReturn x q P) :
    PrefixReturn x (next x q) P := by
  unfold next
  split
  · exact fun z hz => h z (by simp only at hz; omega)
  · intro z hz
    change z ≤ q.2 at hz
    change evol x (q.1 + 1 + P) (z - P) = evol x (q.1 + 1) z
    by_cases e : z = q.2
    · have a : evol x (q.1 + P) (q.2 - P) = true := (h _ (Int.le_refl _)).trans b
      rw [e, show q.1 + 1 + P = q.1 + P + 1 by omega, below a, below b,
        show q.2 - P - 1 = q.2 - 1 - P by omega, h _ (by omega)]
    · exact prefix_tick h z (by omega)

/-- Even the diagonal that is newly included on a down step inherits the same clock. -/
theorem return_along {q : Cell} {P : Nat} (b : Black x q) (h : PrefixReturn x q P) :
    ∀ n, PrefixReturn x (strike x q n) P
  | 0 => h
  | n + 1 => prefix_step (strike_black b n) (return_along b h n)

private theorem return_later {q : Cell} {P : Nat} (h : PrefixReturn x q P) :
    ∀ n : Nat, PrefixReturn x (q.1 + n, q.2 - n) P
  | 0 => by simpa using h
  | n + 1 => by
    intro z hz
    exact prefix_tick (return_later h n) z (by simp only at *; omega)

open Rule30AgedLeftDiagonals (PeriodFrom Ld_recurrence period_mul)

/-- There is one white diagonal for each proposed clock. A black tip carrying
that clock must already be on its west side. Late enough the converse holds. -/
theorem return_wall {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P : Nat} (pos : 0 < P) :
    ∃ J T : Nat, J ≤ 2^P * 2^P ∧ (∀ t : Nat, T ≤ t → Ld x lo J t = false) ∧
      (∀ q, Black x q → PrefixReturn x q P → (q.1 : Int) + q.2 < lo + J) ∧
      ∀ q : Cell, T ≤ q.1 → (q.1 : Int) + q.2 < lo + J → PrefixReturn x q P := by
  obtain ⟨d, law, h0, clocks, same⟩ := Rule30ClockReach.recurrent_copy (Ld_recurrence left)
    (by simpa [Ld, evol] using root)
  have zero : ∀ t, d 0 t = true := by
    intro t; induction t with
    | zero => exact h0
    | succ t ih => exact (law.1 t).trans ih
  have one : ∀ t, d 1 t = true := by
    intro t
    rw [← (same 1).1 t (Nat.zero_le _), show t + 2^1 = t+1+1 by omega, law.2.1, zero]
    rfl
  have base : ∀ i, i ≤ 1 → PeriodFrom (d i) 0 P := by
    intro i hi t _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [zero, zero]
    · rw [one, one]
  obtain ⟨J, -, cap, per, white, flip⟩ :=
    Rule30RootedWhiteReturns.first_clock_loss law h0
      (fun i => ⟨2^i, Nat.two_pow_pos _, (same i).1⟩) pos (Nat.le_refl 1) base
  refine ⟨J, 2^J, by omega, fun t ht => ((same J).2 t ht).symm.trans (white t), ?_, ?_⟩
  · intro q b r
    have clock (i : Nat) (hi : lo + i ≤ q.1 + q.2) : PeriodFrom (Ld x lo i) q.1 P := by
      intro t ht
      have a := return_later r (t - q.1) (lo - t + i) (by simp only; omega)
      simp only [Nat.add_sub_of_le ht] at a
      unfold Ld
      rw [show lo - ((t + P : Nat) : Int) + i = lo - t + i - P by omega, a]
    by_cases h : lo + (J + 1 : Nat) ≤ q.1 + q.2
    · let t := q.1 + 2^(J+1)
      have e := flip t
      rw [(same _).2 _ (by unfold t; omega), (same _).2 _ (by unfold t; omega),
        clock (J+1) h t (Nat.le_add_right _ _)] at e
      revert e; cases Ld x lo (J+1) t <;> simp
    by_cases e : (q.1 : Int) + q.2 = lo + J
    · let k := 2^J
      have le : 2^J ≤ q.1 + k * P :=
        Nat.le_trans (Nat.le_mul_of_pos_right k pos) (Nat.le_add_left _ _)
      have w := ((same J).2 _ le).symm.trans (white _)
      rw [period_mul (clock J (by omega)) k q.1 (Nat.le_refl _)] at w
      unfold Ld at w
      rw [show lo - q.1 + J = q.2 by omega] at w
      exact absurd b (by unfold Black; rw [w]; decide)
    omega
  · intro q late west z hz
    by_cases outside : z < lo - q.1
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ outside]
    let i := (z - lo + q.1).toNat
    have le : i ≤ J := by unfold i; omega
    have time := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) le) late
    have a := per i le q.1 (Nat.zero_le _)
    rw [(same i).2 _ (by omega), (same i).2 _ time] at a
    unfold Ld at a
    rwa [show lo - ((q.1 + P : Nat) : Int) + i = z - P by unfold i; omega,
         show lo - q.1 + i = z by unfold i; omega] at a

/-- The diagonal number of an onward cell. -/
def diag (q : Cell) : Int := q.1 + q.2

private theorem diag_step (q : Cell) :
    diag q - 1 ≤ diag (next x q) ∧ diag (next x q) ≤ diag q + 1 := by
  unfold diag next; split <;> simp only <;> omega

private theorem diag_eq {q : Cell} {P n : Nat} :
    diag (strike x q (n + 2 * P)) = diag (strike x q n) ↔
      strike x q (n + 2 * P) = ((strike x q n).1 + P, (strike x q n).2 - P) := by
  have := level (x := x) q n
  have := level (x := x) q (n + 2*P)
  unfold diag
  constructor
  · intro h; exact Prod.ext (by omega) (by omega)
  · intro h; rw [h]; simp only; omega

/-- In a finite strip the comparison of the path with its translate cannot
change sign without equality, and it cannot remain strictly one-sided. -/
private theorem align {q : Cell} {lo hi : Int} {P : Nat}
    (bound : ∀ n, lo ≤ diag (strike x q n) ∧ diag (strike x q n) < hi) :
    ∃ n, diag (strike x q (n + 2*P)) = diag (strike x q n) := by
  apply Classical.byContradiction
  intro no
  let f := fun n => diag (strike x q n)
  have diff (n) : f (n+2*P) ≠ f n := fun h => no ⟨n,h⟩
  have step (n) : f n - 1 ≤ f (n+1) ∧ f (n+1) ≤ f n + 1 := diag_step (strike x q n)
  have parity (n) : f n = 2 * (strike x q n).1 - ((q.1 : Int) - q.2 + n) := by
    have := level (x := x) q n
    unfold f diag; omega
  have same (n) : f (n+2*P) < f n ↔ f (0+2*P) < f 0 := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [← ih, show n + 1 + 2 * P = n + 2 * P + 1 by omega]
      have d := diff (n+1)
      rw [show n + 1 + 2 * P = n + 2 * P + 1 by omega] at d
      have := diff n; have := step n; have := step (n+2*P)
      have := parity n; have := parity (n+2*P)
      omega
  have span (n) : lo ≤ f n ∧ f n < hi := bound n
  by_cases h : f (0+2*P) < f 0
  · have drop (k : Nat) : f (k*(2*P)) + k ≤ f 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        have := (same (k*(2*P))).2 h
        omega
    have := drop (hi-lo).toNat; have := span 0; have := span ((hi-lo).toNat*(2*P)); omega
  · have rise (k : Nat) : f 0 + k ≤ f (k*(2*P)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        have := mt (same (k*(2*P))).1 h
        have := diff (k*(2*P))
        omega
    have := rise (hi-lo).toNat; have := span 0; have := span ((hi-lo).toNat*(2*P)); omega

/-- A single returning prefix forces translation by that very lag. -/
theorem follows_of_return {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) {P : Nat} (pos : 0 < P) (r : PrefixReturn x q P) :
    Follows x q P := by
  obtain ⟨J, _, _, _, cap, _⟩ := return_wall left root pos
  have bound (n) : lo ≤ diag (strike x q n) ∧ diag (strike x q n) < lo + J := by
    have a := strike_black b n
    refine ⟨?_, cap _ a (return_along b r n)⟩
    unfold diag
    apply Int.le_of_not_gt; intro low
    unfold Black at a
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega)] at a
    contradiction
  obtain ⟨m, hm⟩ := align (P := P) bound
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact diag_eq.mp hm
  | succ k ih =>
    let n := m + k
    change strike x q (n + 1 + 2 * P) = ((strike x q (n+1)).1 + P, (strike x q (n+1)).2 - P)
    rw [show n + 1 + 2 * P = n + 2 * P + 1 by omega, strike, ih, strike]
    unfold next
    simp only
    rw [show (strike x q n).2 - P - 1 = (strike x q n).2 - 1 - P by omega,
        return_along b r n _ (by omega)]
    split
    · rfl
    · exact Prod.ext (Nat.add_right_comm _ _ _) rfl

/-- Seeing the shape in black, without reading the intervening white cells, suffices to
reconstruct the western interval. Each step recovers one more cell. -/
theorem recover_west {q : Cell} (b : Black x q) (P d : Nat)
    (copy : ∀ k, k ≤ d → Black x ((strike x q k).1 + P, (strike x q k).2 - P)) :
    ∀ z, q.2 - d ≤ z → z ≤ q.2 → evol x (q.1 + P) (z - P) = evol x q.1 z := by
  induction d generalizing q with
  | zero =>
    intro z low high
    rw [show z = q.2 by omega]
    exact (copy 0 (Nat.le_refl _)).trans b.symm
  | succ d ih =>
    intro z low high
    have now := ih b (fun k hk => copy k (by omega))
    by_cases near : q.2 - d ≤ z
    · exact now z near high
    have after := ih (next_black b) (fun k hk => by
      have a := copy (1+k) (by omega)
      rw [strike_add] at a
      exact a)
    unfold next at after
    split at after
    · exact after z (by simp only; omega) (by simp only; omega)
    · have down := after (z+1) (by simp only; omega) (by simp only; omega)
      simp only at down
      have here := now (z+1) (by omega) (by omega)
      have gate : (evol x (q.1+P) (z+1-P) || evol x (q.1+P) (z+1-P+1)) =
          (evol x q.1 (z+1) || evol x q.1 (z+1+1)) := by
        rw [here]
        by_cases e : z+1 = q.2
        · unfold Black at b
          rw [e, b]; rfl
        · rw [show z+1-P+1 = z+1+1-P by omega, now _ (by omega) (by omega)]
      have l := Rule30FiniteConfigs.evol_left x (q.1+P) (z+1-P)
      have r := Rule30FiniteConfigs.evol_left x q.1 (z+1)
      rw [show z+1-P-1 = z-P by omega, gate, show q.1+P+1 = q.1+1+P by omega, down] at l
      rw [show z+1-1 = z by omega] at r
      exact l.trans r.symm

/-- A finite test. At depth d one needs only the first d steps and their start. -/
theorem return_iff_black_copy {lo : Int} (left : ∀ z, z < lo → x z = false)
    {q : Cell} (b : Black x q) (P : Nat) :
    PrefixReturn x q P ↔ ∀ k, k ≤ (diag q - lo).toNat →
      Black x ((strike x q k).1 + P, (strike x q k).2 - P) := by
  constructor
  · intro h k _
    exact (return_along b h k _ (Int.le_refl _)).trans (strike_black b k)
  · intro h z hz
    by_cases s : z < lo - q.1
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ s]
    · exact recover_west b P _ h z (by unfold diag; omega) hz

/-- One matching western prefix anywhere on the strike is necessary and sufficient
for that *same* period in rows. No extra cycle multiplier is needed. -/
theorem follows_iff_return {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) {P : Nat} (pos : 0 < P) :
    Follows x q P ↔ ∃ n, PrefixReturn x (strike x q n) P := by
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, (return_iff_black_copy left (strike_black b m) P).2 ?_⟩
    intro k _
    rw [← strike_add, ← h _ (Nat.le_add_right _ _)]
    exact strike_black b _
  · rintro ⟨i, r⟩
    obtain ⟨m,h⟩ := follows_of_return left root (strike_black b i) pos r
    refine ⟨i+m, fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
    rw [Nat.add_assoc, strike_add, h k (by omega), ← strike_add]

/-- In the settled picture the first loss of P is a complete classifier of *all*
walks, including those launched outside the settled part. -/
theorem period_cut {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P : Nat} (pos : 0 < P) :
    ∃ J T : Nat, J ≤ 2^P * 2^P ∧ (∀ t : Nat, T ≤ t → Ld x lo J t = false) ∧
      ∀ q, Black x q → T ≤ q.1 → (Follows x q P ↔ diag q < lo + J) := by
  obtain ⟨J,T,cap,w,small,back⟩ := return_wall left root pos
  refine ⟨J,T,cap,w,fun q b late => ⟨?_,fun h => follows_of_return left root b pos (back q late h)⟩⟩
  intro f
  obtain ⟨n,r⟩ := (follows_iff_return left root b pos).1 f
  refine (side (J := lo + J) b (fun t ht => ?_) n).2 (small _ (strike_black b n) r)
  rw [show lo + J - t = lo - t + J by omega]
  exact w t (Nat.le_trans late ht)

/-- The walk stays a bounded distance from the moving left edge. -/
def Confined (x : Int → Bool) (q : Cell) : Prop :=
  ∃ B : Int, ∀ n, diag (strike x q n) ≤ B

private theorem confined_tail {q : Cell} (i : Nat) :
    Confined x (strike x q i) → Confined x q := by
  rintro ⟨B,b⟩
  refine ⟨max B (diag q + i),fun n => ?_⟩
  by_cases h : i ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [strike_add]; exact Int.le_trans (b k) (Int.le_max_left _ _)
  · have := level (x := x) q n; have := row_bounds (x := x) q n
    exact Int.le_trans (show diag (strike x q n) ≤ diag q + i by unfold diag; omega)
      (Int.le_max_right _ _)

private theorem reaches_age {lo : Int} (left : ∀ z, z < lo → x z = false) {q : Cell}
    (b : Black x q) (T : Nat) : ∃ n, T ≤ (strike x q n).1 := by
  let n := 2*T + q.2.natAbs + lo.natAbs
  have a := strike_black b n
  have h := level (x := x) q n
  refine ⟨n, Nat.le_of_not_gt fun lt => ?_⟩
  unfold Black at a
  rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by unfold n at *; omega)] at a
  contradiction

private theorem old_prefix {lo : Int} (left : ∀ z, z < lo → x z = false) {q : Cell}
    {d : Nat} (depth : diag q ≤ lo + d) (age : 2^d - 1 ≤ q.1) :
    PrefixReturn x q (2^d) := by
  intro z hz
  by_cases outside : z < lo - q.1
  · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
      Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ outside]
  let i := (z - lo + q.1).toNat
  have le : i ≤ d := by unfold i; unfold diag at depth; omega
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have a := period_mul (Rule30AgedLeftDiagonals.uniform_period (Ld_recurrence left) i)
    (2^(d-i)) q.1 (by omega)
  rw [← Nat.pow_add, Nat.sub_add_cancel le] at a
  unfold Ld at a
  rwa [show lo - ((q.1 + 2^d : Nat) : Int) + i = z - ↑(2^d : Nat) by unfold i; omega,
       show lo - q.1 + i = z by unfold i; omega] at a

/-- Every confined walk follows a power of two. Its least period in rows therefore
divides a power of two. -/
theorem confined_dyadic {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) (bound : Confined x q) : ∃ e : Nat, Follows x q (2^e) := by
  obtain ⟨B,h⟩ := bound
  let d := (B-lo).toNat
  obtain ⟨n,hn⟩ := reaches_age left b (2^d - 1)
  exact ⟨d,(follows_iff_return left root b (Nat.two_pow_pos d)).2
    ⟨n,old_prefix left (by have := h n; unfold d; omega) hn⟩⟩

/-- Capture is witnessed by a single prefix comparison on the walk. -/
theorem confined_iff_return {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) :
    Confined x q ↔ ∃ n P, 0 < P ∧ PrefixReturn x (strike x q n) P := by
  constructor
  · intro bound
    obtain ⟨e,h⟩ := confined_dyadic left root b bound
    obtain ⟨n,r⟩ := (follows_iff_return left root b (Nat.two_pow_pos e)).1 h
    exact ⟨n,2^e,Nat.two_pow_pos e,r⟩
  · rintro ⟨n,P,pos,r⟩
    obtain ⟨J,_,_,_,cap,_⟩ := return_wall left root pos
    exact confined_tail n ⟨lo + J, fun k => Int.le_of_lt
      (cap _ (strike_black (strike_black b n) k) (return_along (strike_black b n) r k))⟩

/-- An explicit single test per step. An escaping path must stay outside this
logarithmic strip at *every* step. -/
theorem confined_iff_age {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) :
    Confined x q ↔ ∃ n, 2^(diag (strike x q n) - lo).toNat - 1 ≤ (strike x q n).1 := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨n,hn⟩ := reaches_age left b (2^(B-lo).toNat - 1)
    have a := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (diag (strike x q n) - lo).toNat ≤ (B-lo).toNat by have := h n; omega)
    exact ⟨n,Nat.le_trans (Nat.sub_le_sub_right a _) hn⟩
  · rintro ⟨n,h⟩
    exact (confined_iff_return left root b).2
      ⟨n,_,Nat.two_pow_pos _,old_prefix left (by omega) h⟩

/-- Boundedness is downward closed for the product order on row and column.
Synchronize the two paths by spending the row gap on p and the column gap on q. -/
theorem confined_of_le {p q : Cell} (row : p.1 ≤ q.1) (col : p.2 ≤ q.2)
    (h : Confined x q) : Confined x p := by
  let i := q.1 - p.1
  let j := (q.2 - p.2).toNat
  have a := level (x := x) p i
  have c := level (x := x) q j
  have r := row_bounds (x := x) p i
  have s := row_bounds (x := x) q j
  have eq : ((strike x p i).1 : Int) - (strike x p i).2 =
      (strike x q j).1 - (strike x q j).2 := by unfold i j at *; omega
  have le := order (x := x) eq (by unfold i at *; omega)
  obtain ⟨B,b⟩ := h
  refine confined_tail i ⟨B,fun k => ?_⟩
  have u := le k
  have := level (x := x) (strike x p i) k
  have := level (x := x) (strike x q j) k
  have v := b (j+k)
  rw [strike_add] at v
  unfold diag at *
  omega

/-- Arbitrarily late confined starts on any one fixed column suffice. Conversely,
one escaping strike would force every late black start on each column to escape. -/
theorem all_iff_column {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    (c : Int) : (∀ p, Black x p → Confined x p) ↔
      ∀ T : Nat, ∃ t, T ≤ t ∧ Black x (t,c) ∧ Confined x (t,c) := by
  constructor
  · intro h T
    apply Classical.byContradiction
    intro no
    refine Rule30FiniteConfigs.no_column_eventually_constant root left c ⟨T,false,fun t ht => ?_⟩
    cases e : evol x t c with
    | false => rfl
    | true => exact absurd ⟨t,ht,e,h _ e⟩ no
  · intro cofinal p b
    obtain ⟨n,e⟩ := reaches_column left b (Int.min_le_left p.2 c)
    obtain ⟨t,ht,_,h⟩ := cofinal (strike x p n).1
    exact confined_tail n (confined_of_le ht (by simp only; omega) h)

open Rule30Realization (seed evol_seed)

/-- The whole seed question reduces to arbitrarily late successes on the
right edge, using only the depth and age of one tip at a time. -/
theorem seed_iff_right_edge :
    (∀ p, Black seed p → Confined seed p) ↔ ∀ T : Nat, ∃ t n : Nat, T ≤ t ∧
      2^(diag (strike seed (t,t) n)).toNat - 1 ≤ (strike seed (t,t) n).1 := by
  have left : ∀ z : Int, z < 0 → seed z = false := by
    intro z hz; simp only [seed, decide_eq_false_iff_not]; omega
  have edge (t : Nat) : Black seed (t,t) := by
    unfold Black; simp only [evol_seed]
    simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero t
  have test (t : Nat) := confined_iff_age left (by decide) (edge t)
  simp only [Int.sub_zero] at test
  constructor
  · intro h T
    obtain ⟨n,hn⟩ := (test T).1 (h _ (edge T))
    exact ⟨T,n,Nat.le_refl _,hn⟩
  · intro ok p _
    obtain ⟨t,n,late,age⟩ := ok (p.1 + p.2.natAbs)
    exact confined_of_le (by simp only; omega) (by simp only; omega) ((test t).2 ⟨n,age⟩)
