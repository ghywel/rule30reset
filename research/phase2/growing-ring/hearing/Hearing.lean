module

public import GrowingRing

/-! Rule 30 beside a black wall. The row ends at the wall on the right. At its far end stands a black cell, and
    behind that one new cell is added at every tick, in any colour. Depths count from the wall.
    If the added cell is always black this is the pyramid with a wall beside it. If it is always the opposite of the
    last cell it is the West ring. The question is what the last cell, the one at the wall, can still tell. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Hearing
open Rule30Jen Rule30Realization Rule30GrowingRing

structure Growth (n : Nat) (s : History) : Prop where
  pos : 0 < n
  seam : ∀ t, s t (n+t) = true
  step : ∀ t j, j < n+t →
    s (t+1) j = rule (s t (j+1)) (s t j) (if j=0 then true else s t (j-1))

/-- The cell added at tick `t`. -/
def added (n : Nat) (s : History) (t : Nat) : Bool := s (t+1) (n+t)

theorem west_iff {n : Nat} {s : History} :
    West n s ↔ Growth n s ∧ ∀ t, added n s t = !(tip s t) :=
  ⟨fun h => ⟨⟨h.pos,h.seam,h.step⟩,h.feed⟩, fun h => ⟨h.1.pos,h.1.seam,h.1.step,h.2⟩⟩

/-- Every start and every law for the added cells give a growth. The law may look at the row. -/
def run (n : Nat) (f : Nat → Row → Bool) (x : Row) : History
  | 0, j => if j < n then x j else true
  | t+1, j =>
    if j < n+t then
      rule (run n f x t (j+1)) (run n f x t j) (if j=0 then true else run n f x t (j-1))
    else if j = n+t then f t (run n f x t) else true

theorem run_growth {n : Nat} (hn : 0 < n) (f : Nat → Row → Bool) (x : Row) :
    Growth n (run n f x) ∧ ∀ t, added n (run n f x) t = f t (run n f x t) := by
  refine ⟨⟨hn, fun t => ?_, fun t j hj => by rw [run, ite_eq_left hj]⟩, fun t => ?_⟩
  · cases t with
    | zero => simp [run]
    | succ t => simp [run]
  · rw [added, run, ite_eq_right (by omega), ite_eq_left rfl]

private theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ j, motive j → motive (j+1) → motive (j+2)) (j : Nat) : motive j := by
  suffices h : motive j ∧ motive (j+1) from h.1
  induction j with
  | zero => exact ⟨zero,one⟩
  | succ j ih => exact ⟨ih.2, more j ih.1 ih.2⟩

variable {n n' : Nat} {s s' : History}

theorem col_eq (h : Growth n s) (j t : Nat) (hj : j ≤ n+t) : col s j t = s t j := by
  induction j using twoStep generalizing t with
  | zero => rfl
  | one =>
    have hn := h.pos
    have e := h.step t 0 (by omega)
    simp [col,tip,e,rule]
  | more j ih ih' =>
    rw [col, ih' (t+1) (by omega), ih' t (by omega), ih t (by omega), h.step t (j+1) (by omega)]
    simp [rule]

/-- The black cell at the far end, and the lane outside it: the opposite of the added cell. -/
theorem lanes_eq (h : Growth n s) (t : Nat) :
    lane s n 0 t = true ∧ lane s n 1 t = !(added n s t) := by
  have hn := h.pos
  have a := col_eq h (n+t) t (by omega)
  rw [h.seam] at a
  have b : col s (n+t) (t+1) = added n s t := col_eq h (n+t) (t+1) (by omega)
  refine ⟨a,?_⟩
  unfold lane
  generalize e : n+t = i at *
  cases i with
  | zero => omega
  | succ i => rw [col, b, a]; simp

/-- All later lanes rebuilt from the companion alone. -/
def ln (d : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | 1, t => d t
  | j+2, t => xor (ln d j (t+1)) (ln d j t || ln d (j+1) t)

theorem ln_step (d : Nat → Bool) (j t : Nat) :
    ln d (j+2) t = xor (ln d j (t+1)) (ln d j t || ln d (j+1) t) := rfl

theorem lane_ln (h : Growth n s) (j t : Nat) : lane s n j t = ln (fun i => !(added n s i)) j t := by
  induction j using twoStep generalizing t with
  | zero => exact (lanes_eq h t).1
  | one => exact (lanes_eq h t).2
  | more j ih ih' => rw [lane_step, ih, ih, ih', ln]

private theorem peel : ∀ a x b a' x' : Bool, xor a x = xor a' x' →
    xor (xor a b) x = xor (xor a' b) x' := by decide
private theorem cancel : ∀ a x a' : Bool, xor a x = xor a' x → a = a' := by decide
private theorem cancel' : ∀ a x x' : Bool, xor a x = xor a x' → x = x' := by decide

/-- Lane `2m` reads `m` letters. Lane `2m+1` is the next letter, changed by a function of those `m`. -/
theorem ln_window (d d' : Nat → Bool) (m : Nat) : ∀ t u,
    (∀ i, i < m → d (t+i) = d' (u+i)) →
    ln d (2*m) t = ln d' (2*m) u ∧
    xor (ln d (2*m+1) t) (d (t+m)) = xor (ln d' (2*m+1) u) (d' (u+m)) := by
  induction m with
  | zero => intro t u _; simp [ln]
  | succ m ih =>
    intro t u a
    have p := ih t u (fun i hi => a i (by omega))
    have q := ih (t+1) (u+1) (fun i hi => by
      have := a (i+1) (by omega)
      rwa [show t+(i+1)=t+1+i by omega, show u+(i+1)=u+1+i by omega] at this)
    have o : ln d (2*m+1) t = ln d' (2*m+1) u := by
      have := p.2
      rw [a m (by omega)] at this
      exact cancel _ _ _ this
    have e : ln d (2*m+2) t = ln d' (2*m+2) u := by rw [ln_step, ln_step, q.1, p.1, o]
    refine ⟨e, ?_⟩
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, ln_step d, ln_step d', o, show 2*m+1+1 = 2*m+2 by omega, e,
      show t+(m+1) = t+1+m by omega, show u+(m+1) = u+1+m by omega]
    exact peel _ _ _ _ _ q.2

/-- The same for the stationary columns. -/
theorem col_window (s s' : History) (j : Nat) : ∀ t u,
    (∀ i, i < j → tip s (t+i) = tip s' (u+i)) →
    xor (col s j t) (tip s (t+j)) = xor (col s' j u) (tip s' (u+j)) := by
  induction j using twoStep with
  | zero => intro t u _; simp [col]
  | one => intro t u _; simp [col]
  | more j ih ih' =>
    intro t u a
    have q := ih' (t+1) (u+1) (fun i hi => by
      have := a (i+1) (by omega)
      rwa [show t+(i+1)=t+1+i by omega, show u+(i+1)=u+1+i by omega] at this)
    have p := ih t u (fun i hi => a i (by omega))
    have p' := ih' t u (fun i hi => a i (by omega))
    rw [a j (by omega)] at p
    rw [a (j+1) (by omega)] at p'
    rw [col, col, cancel _ _ _ p, cancel _ _ _ p',
      show t+(j+2) = t+1+(j+1) by omega, show u+(j+2) = u+1+(j+1) by omega]
    exact peel _ _ _ _ _ q

/-- A lane reads half as many letters as its number. -/
theorem ln_local (d d' : Nat → Bool) (k t u : Nat) (a : ∀ i, i < (k+1)/2 → d (t+i) = d' (u+i)) :
    ln d k t = ln d' k u := by
  rcases Nat.mod_two_eq_zero_or_one k with z | z
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
    exact (ln_window d d' m t u (fun i hi => a i (by omega))).1
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    have := (ln_window d d' m t u (fun i hi => a i (by omega))).2
    rw [a m (by omega)] at this
    exact cancel _ _ _ this

/-- A binary sequence that computes its next letter from the last `m` letters and a clock is eventually periodic. -/
theorem of_windows (m P T : Nat) (d : Nat → Bool) (hP : 0 < P)
    (h : ∀ t u, T ≤ t → T ≤ u → t % P = u % P →
      (∀ i, i < m → d (t+i) = d (u+i)) → d (t+m) = d (u+m)) : EventuallyPeriodic d := by
  obtain ⟨a, b, hab, -, e⟩ := pigeonhole m
    (fun i => (List.range m).map (fun r => d (T+i*P+r))) (fun i => by simp)
  have cl (v : Nat) : (T+a*P+v) % P = (T+b*P+v) % P := by
    rw [show T+a*P+v = T+v+a*P by omega, show T+b*P+v = T+v+b*P by omega,
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have win : ∀ v i, i < m → d (T+a*P+v+i) = d (T+b*P+v+i) := by
    intro v
    induction v with
    | zero =>
      intro i hi
      have := congrArg (fun l => l[i]?) e
      simpa [hi] using this
    | succ v ih =>
      intro i hi
      by_cases l : i+1 < m
      · have := ih (i+1) l
        rwa [show T+a*P+v+(i+1) = T+a*P+(v+1)+i by omega,
          show T+b*P+v+(i+1) = T+b*P+(v+1)+i by omega] at this
      · have := h (T+a*P+v) (T+b*P+v) (by omega) (by omega) (cl v) ih
        rwa [show T+a*P+v+m = T+a*P+(v+1)+i by omega,
          show T+b*P+v+m = T+b*P+(v+1)+i by omega] at this
  refine ⟨T+a*P+m, (b-a)*P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have := h (T+a*P+(t-(T+a*P+m))) (T+b*P+(t-(T+a*P+m))) (by omega) (by omega) (cl _) (win _)
  have l : a*P ≤ b*P := Nat.mul_le_mul_right _ (by omega)
  rw [show T+a*P+(t-(T+a*P+m))+m = t by omega,
    show T+b*P+(t-(T+a*P+m))+m = t+(b-a)*P by rw [Nat.sub_mul]; omega] at this
  exact this.symm

theorem same_phase {f : Nat → Bool} {T P : Nat} (a : ∀ t, T ≤ t → f (t+P) = f t)
    {t u : Nat} (ht : T ≤ t) (hu : T ≤ u) (e : t % P = u % P) : f t = f u := by
  have up (i t : Nat) (ht : T ≤ t) : f (t+i*P) = f t := by
    induction i with
    | zero => simp
    | succ i ih => rw [show t+(i+1)*P = t+i*P+P by rw [Nat.succ_mul]; omega, a _ (by omega), ih]
  have dt := Nat.div_add_mod t P
  have du := Nat.div_add_mod u P
  rw [Nat.mul_comm] at dt du
  rcases Nat.le_total (t/P) (u/P) with l | l
  · have m : t/P*P ≤ u/P*P := Nat.mul_le_mul_right _ l
    rw [show u = t+(u/P-t/P)*P by rw [Nat.sub_mul]; omega, up _ _ ht]
  · have m : u/P*P ≤ t/P*P := Nat.mul_le_mul_right _ l
    rw [show t = u+(t/P-u/P)*P by rw [Nat.sub_mul]; omega, up _ _ hu]

/-- What a returning last cell asks of the lanes: after `p` lanes the pattern comes back `p` ticks later. -/
theorem closes (h : Growth n s) {p T : Nat} (a : ∀ t, T ≤ t → tip s (t+p) = tip s t) (t : Nat) (ht : T ≤ t) :
    ln (fun i => !(added n s i)) p t = true ∧
    ln (fun i => !(added n s i)) (p+1) t = !(added n s (t+p)) := by
  have r := lanes_eq h (t+p)
  rw [← lane_ln h, ← lane_ln h, ← r.1, ← r.2]
  unfold lane
  rw [show n+(t+p)+0 = n+t+p by omega, show n+(t+p)+1 = n+t+(p+1) by omega]
  exact ⟨(copy_col s _ t p (fun i l _ => a i (by omega))).symm,
    (copy_col s _ t p (fun i l _ => a i (by omega))).symm⟩

theorem mul_period {f : Nat → Bool} {T p : Nat} (a : ∀ t, T ≤ t → f (t+p) = f t) (i t : Nat) (ht : T ≤ t) :
    f (t+i*p) = f t := same_phase a (by omega) ht (by simp)

/-- Lanes that close belong to a periodic companion. -/
theorem periodic_of_closed {d : Nat → Bool} {p T : Nat} (hp : 0 < p)
    (c : ∀ t, T ≤ t → ln d (2*p+1) t = d (t+2*p)) : EventuallyPeriodic d := by
  refine of_windows (2*p) 1 T _ (by omega) (fun t u ht hu _ w => ?_)
  rw [← c t ht, ← c u hu]
  exact ln_local _ _ _ _ _ (fun i hi => w i (by omega))

/-- With a companion of period one or two no lane from the fifth on is black. -/
theorem two_open {d : Nat → Bool} {T : Nat} (b : ∀ t, T ≤ t → d (t+2) = d t) :
    ∀ k t, T ≤ t → ln d (k+5) t = false := by
  let c := fun t => xor (d (t+1)) (d t)
  have l2 (t : Nat) : ln d 2 t = false := by simp [ln]
  have l3 (t : Nat) : ln d 3 t = c t := by simp [ln, c]
  have cc (t : Nat) (ht : T ≤ t) : c (t+1) = c t := by
    simp only [c, show t+1+1 = t+2 by omega, b t ht]
    cases d t <;> cases d (t+1) <;> rfl
  have l4 (t : Nat) : ln d 4 t = c t := by rw [ln_step, l2, l2, l3]; simp
  intro k
  induction k using twoStep with
  | zero => intro t ht; rw [ln_step d 3, l3, l3, l4, cc t ht]; simp
  | one =>
    intro t ht
    rw [ln_step d 4, l4, l4, ln_step d 3, l3, l3, l4, cc t ht]; simp
  | more k ih ih' => intro t ht; rw [ln_step d (k+5), ih _ (by omega), ih t ht, ih' t ht]; rfl

/-- **Irregular additions are always heard.** If the last cell ever becomes periodic, the added cells already are. -/
theorem added_periodic (h : Growth n s) (per : EventuallyPeriodic (tip s)) :
    EventuallyPeriodic (added n s) := by
  obtain ⟨T, p, hp, a⟩ := per
  obtain ⟨T, P, hP, e⟩ := periodic_of_closed hp fun t ht => (closes h (mul_period a 2) t ht).2
  exact ⟨T, P, hP, fun t ht => by simpa using e t ht⟩

/-- **Additions of period one or two are never enough.** In particular the pyramid beside a wall, where every
    added cell is black, never gets a periodic last cell. -/
theorem never_of_two (h : Growth n s) {T : Nat} (b : ∀ t, T ≤ t → added n s (t+2) = added n s t) :
    ¬ EventuallyPeriodic (tip s) := by
  intro ⟨S, p, hp, a⟩
  have q := (closes h (mul_period a 5) (max S T) (by omega)).1
  rw [show 5*p = (5*p-5)+5 by omega, two_open (fun t ht => by rw [b t ht]) _ _ (by omega : T ≤ max S T)] at q
  exact absurd q (by decide)

/-- The same for a ring whose new cell is flipped by hand at the ticks where `k` is black. -/
theorem knocks_periodic (h : Growth n s) {k : Nat → Bool} (f : ∀ t, added n s t = xor (!(tip s t)) (k t))
    (per : EventuallyPeriodic (tip s)) : EventuallyPeriodic k := by
  obtain ⟨T, P, hP, a, b⟩ := common_period per (added_periodic h per)
  refine ⟨T, P, hP, fun t ht => ?_⟩
  have e := f (t+P)
  rw [b t ht, a t ht, f t] at e
  exact (cancel' _ _ _ e).symm

theorem col_congr (e : ∀ t, tip s t = tip s' t) (j t : Nat) : col s j t = col s' j t := by
  induction j using twoStep generalizing t with
  | zero => exact e t
  | one => rw [col, col, e]
  | more j ih ih' => rw [col, col, ih', ih', ih]

/-- In the pyramid beside a wall the last cell hears the whole start, its length included. -/
theorem pyramid_heard (h : Growth n s) (h' : Growth n' s') (b : ∀ t, added n s t = true)
    (b' : ∀ t, added n' s' t = true) (e : ∀ t, tip s t = tip s' t) :
    n = n' ∧ ∀ j, j < n → s 0 j = s' 0 j := by
  have white (k : Nat) : ∀ t, ln (fun _ => false) (k+1) t = false := by
    induction k using twoStep with
    | zero => intro t; rfl
    | one => intro t; rfl
    | more k ih ih' => intro t; rw [ln_step _ (k+1), ih, ih, ih']; rfl
  have no {n q : Nat} {s s' : History} (h : Growth n s) (h' : Growth (n+(q+1)) s')
      (b : ∀ t, added n s t = true) (e : ∀ t, tip s t = tip s' t) : False := by
    have r := (lanes_eq h' 0).1
    have g := lane_ln h (q+1) 0
    simp only [b, Bool.not_true] at g
    rw [white] at g
    unfold lane at r g
    rw [col_congr e, show n+0+(q+1) = n+(q+1)+0+0 by omega, r] at g
    exact absurd g (by decide)
  rcases Nat.lt_trichotomy n n' with l | l | l
  · obtain ⟨q, rfl⟩ : ∃ q, n' = n+(q+1) := ⟨n'-n-1, by omega⟩
    exact (no h h' b e).elim
  · subst l
    exact ⟨rfl, fun j hj => by rw [← col_eq h j 0 (by omega), ← col_eq h' j 0 (by omega), col_congr e]⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = n'+(q+1) := ⟨n-n'-1, by omega⟩
    exact (no h' h b' fun t => (e t).symm).elim

theorem west_word (h : West n s) : (fun i => !(added n s i)) = tip s := by
  funext i; rw [(west_iff.1 h).2]; simp

/-- Two rings of different sizes can only sound the same if the sound is eventually periodic. -/
theorem periodic_of_same_tip (h : West n s) (h' : West n' s')
    (e : ∀ t, tip s t = tip s' t) (l : n < n') : EventuallyPeriodic (tip s) := by
  obtain ⟨q, rfl⟩ : ∃ q, n' = n+q := ⟨n'-n, by omega⟩
  have a (t : Nat) : ln (tip s) q t = true ∧ ln (tip s) (q+1) t = tip s t := by
    have r := lanes_start h' t
    rw [← west_word h, ← lane_ln (west_iff.1 h).1, ← lane_ln (west_iff.1 h).1, ← r.1, west_word h, e t, ← r.2]
    unfold lane
    rw [col_congr e, col_congr e, show n+t+q = n+q+t+0 by omega, show n+t+(q+1) = n+q+t+1 by omega]
    exact ⟨rfl, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one q with z | z
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2*m := ⟨q/2, by omega⟩
    refine of_windows m 1 0 _ (by omega) (fun t u _ _ _ w => ?_)
    have := (ln_window _ _ m t u w).2
    have w0 := w 0 (by omega)
    simp only [Nat.add_zero] at w0
    rw [(a t).2, (a u).2, w0] at this
    exact cancel' _ _ _ this
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2*m+1 := ⟨q/2, by omega⟩
    refine of_windows m 1 0 _ (by omega) (fun t u _ _ _ w => ?_)
    have := (ln_window _ _ m t u w).2
    rw [(a t).1, (a u).1] at this
    exact cancel' _ _ _ this

theorem later (h : West n s) (T : Nat) : West (n+T) (fun t => s (T+t)) where
  pos := by have := h.pos; omega
  seam t := by rw [show n+T+t = n+(T+t) by omega]; exact h.seam _
  step t j hj := h.step (T+t) j (by omega)
  feed t := by rw [show n+T+t = n+(T+t) by omega]; exact h.feed _

/-- **Hearing the ring is the same as never repeating.** No start has an eventually periodic last cell exactly when
    the future of the last cell always determines the whole ring, its length included. -/
theorem hearing_iff :
    (∀ (n : Nat) (s : History), West n s → ¬ EventuallyPeriodic (tip s)) ↔
    (∀ (n n' : Nat) (s s' : History), West n s → West n' s' →
      (∀ t, tip s t = tip s' t) → n = n' ∧ ∀ j, j < n → s 0 j = s' 0 j) := by
  constructor
  · intro a n n' s s' h h' e
    rcases Nat.lt_trichotomy n n' with l | l | l
    · exact absurd (periodic_of_same_tip h h' e l) (a n s h)
    · subst l
      refine ⟨rfl, fun j hj => ?_⟩
      rw [← col_ok h j 0 (by omega), ← col_ok h' j 0 (by omega), col_congr e]
    · exact absurd (periodic_of_same_tip h' h (fun t => (e t).symm) l) (a n' s' h')
  · intro a n s h ⟨T, p, hp, per⟩
    have := (a _ _ _ _ (later h T) (later h (T+p)) (fun t => by
      show tip s (T+t) = tip s (T+p+t)
      rw [show T+p+t = T+t+p by omega, per _ (by omega)])).1
    omega

/-- **One column decides all of them.** A cell at a fixed distance from the right end is eventually periodic
    exactly when the last cell is. -/
theorem column_iff_tip (h : Growth n s) (j : Nat) :
    EventuallyPeriodic (fun t => s t j) ↔ EventuallyPeriodic (tip s) := by
  constructor
  · intro ⟨T, P, hP, a⟩
    have a' : ∀ t, T+j ≤ t → col s j (t+P) = col s j t := by
      intro t ht
      rw [col_eq h j _ (by omega), col_eq h j _ (by omega)]
      exact a t (by omega)
    refine of_windows j P (T+j) _ hP (fun t u ht hu c w => ?_)
    have := col_window s s j t u w
    rw [same_phase (f := col s j) a' ht hu c] at this
    exact cancel' _ _ _ this
  · intro ⟨T, P, hP, a⟩
    refine ⟨T+j, P, hP, fun t ht => ?_⟩
    show s (t+P) j = s t j
    rw [← col_eq h j _ (by omega), ← col_eq h j _ (by omega)]
    exact copy_col s j t P (fun i l _ => a i (by omega))

/-- **When an added cell is heard.** Same start, same additions before tick `t`, different at `t`: the last cells agree
    through tick `n+2t` and differ at the next. -/
theorem first_heard (h : Growth n s) (h' : Growth n s') (x : ∀ j, j < n → s 0 j = s' 0 j) (t : Nat)
    (a : ∀ i, i < t → added n s i = added n s' i) (b : added n s t ≠ added n s' t) :
    (∀ i, i ≤ n+2*t → tip s i = tip s' i) ∧ tip s (n+2*t+1) ≠ tip s' (n+2*t+1) := by
  have comp (u : Nat) (c : ∀ i, i < n+2*u+1 → tip s i = tip s' i) :
      xor (!(added n s u)) (tip s (n+2*u+1)) = xor (!(added n s' u)) (tip s' (n+2*u+1)) := by
    have q := col_window s s' (n+u+1) u u (fun i hi => c _ (by omega))
    have e := (lanes_eq h u).2
    have e' := (lanes_eq h' u).2
    unfold lane at e e'
    rw [e, e', show u+(n+u+1) = n+2*u+1 by omega] at q
    exact q
  have agree : ∀ i, i ≤ n+2*t → tip s i = tip s' i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases l : i < n
      · have q := col_window s s' i 0 0 (fun r hr => by simpa using ih r hr (by omega))
        rw [col_eq h i 0 (by omega), col_eq h' i 0 (by omega), x i l] at q
        simpa using cancel' _ _ _ q
      · rcases Nat.mod_two_eq_zero_or_one (i-n) with z | z
        · obtain ⟨u, rfl⟩ : ∃ u, i = n+2*u := ⟨(i-n)/2, by omega⟩
          have q := col_window s s' (n+u) u u (fun r hr => ih _ (by omega) (by omega))
          have e := (lanes_eq h u).1
          have e' := (lanes_eq h' u).1
          unfold lane at e e'
          rw [Nat.add_zero] at e e'
          rw [e, e', show u+(n+u) = n+2*u by omega] at q
          exact cancel' _ _ _ q
        · obtain ⟨u, rfl⟩ : ∃ u, i = n+2*u+1 := ⟨(i-n)/2, by omega⟩
          have q := comp u (fun r hr => ih r (by omega) (by omega))
          rw [a u (by omega)] at q
          exact cancel' _ _ _ q
  refine ⟨agree, fun e => b ?_⟩
  have q := comp t (fun r hr => agree r (by omega))
  rw [e] at q
  simpa using cancel _ _ _ q

theorem row_back (h : West n s) (h' : West n s') (t : Nat)
    (e : ∀ j, j ≤ n+t → s (t+1) j = s' (t+1) j) : ∀ j, j ≤ n+t → s t j = s' t j := by
  have z : s t 0 = s' t 0 := by
    have := e (n+t) (by omega)
    rw [h.feed, h'.feed] at this
    simpa using this
  intro j
  induction j using twoStep with
  | zero => exact fun _ => z
  | one =>
    intro hj
    have := e 0 (by omega)
    rw [h.step t 0 (by omega), h'.step t 0 (by omega)] at this
    simpa [rule] using this
  | more j ih ih' =>
    intro hj
    have := e (j+1) (by omega)
    rw [h.step t (j+1) (by omega), h'.step t (j+1) (by omega)] at this
    simp only [rule, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false, Nat.add_sub_cancel] at this
    rw [ih (by omega), ih' (by omega)] at this
    exact cancel _ _ _ this

/-- **Few starts can settle.** Among starts of one length whose last cell has period `p` from tick `T` on, the
    `p/2` letters from `T` determine the start. So at most `2^(p/2)` of the `2^n` starts share the period `p`. -/
theorem late_window (h : West n s) (h' : West n s') {p T : Nat} (hp : 2 ≤ p)
    (a : ∀ t, T ≤ t → tip s (t+p) = tip s t) (a' : ∀ t, T ≤ t → tip s' (t+p) = tip s' t)
    (w : ∀ i, i < p/2 → tip s (T+i) = tip s' (T+i)) : ∀ j, j < n → s 0 j = s' 0 j := by
  have sq {s : History} (h : West n s) (a : ∀ t, T ≤ t → tip s (t+p) = tip s t) (t : Nat)
      (ht : T ≤ t) : ln (tip s) p t = true ∧ ln (tip s) (p+1) t = tip s t := by
    have r := closes (west_iff.1 h).1 a t ht
    have e := congrFun (west_word h) (t+p)
    rw [west_word h, e, a t ht] at r
    exact r
  have next (v : Nat) (w : ∀ i, i < p/2 → tip s (T+v+i) = tip s' (T+v+i)) :
      tip s (T+v+p/2) = tip s' (T+v+p/2) := by
    have q := (ln_window (tip s) (tip s') (p/2) _ _ w).2
    have r := sq h a (T+v) (by omega)
    have r' := sq h' a' (T+v) (by omega)
    rcases Nat.mod_two_eq_zero_or_one p with z | z
    · rw [show 2*(p/2)+1 = p+1 by omega, r.2, r'.2] at q
      have w0 := w 0 (by omega)
      simp only [Nat.add_zero] at w0
      rw [w0] at q
      exact cancel' _ _ _ q
    · rw [show 2*(p/2)+1 = p by omega, r.1, r'.1] at q
      exact cancel' _ _ _ q
  have all : ∀ v i, i < p/2 → tip s (T+v+i) = tip s' (T+v+i) := by
    intro v
    induction v with
    | zero => exact w
    | succ v ih =>
      intro i hi
      by_cases l : i+1 < p/2
      · have := ih (i+1) l
        rwa [show T+v+(i+1) = T+(v+1)+i by omega] at this
      · have := next v ih
        rwa [show T+v+p/2 = T+(v+1)+i by omega] at this
  have late (v : Nat) : tip s (T+v) = tip s' (T+v) := by simpa using all v 0 (by omega)
  have back : ∀ i, i ≤ T → ∀ j, j ≤ n+(T-i) → s (T-i) j = s' (T-i) j := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      rw [Nat.sub_zero] at hj ⊢
      rw [← col_ok h j T hj, ← col_ok h' j T hj]
      have q := col_window s s' j T T (fun i _ => late i)
      rw [late j] at q
      exact cancel _ _ _ q
    | succ i ih =>
      intro hi j hj
      refine row_back h h' (T-(i+1)) (fun j hj => ?_) j hj
      rw [show T-(i+1)+1 = T-i by omega]
      exact ih (by omega) j (by omega)
  intro j hj
  simpa using back T (by omega) j (by omega)

end Ruliology.CellularAutomata.Rule30Hearing
