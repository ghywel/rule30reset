import Ruliology.CellularAutomata.Rule30RelaxedWindows

/-!
A prescribed phase can be tested from the *future* of a white divider's
source. The geometric part uses only the recurrence, a white right endpoint
and one black cell in the interval. Wheel indices a and b denote dividers,
not their sources. The chosen tick is u itself.
-/

namespace PhaseTwo.Opposition
open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals Rule30RootedWhiteReturns Rule30RelaxedWindows

variable {d : Nat → Column} {a b u : Nat}

/-- Read the row backwards from the closing divider. -/
def P (d : Nat → Column) (b k u : Nat) : Bool := d (b-k) u

private theorem back (hd : Recurrence d) (k u : Nat) (room : k+2 ≤ b) :
    P d b (k+2) u = xor (P d b k (u+1)) (P d b (k+1) u || P d b k u) := by
  have eq := hd.2.2 (b-(k+2)) u
  rw [show b-(k+2)+2=b-k by omega, show b-(k+2)+1=b-(k+1) by omega] at eq
  unfold P
  rw [eq]
  cases d (b-(k+2)) u <;> cases (d (b-(k+1)) u || d (b-k) u) <;> rfl

private theorem two (hd : Recurrence d) (wb : White d b) (u : Nat) (room : 2 ≤ b) :
    P d b 2 u = P d b 1 u := by
  rw [back hd 0 u room]
  simp [P,wb _]

/-- A sufficiently long constant stretch of the source yields white at
depth k back from the divider. The first two cells are copies of the source. -/
theorem blank (hd : Recurrence d) (wb : White d b) (k u : Nat) (hk : 3 ≤ k)
    (room : k ≤ b) (flat : ∀ j, 2*j < k → P d b 1 (u+j) = P d b 1 u) :
    P d b k u = false := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => omega
    | 3 =>
      rw [back hd 1 u room, two hd wb u (by omega), flat 1 (by omega)]
      cases P d b 1 u <;> rfl
    | 4 =>
      rw [back hd 2 u room, two hd wb u (by omega), two hd wb (u+1) (by omega),
          flat 1 (by omega), ih 3 (by omega) u (by omega) (by omega)
            (fun j hj => flat j (by omega))]
      cases P d b 1 u <;> rfl
    | k+5 =>
      rw [back hd (k+3) u room, ih (k+4) (by omega) u (by omega) (by omega)
            (fun j hj => flat j (by omega)),
          ih (k+3) (by omega) u (by omega) (by omega)
            (fun j hj => flat j (by omega)),
          ih (k+3) (by omega) (u+1) (by omega) (by omega) (by
            intro j hj
            rw [show u+1+j=u+(j+1) by omega,flat (j+1) (by omega),flat 1 (by omega)])]
      rfl

/-- Exactly r copies of a bit, starting at u, followed by the opposite bit. -/
def Block (s : Column) (u r : Nat) : Prop :=
  0 < r ∧ (∀ j, j < r → s (u+j) = s u) ∧ s (u+r) ≠ s u

private theorem shift {s : Column} {r : Nat} (h : Block s u (r+2)) :
    Block s (u+1) (r+1) := by
  refine ⟨by omega,?_,?_⟩
  · intro j hj
    rw [show u+1+j=u+(j+1) by omega,h.2.1 (j+1) (by omega),h.2.1 1 (by omega)]
  · rw [show u+1+(r+1)=u+(r+2) by omega,h.2.1 1 (by omega)]
    exact h.2.2

/-- The two bits following the white stretch, read towards the left. -/
theorem boundary (hd : Recurrence d) (wb : White d b) (r : Nat)
    (h : Block (P d b 1) u r) (room : 2*r+2 ≤ b) :
    P d b (2*r+1) u = true ∧
    P d b (2*r+2) u = decide (P d b 1 u = decide (r%2=1)) := by
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl 0 h.1)
  | succ r =>
    induction r generalizing u with
    | zero =>
      have ne := h.2.2
      change P d b 3 u = true ∧ P d b 4 u = _
      rw [back hd 2 u room,back hd 1 u (by omega),two hd wb u (by omega),
          two hd wb (u+1) (by omega)]
      revert ne
      cases P d b 1 u <;> cases P d b 1 (u+1) <;> decide
    | succ r ih =>
      obtain ⟨first,second⟩ := ih (shift h) (by omega)
      have flat := h.2.1
      have x := blank hd wb (2*(r+1)+1) u (by omega) (by omega)
        (fun j hj => flat j (by omega))
      have y := blank hd wb (2*(r+1)+2) u (by omega) (by omega)
        (fun j hj => flat j (by omega))
      rw [show 2*(r+2)+2=2*(r+1)+2+2 by omega,show 2*(r+2)+1=2*(r+1)+1+2 by omega,
          back hd (2*(r+1)+2) u (by omega),back hd (2*(r+1)+1) u (by omega),
          x,y,first,second,flat 1 (by omega)]
      have turn : decide ((r+2)%2=1) = !decide ((r+1)%2=1) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      rw [turn]
      cases P d b 1 u <;> cases decide ((r+1)%2=1) <;> decide

private theorem least_change (s : Column) (u j : Nat)
    (h : ∃ i, i ≤ j ∧ s (u+i) ≠ s u) : ∃ r, r ≤ j ∧ Block s u r := by
  induction j with
  | zero =>
    obtain ⟨i,hi,ne⟩ := h
    rw [show i=0 by omega] at ne
    exact False.elim (ne rfl)
  | succ j ih =>
    by_cases early : ∃ i, i ≤ j ∧ s (u+i) ≠ s u
    · obtain ⟨r,hr,H⟩ := ih early
      exact ⟨r,by omega,H⟩
    obtain ⟨i,hi,ne⟩ := h
    have late : j < i := Nat.lt_of_not_ge (fun z => early ⟨i,z,ne⟩)
    refine ⟨i,hi,by omega,?_,ne⟩
    intro k hk
    exact Classical.byContradiction (fun z => early ⟨k,by omega,z⟩)

/-- One black wheel at a+2 leaves room for both bits of the boundary.
No clock, primitivity or doubling assumption is needed. -/
theorem bounded (hd : Recurrence d) (wb : White d b) (gap : a+5 ≤ b)
    (black : d (a+2) u = true) :
    ∃ r, 2*r+3 ≤ b-a ∧ Block (P d b 1) u r := by
  let k := b-(a+2)
  have change : ∃ j, 2*j < k ∧ P d b 1 (u+j) ≠ P d b 1 u := by
    apply Classical.byContradiction
    intro no
    have eq := blank hd wb k u (by unfold k; omega) (by unfold k; omega)
      (fun j hj => Classical.byContradiction fun z => no ⟨j,hj,z⟩)
    unfold P at eq
    rw [show b-k=a+2 by unfold k; omega,black] at eq
    contradiction
  obtain ⟨j,hj,ne⟩ := change
  obtain ⟨r,hr,H⟩ := least_change _ _ _ ⟨j,Nat.le_refl _,ne⟩
  unfold k at hj
  exact ⟨r,by omega,H⟩

/-- Wrong parity forces a concrete singleton, with its position fixed. -/
theorem wrong (hd : Recurrence d) (wb : White d b) {r : Nat}
    (h : Block (P d b 1) u r) (room : a+2*r+2 ≤ b)
    (ne : P d b 1 u ≠ decide (r%2=1)) :
    ∃ j, a ≤ j ∧ j+2 ≤ b ∧ j+2*r+2 = b ∧
      d j u = false ∧ d (j+1) u = true ∧ d (j+2) u = false := by
  obtain ⟨first,second⟩ := boundary hd wb r h (by omega)
  rw [decide_eq_false ne] at second
  have last : P d b (2*r) u = false := by
    by_cases h1 : r = 1
    · subst r
      rw [two hd wb u (by omega)]
      exact Bool.eq_false_iff.mpr ne
    have := h.1
    exact blank hd wb _ _ (by omega) (by omega) fun j hj => h.2.1 j (by omega)
  refine ⟨b-(2*r+2),by omega,by omega,by omega,second,?_,?_⟩
  · rw [show b-(2*r+2)+1=b-(2*r+1) by omega]
    exact first
  · rw [show b-(2*r+2)+2=b-2*r by omega]
    exact last

/-- A singleton anywhere in the closed interval. -/
def Single (d : Nat → Column) (a b u : Nat) : Prop :=
  ∃ j, a ≤ j ∧ j+2 ≤ b ∧ d j u = false ∧ d (j+1) u = true ∧ d (j+2) u = false

theorem Single.catch (h : Single d a b u) : Catch d a b u := by
  obtain ⟨j,ha,hb,h0,h1,h2⟩ := h
  refine ⟨j,1,ha,hb,by decide,h0,?_,h2⟩
  intro i hi
  rwa [show i=0 by omega]

theorem parity (hd : Recurrence d) (wb : White d b) {r : Nat}
    (h : Block (P d b 1) u r) (room : a+2*r+2 ≤ b) (miss : ¬ Single d a b u) :
    P d b 1 u = decide (r%2=1) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,ha,hb,_,bits⟩ := wrong hd wb h room ne
  exact miss ⟨j,ha,hb,bits⟩

/-- Adjacent singleton-free rows must start at a 1 followed by an
even positive number of 0s in the closing source. -/
theorem adjacent (hd : Recurrence d) (wb : White d b) (gap : a+5 ≤ b)
    (black : ∀ t, d (a+2) t = true)
    (m0 : ¬ Single d a b u) (m1 : ¬ Single d a b (u+1)) :
    P d b 1 u = true ∧ P d b 1 (u+1) = false ∧
      ∃ r, 2*r+3 ≤ b-a ∧ r%2 = 0 ∧ Block (P d b 1) (u+1) r := by
  obtain ⟨r,hr,h⟩ := bounded hd wb gap (black u)
  have p := parity hd wb h (by omega) m0
  have one : r = 1 := by
    match r with
    | 0 => exact False.elim (Nat.lt_irrefl _ h.1)
    | 1 => rfl
    | r+2 =>
      have q := parity hd wb (shift h) (by omega) m1
      rw [h.2.1 1 (by omega),p] at q
      have := Bool.eq_iff_iff.mp q
      simp at this
      omega
  subst r
  have hi : P d b 1 u = true := p
  have lo : P d b 1 (u+1) = false := Bool.eq_false_iff.mpr (hi ▸ h.2.2)
  obtain ⟨k,hk,H⟩ := bounded hd wb gap (black (u+1))
  have q := parity hd wb H (by omega) m1
  rw [lo] at q
  have := Bool.eq_iff_iff.mp q
  simp at this
  exact ⟨hi,lo,k,hk,by omega,H⟩

/-- Every three successive phases include a singleton in the *first*
closed interval, even when the source need not double. -/
theorem three_phases (hd : Recurrence d) (wb : White d b) (gap : a+5 ≤ b)
    (black : ∀ t, d (a+2) t = true) (u : Nat) :
    Single d a b u ∨ Single d a b (u+1) ∨ Single d a b (u+2) := by
  by_cases m0 : Single d a b u
  · exact Or.inl m0
  by_cases m1 : Single d a b (u+1)
  · exact Or.inr (Or.inl m1)
  refine Or.inr (Or.inr ?_)
  apply Classical.byContradiction
  intro m2
  have lo := (adjacent hd wb gap black m0 m1).2.1
  have hi := (adjacent hd wb gap black m1 m2).1
  rw [lo] at hi
  contradiction

/-- Two adjacent rows free of singletons across the two intervals force
a rise at the middle divider. On the next two ticks the child stays black.
Both intervals have a singleton one tick after the pair. -/
theorem two_intervals (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (m0 : ¬ Single d a c u) (m1 : ¬ Single d a c (u+1)) :
    P d b 1 u = true ∧ d (b+1) u = false ∧
    (∀ k, k < 3 → d (b+1) (u+1+k) = true) ∧
    d (b+3) u = true ∧ d (b+3) (u+1) = true ∧ d (b+4) (u+1) = false ∧
    Single d a b (u+2) ∧ Single d b c (u+2) := by
  have left {s} (h : ¬ Single d a c s) : ¬ Single d a b s := by
    rintro ⟨j,hj,hb,bits⟩
    exact h ⟨j,hj,by omega,bits⟩
  have right {s} (h : ¬ Single d a c s) : ¬ Single d b c s := by
    rintro ⟨j,hj,hc,bits⟩
    exact h ⟨j,by omega,hc,bits⟩
  obtain ⟨hi,lo,r,_,even,H⟩ := adjacent hd wb ab ba (left m0) (left m1)
  have extra : P d b 1 (u+2) = false :=
    (H.2.1 1 (by have := H.1; omega)).trans lo
  have step (t : Nat) : d (b+1) (t+1) = xor (P d b 1 t) (d (b+1) t) := by
    have eq := hd.2.2 (b-1) t
    rw [show b-1+2=b+1 by omega,show b-1+1=b by omega,wb t,Bool.false_or] at eq
    exact eq
  have delay : d (b+3) (u+1) = !d (b+1) u := by
    rw [hd.2.2 (b+1),bb]
    cases d (b+1) u <;> rfl
  have low : d (b+1) u = false := by
    cases h : d (b+1) u with
    | false => rfl
    | true =>
      apply False.elim
      exact right m1 ⟨b+1,by omega,by omega,by rw [step,hi,h]; rfl,bb _,by rw [delay,h]; rfl⟩
  have head : d (b+3) u = true := by
    cases h : d (b+3) u with
    | true => rfl
    | false => exact False.elim (right m0 ⟨b+1,by omega,by omega,low,bb _,h⟩)
  have rise : d (b+1) (u+1) = true := by rw [step,hi,low]; rfl
  have hold : d (b+1) (u+2) = true := by rw [step (u+1),lo,rise]; rfl
  refine ⟨hi,low,?_,head,by rw [delay,low]; rfl,?_,?_,?_⟩
  · intro k hk
    match k with
    | 0 => exact rise
    | 1 => exact hold
    | 2 => rw [show u+1+2=u+2+1 by omega,step (u+2),extra,hold]; rfl
  · rw [hd.2.2 (b+2),bb,head]; rfl
  · exact ((three_phases hd wb ab ba u).resolve_left (left m0)).resolve_left (left m1)
  · exact ((three_phases hd wc bc bb u).resolve_left (right m0)).resolve_left (right m1)

/-- At a non-initial pair the preceding phase already had a forced 010
three places before the middle divider. -/
theorem before_pair (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (m0 : ¬ Single d a c (u+1)) (m1 : ¬ Single d a c (u+2)) :
    P d b 1 u = false ∧ P d b 4 u = false ∧ P d b 3 u = true ∧ P d b 2 u = false := by
  obtain ⟨hi,low,_,head,_⟩ := two_intervals hd wb wc ab bc ba bb m0 m1
  rw [hd.2.2 (b+1),bb,Bool.true_or] at head
  have pre : d (b+1) u = false := by
    revert head
    cases d (b+1) u <;> decide
  have step := hd.2.2 (b-1) u
  rw [show b-1+2=b+1 by omega,show b-1+1=b by omega,wb u,pre,low] at step
  have lo : P d b 1 u = false := by simpa [P] using step.symm
  rw [back hd 2 u (by omega),back hd 1 u (by omega),
      two hd wb (u+1) (by omega),two hd wb u (by omega),lo,hi]
  decide

/-- Every nonempty internal white run at the start of a singleton-free
pair has length exactly two. A single white between black runs creates
010 just inside the second run, and three whites create 010 in the gap. -/
theorem white_gap (hd : Recurrence d) (wa : d a u = false) (wb : d b u = false)
    (m0 : ¬ Single d a b u) (m1 : ¬ Single d a b (u+1))
    (i n : Nat) (ha : a ≤ i) (hb : i+n+1 ≤ b) (pos : 0 < n)
    (left : d i u = true) (right : d (i+n+1) u = true)
    (gap : ∀ k, k < n → d (i+1+k) u = false) : n = 2 := by
  have one : d (i+1) u = false := gap 0 pos
  by_cases hn : n = 1
  · subst n
    change d (i+2) u = true at right
    have room : i+3 ≤ b := by
      by_cases e : b=i+2
      · subst b
        rw [wb] at right
        contradiction
      omega
    have more : d (i+3) u = true := by
      cases h : d (i+3) u with
      | true => rfl
      | false => exact False.elim (m0 ⟨i+1,by omega,room,one,right,h⟩)
    have room' : i+4 ≤ b := by
      by_cases e : b=i+3
      · subst b
        rw [wb] at more
        contradiction
      omega
    exact False.elim (m1 ⟨i+2,by omega,room',by rw [hd.2.2 i,left,right]; simp,
      by rw [hd.2.2 (i+1),one,right]; rfl,
      by rw [hd.2.2 (i+2),right,more]; rfl⟩)
  by_cases long : 3 ≤ n
  · have two' : d (i+2) u = false := gap 1 (by omega)
    have three : d (i+3) u = false := gap 2 (by omega)
    have room : a+1 ≤ i := by
      by_cases e : a=i
      · subst a
        rw [wa] at left
        contradiction
      omega
    have more : d (i-1) u = true := by
      cases h : d (i-1) u with
      | true => rfl
      | false =>
        refine False.elim (m0 ⟨i-1,by omega,by omega,h,?_,?_⟩)
        · rwa [show i-1+1=i by omega]
        · rwa [show i-1+2=i+1 by omega]
    have zero := hd.2.2 (i-1) u
    rw [show i-1+2=i+1 by omega,show i-1+1=i by omega,more,left] at zero
    exact False.elim (m1 ⟨i+1,by omega,by omega,zero,
      by rw [hd.2.2 i,left,one,two']; rfl,
      by rw [hd.2.2 (i+1),one,two',three]; rfl⟩)
  omega

/-- The gap and black latch used above hold at *every* pair of
distinct white dividers in a rooted recurrent strip. -/
theorem geometry (hd : Recurrence d) (edge : d 0 0 = true) (clocks : PrefixClocks d)
    (wa : White d a) (wb : White d b) (lt : a < b) :
    a+5 ≤ b ∧ ∀ t, d (a+2) t = true := by
  have moves (i : Nat) (w : White d i) (v : Bool) : ¬ ∀ t, d (i+1) t = v := by
    induction i generalizing v with
    | zero =>
      have e := w 0
      rw [edge] at e
      contradiction
    | succ i ih =>
      intro constant
      apply ih _ false w
      intro t
      have e := hd.2.2 i t
      rw [constant,constant,w t] at e
      revert e
      cases v <;> cases d i t <;> decide
  have black : ∀ t, d (a+2) t = true := by
    obtain ⟨s,hs⟩ := Classical.not_forall.mp (moves a wa false)
    have hi : d (a+1) s = true := by
      revert hs
      cases d (a+1) s <;> decide
    have stays (n : Nat) : d (a+2) (s+1+n) = true := by
      induction n with
      | zero => rw [Nat.add_zero,hd.2.2,wa _,hi]; rfl
      | succ n ih => rw [← Nat.add_assoc,hd.2.2,wa _,ih]; simp
    obtain ⟨p,hp,period⟩ := clocks (a+2)
    intro t
    have le : s+1 ≤ (s+1)*p := by simpa using Nat.mul_le_mul_left (s+1) hp
    have eq := stays (t+(s+1)*p-(s+1))
    rw [show s+1+(t+(s+1)*p-(s+1))=t+(s+1)*p by omega,
        period_mul (period (a+2) (by omega)) _ t (by omega)] at eq
    exact eq
  have varies (v : Bool) : ¬ ∀ t, d (a+3) t = v := by
    intro fixed
    apply moves a wa (!v)
    intro t
    have e := hd.2.2 (a+1) t
    rw [fixed,black,Bool.true_or] at e
    revert e
    cases v <;> cases d (a+1) t <;> decide
  refine ⟨?_,black⟩
  apply Classical.byContradiction
  intro close
  have : b=a+1 ∨ b=a+2 ∨ b=a+3 ∨ b=a+4 := by omega
  rcases this with h | h | h | h <;> subst b
  · exact moves a wa false wb
  · exact absurd ((wb 0).symm.trans (black 0)) (by decide)
  · exact varies false wb
  · apply varies true
    intro t
    have e := hd.2.2 (a+2) t
    rw [wb _,wb _,black] at e
    revert e
    cases d (a+3) t <;> decide

theorem recurrent_three (hd : Recurrence d) (edge : d 0 0 = true) (clocks : PrefixClocks d)
    (wa : White d a) (wb : White d b) (lt : a < b) (u : Nat) :
    Single d a b u ∨ Single d a b (u+1) ∨ Single d a b (u+2) := by
  obtain ⟨room,black⟩ := geometry hd edge clocks wa wb lt
  exact three_phases hd wb room black u

/-! ## Counting phases

Charge +1 to a miss and −1 to a catch. A marked pair is a pair of
consecutive misses. A pair is 'early' if there is another miss three
ticks after it begins. The physical proof below excludes a miss two ticks
before an early pair. These local constraints bound the charge by three.
-/

private def Early (m : Nat → Prop) (t : Nat) := m t ∧ m (t+1) ∧ m (t+3)

private def Balance (m : Nat → Prop) (t : Nat) : Nat → Prop
  | 0 => True
  | 1 => ¬ Early m t
  | 2 => (¬ Early m (t+1)) ∧
      (m t → ¬ m (t+1) ∧ ¬ m (t+2) ∧ ¬ Early m (t+3))
  | 3 => ¬ m t ∧ ¬ m (t+1) ∧ ¬ Early m (t+2)
  | _ => False

private theorem next_balance (m : Nat → Prop)
    (triple : ∀ t, m t → m (t+1) → ¬ m (t+2))
    (spaced : ∀ t, m t → m (t+1) → m (t+4) → ¬ m (t+5))
    (before : ∀ t, m t → ¬ Early m (t+2))
    (t q : Nat) (h : Balance m t q) :
    (m t → Balance m (t+1) (q+1)) ∧ (¬ m t → Balance m (t+1) (q-1)) := by
  match q with
  | 0 => exact ⟨fun x y => triple t x y.1 y.2.1, fun _ => trivial⟩
  | 1 =>
    refine ⟨fun x => ⟨before t x, fun y => ⟨triple t x y,?_,?_⟩⟩,fun _ => trivial⟩
    · exact fun z => h ⟨x,y,z⟩
    · exact fun z => spaced t x y z.1 z.2.1
  | 2 => exact ⟨h.2,fun _ => h.1⟩
  | 3 => exact ⟨fun x => False.elim (h.1 x),fun _ =>
      ⟨h.2.2,fun y => False.elim (h.2.1 y)⟩⟩
  | _+4 => exact False.elim h

/-- Count phases with the specified property on [u,u+n). -/
noncomputable def count (m : Nat → Prop) (u : Nat) : Nat → Nat := by
  classical
  exact Nat.rec 0 (fun i q => q + if m (u+i) then 1 else 0)

private theorem count_step (m : Nat → Prop) (u n : Nat) [Decidable (m (u+n))] :
    count m u (n+1) = count m u n + if m (u+n) then 1 else 0 := by
  unfold count
  simp only
  split <;> simp_all

private theorem charge (m : Nat → Prop)
    (triple : ∀ t, m t → m (t+1) → ¬ m (t+2))
    (spaced : ∀ t, m t → m (t+1) → m (t+4) → ¬ m (t+5))
    (before : ∀ t, m t → ¬ Early m (t+2))
    (u n : Nat) : 2*count m u n ≤ n+3 := by
  classical
  have aux : ∃ q, Balance m (u+n) q ∧ 2*count m u n ≤ n+q := by
    induction n with
    | zero => exact ⟨0,trivial,Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨q,h,bound⟩ := ih
      obtain ⟨yes,no⟩ := next_balance m triple spaced before (u+n) q h
      rw [count_step]
      split
      · rename_i y
        exact ⟨q+1,yes y,by omega⟩
      · rename_i z
        exact ⟨q-1,no z,by omega⟩
  obtain ⟨q,h,bound⟩ := aux
  match q with
  | 0 | 1 | 2 | 3 => omega
  | _+4 => exact False.elim h

/-- A temporal 101 on the closing source makes a spatial 011110. -/
theorem four (hd : Recurrence d) (wb : White d b) (gap : a+5 ≤ b)
    (h0 : P d b 1 u = true) (h1 : P d b 1 (u+1) = false) (h2 : P d b 1 (u+2) = true) :
    Catch d a b u := by
  have p3 : P d b 3 u = true := by
    rw [back hd 1 u (by omega),two hd wb u (by omega),h0,h1]; rfl
  have p4 : P d b 4 u = true := by
    rw [back hd 2 u (by omega),two hd wb u (by omega),two hd wb (u+1) (by omega),
        h0,h1,p3]; rfl
  have p5 : P d b 5 u = false := by
    rw [back hd 3 u (by omega),p3,p4,back hd 1 (u+1) (by omega),
        two hd wb (u+1) (by omega),h1,h2]; rfl
  refine ⟨b-5,4,by omega,by omega,by decide,p5,?_,?_⟩
  · intro i hi
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with e | e | e | e
    · rw [show b-5+1+i=b-4 by omega]
      exact p4
    · rw [show b-5+1+i=b-3 by omega]
      exact p3
    · rw [show b-5+1+i=b-2 by omega]
      exact (two hd wb u (by omega)).trans h0
    · rw [show b-5+1+i=b-1 by omega]
      exact h0
  · rw [show b-5+1+4=b by omega]
    exact wb u

private theorem inside {c : Nat} (bc : b ≤ c)
    (s : Single d a b u) : Catch d a c u := by
  obtain ⟨i,hi,hj,bits⟩ := s
  exact Single.catch ⟨i,hi,by omega,bits⟩

private theorem driver_step (hd : Recurrence d) (wb : White d b) (pos : 0 < b)
    (t : Nat) : d (b+1) (t+1) = xor (P d b 1 t) (d (b+1) t) := by
  have eq := hd.2.2 (b-1) t
  rw [show b-1+2=b+1 by omega,show b-1+1=b by omega,wb t,Bool.false_or] at eq
  exact eq

/-- If adjacent phases u+2 and u+3 miss across both intervals, then
either phase u has 011110 ending at b or phase u+5 has 010 at b+3. -/
theorem either_side (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (m0 : ¬ Single d a c (u+2)) (m1 : ¬ Single d a c (u+3)) :
    Catch d a b u ∨ Single d b c (u+5) := by
  obtain ⟨on,zero,high,x3,y3,y4,_⟩ := two_intervals hd wb wc ab bc ba bb m0 m1
  have off := (before_pair hd wb wc ab bc ba bb m0 m1).1
  cases h : P d b 1 u with
  | true => exact Or.inl (four hd wb ab h off on)
  | false =>
    have low1 : d (b+1) (u+1) = false := by
      rw [driver_step hd wb (by omega) (u+1),off,Bool.false_xor] at zero
      exact zero
    have low : d (b+1) u = false := by
      rw [driver_step hd wb (by omega) u,h,Bool.false_xor] at low1
      exact low1
    have prev : d (b+3) (u+1) = true := by rw [hd.2.2 (b+1),bb,low]; rfl
    have x4 : d (b+4) (u+2) = false := by rw [hd.2.2 (b+2) (u+1),bb,prev]; rfl
    have x5 : d (b+5) (u+2) = false := by
      have right {s} (miss : ¬ Single d a c s) : ¬ Single d b c s := by
        rintro ⟨j,hj,hc,bits⟩
        exact miss ⟨j,by omega,hc,bits⟩
      cases e : d (b+5) (u+2) with
      | false => rfl
      | true =>
        have absurd := white_gap hd (wb _) (wc _) (right m0) (right m1)
          (b+3) 1 (by omega) bc (by omega) x3 e (by
            intro k hk
            rw [show k=0 by omega]
            exact x4)
        contradiction
    have y5 : d (b+5) (u+3) = true := by rw [hd.2.2 (b+3) (u+2),x3,x4,x5]; rfl
    have z3 : d (b+3) (u+4) = false := by rw [hd.2.2 (b+1) (u+3),bb,high 0 (by omega)]; rfl
    have z4 : d (b+4) (u+4) = false := by rw [hd.2.2 (b+2) (u+3),bb,y3]; rfl
    have z5 : d (b+5) (u+4) = false := by rw [hd.2.2 (b+3) (u+3),y3,y5]; simp
    refine Or.inr ⟨b+3,by omega,bc,?_,?_,?_⟩
    · rw [hd.2.2 (b+1) (u+4),bb,high 1 (by omega)]; rfl
    · rw [hd.2.2 (b+2) (u+4),bb,z3,z4]; rfl
    · rw [hd.2.2 (b+3) (u+4),z3,z4,z5]; rfl

/-- Any n consecutive phases across two intervals contain at most
(n+3)/2 full misses. -/
theorem misses (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (u n : Nat) : 2 * count (fun t => ¬ Catch d a c t) u n ≤ n+3 := by
  have no {t} (h : ¬ Catch d a c t) : ¬ Single d a c t := fun z => h z.catch
  apply charge
  · intro t m0 m1 m2
    obtain ⟨_,_,_,_,_,_,hit,_⟩ := two_intervals hd wb wc ab bc ba bb (no m0) (no m1)
    exact m2 (inside (by omega) hit)
  · intro t m0 m1 m4 m5
    obtain ⟨_,_,high,_⟩ := two_intervals hd wb wc ab bc ba bb (no m0) (no m1)
    obtain ⟨_,low,_,head,_⟩ := two_intervals hd wb wc ab bc ba bb (no m4) (no m5)
    rw [hd.2.2 (b+1) (t+3),bb,high 2 (by omega)] at head
    contradiction
  · intro t m0 pair
    obtain ⟨m2,m3,m5⟩ := pair
    rcases either_side hd wb wc ab bc ba bb (no m2) (no m3) with hit | hit
    · exact m0 ((catch_split (by omega : a ≤ b) (by omega : b ≤ c) (wb _)).2 (Or.inl hit))
    · exact m5 ((catch_split (by omega : a ≤ b) (by omega : b ≤ c) (wb _)).2 (Or.inr hit.catch))

private theorem complements (m : Nat → Prop) (u n : Nat) :
    count m u n + count (fun t => ¬ m t) u n = n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_step,count_step]
    by_cases h : m (u+n) <;> simp only [h,not_true,not_false_eq_true,ite_true,ite_false] <;> omega

private theorem repeat_count {p : Nat} (m : Nat → Prop) (u : Nat)
    (clock : ∀ t, m (t+p) ↔ m t) (n : Nat) :
    count m u (p+n) = count m u p + count m u n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,count_step,count_step m u n,ih,Nat.add_assoc]
    have h : m (u+(p+n)) ↔ m (u+n) := by rw [show u+(p+n)=u+n+p by omega,clock]
    simp only [h]

/-- At least half the phases of *any* common prefix clock have a reset
in the two intervals. The clock need not be minimal or a power of two. -/
theorem half (hd : Recurrence d) (edge : d 0 0 = true) (clocks : PrefixClocks d)
    {c p : Nat} (wa : White d a) (wb : White d b) (wc : White d c)
    (lt : a < b) (lt' : b < c) (clock : Rule30RecurrentStrip.Clock d c p)
    (u : Nat) : p ≤ 2 * count (Catch d a c) u p := by
  obtain ⟨ab,ba⟩ := geometry hd edge clocks wa wb lt
  obtain ⟨bc,bb⟩ := geometry hd edge clocks wb wc lt'
  have per (t : Nat) : Catch d a c (t+p) ↔ Catch d a c t := by
    constructor
    · rintro ⟨j,n,hj,hn,hmod,left,ones,right⟩
      exact ⟨j,n,hj,hn,hmod,(clock j (by omega) t (by omega)).symm.trans left,
        fun i hi => (clock _ (by omega) t (by omega)).symm.trans (ones i hi),
        (clock _ hn t (by omega)).symm.trans right⟩
    · rintro ⟨j,n,hj,hn,hmod,left,ones,right⟩
      exact ⟨j,n,hj,hn,hmod,(clock j (by omega) t (by omega)).trans left,
        fun i hi => (clock _ (by omega) t (by omega)).trans (ones i hi),
        (clock _ hn t (by omega)).trans right⟩
  have upper := misses hd wb wc ab bc ba bb u (p+(p+(p+p)))
  have total := complements (Catch d a c) u (p+(p+(p+p)))
  rw [repeat_count _ _ per,repeat_count _ _ per,repeat_count _ _ per] at total
  omega

/-- Arbitrarily far down the strip, the specified phase contains a reset. -/
def Deep (d : Nat → Column) (t : Nat) :=
  ∀ k, ∃ j n, k ≤ j ∧ Rule30RecurrentStrip.Reset (fun i => d i t) j n

private theorem cutoff (d : Nat → Column) (u n : Nat) :
    ∃ k, ∀ i, i < n → ∀ a b, k ≤ a → Catch d a b (u+i) → Deep d (u+i) := by
  induction n with
  | zero => exact ⟨0,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases many : Deep d (u+n)
    · refine ⟨k,?_⟩
      intro i hi a b ha hit
      by_cases e : i=n
      · rwa [e]
      exact hk i (by omega) a b ha hit
    obtain ⟨j,none⟩ := Classical.not_forall.mp many
    refine ⟨max j k,?_⟩
    intro i hi a b ha hit
    by_cases e : i=n
    · subst i
      obtain ⟨x,m,hx,_,reset⟩ := hit
      exact False.elim (none ⟨x,m,by omega,reset⟩)
    exact hk i (by omega) a b (by omega) hit

private theorem count_mono (m g : Nat → Prop) (u n : Nat)
    (h : ∀ i, i < n → m (u+i) → g (u+i)) : count m u n ≤ count g u n := by
  classical
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have le := ih (fun i hi => h i (by omega))
    rw [count_step,count_step]
    split
    · rename_i yes
      simp [h n (by omega) yes,le]
    · exact Nat.le_trans (by simpa using le) (Nat.le_add_right _ _)

/-- In every window of n successive phases at least ceil((n−3)/2)
distinct phases have resets at arbitrarily large depths. -/
theorem cofinal (hd : Recurrence d) (edge : d 0 0 = true) (clocks : PrefixClocks d)
    (u n : Nat) : n ≤ 2 * count (Deep d) u n + 3 := by
  obtain ⟨k,hk⟩ := cutoff d u n
  obtain ⟨a,ha,wa,ba⟩ := unbounded_anchors hd edge clocks k
  obtain ⟨b,hb,wb,bb⟩ := unbounded_anchors hd edge clocks (a+5)
  obtain ⟨c,hc,wc,_⟩ := unbounded_anchors hd edge clocks (b+5)
  have upper := misses hd wb wc hb hc ba bb u n
  have total := complements (Catch d a c) u n
  have le := count_mono (Catch d a c) (Deep d) u n (fun i hi => hk i hi a c ha)
  omega

/-- For short windows, the pairs of misses are more constrained than the
general charge estimate requires. Two such pairs cannot start three ticks
apart. If they start five ticks apart, the middle phase has a reset. -/
private theorem nearby (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (m0 : ¬ Catch d a c u) (m1 : ¬ Catch d a c (u+1)) :
    (¬ Catch d a c (u+3) → Catch d a c (u+4)) ∧
    (¬ Catch d a c (u+5) → ¬ Catch d a c (u+6) → Catch d a c (u+3)) := by
  have no {t} (h : ¬ Catch d a c t) : ¬ Single d a c t := fun z => h z.catch
  obtain ⟨_,_,high,_⟩ := two_intervals hd wb wc ab bc ba bb (no m0) (no m1)
  have hi : d (b+1) (u+3) = true := high 2 (by omega)
  constructor
  · intro m3
    apply Classical.byContradiction
    intro m4
    have lo := (two_intervals hd wb wc ab bc ba bb (no m3) (no m4)).2.1
    rw [hi] at lo
    contradiction
  · intro m5 m6
    obtain ⟨on,_,_,head,_⟩ := two_intervals hd wb wc ab bc ba bb (no m5) (no m6)
    have off := (before_pair hd wb wc ab bc ba bb (no m5) (no m6)).1
    rw [hd.2.2 (b+1) (u+4),bb,Bool.true_or,
        driver_step hd wb (by omega) (u+3),hi] at head
    have one : P d b 1 (u+3) = true := by
      revert head
      cases P d b 1 (u+3) <;> decide
    exact (catch_split (by omega : a ≤ b) (by omega : b ≤ c) (wb _)).2
      (Or.inl (four hd wb ab one off on))

private theorem short_count (m : Nat → Prop)
    (triple : ∀ t, m t → m (t+1) → ¬ m (t+2))
    (near : ∀ t, m t → m (t+1) → (m (t+3) → ¬ m (t+4)) ∧
      (m (t+5) → m (t+6) → ¬ m (t+3))) (u : Nat) :
    count m u 3 ≤ 2 ∧ count m u 5 ≤ 3 ∧ count m u 7 ≤ 4 := by
  classical
  let x (i : Nat) : Nat := if m (u+i) then 1 else 0
  have limit (i : Nat) : x i ≤ 1 := by unfold x; split <;> omega
  have hot (i : Nat) (h : 1 ≤ x i) : m (u+i) := by
    unfold x at h
    split at h <;> first | assumption | omega
  have three (i : Nat) : x i + x (i+1) + x (i+2) ≤ 2 := by
    have := limit i
    have := limit (i+1)
    have := limit (i+2)
    apply Classical.byContradiction
    intro bad
    exact triple (u+i) (hot i (by omega)) (hot (i+1) (by omega)) (hot (i+2) (by omega))
  have five (i : Nat) : x i + x (i+1) + x (i+3) + x (i+4) ≤ 3 := by
    have := limit i
    have := limit (i+1)
    have := limit (i+3)
    have := limit (i+4)
    apply Classical.byContradiction
    intro bad
    exact (near (u+i) (hot i (by omega)) (hot (i+1) (by omega))).1
      (hot (i+3) (by omega)) (hot (i+4) (by omega))
  have seven : x 0 + x 1 + x 3 + x 5 + x 6 ≤ 4 := by
    have := limit 0
    have := limit 1
    have := limit 3
    have := limit 5
    have := limit 6
    apply Classical.byContradiction
    intro bad
    exact (near u (hot 0 (by omega)) (hot 1 (by omega))).2
      (hot 5 (by omega)) (hot 6 (by omega)) (hot 3 (by omega))
  have step (i : Nat) : count m u (i+1) = count m u i + x i := count_step _ _ _
  have e0 : count m u 0 = 0 := rfl
  have := three 0
  have := three 1
  have := three 2
  have := three 3
  have := three 4
  have := five 0
  have := five 1
  have := five 2
  rw [step 6,step 5,step 4,step 3,step 2,step 1,step 0,e0]
  have := limit 0
  have := limit 1
  have := limit 2
  have := limit 3
  have := limit 4
  have := limit 5
  have := limit 6
  simp only [Nat.reduceAdd] at *
  omega

/-- The three smallest odd windows of interest have at least one,
two and three catching phases, respectively. -/
theorem small (hd : Recurrence d) (wb : White d b) {c : Nat} (wc : White d c)
    (ab : a+5 ≤ b) (bc : b+5 ≤ c)
    (ba : ∀ t, d (a+2) t = true) (bb : ∀ t, d (b+2) t = true)
    (u : Nat) : 1 ≤ count (Catch d a c) u 3 ∧ 2 ≤ count (Catch d a c) u 5 ∧
      3 ≤ count (Catch d a c) u 7 := by
  have no {t} (h : ¬ Catch d a c t) : ¬ Single d a c t := fun z => h z.catch
  have triple (t : Nat) (m0 : ¬ Catch d a c t) (m1 : ¬ Catch d a c (t+1)) :
      ¬ ¬ Catch d a c (t+2) := by
    obtain ⟨_,_,_,_,_,_,hit,_⟩ := two_intervals hd wb wc ab bc ba bb (no m0) (no m1)
    exact fun m2 => m2 (inside (by omega) hit)
  have lim := short_count (fun t => ¬ Catch d a c t) triple (by
    intro t m0 m1
    obtain ⟨left,right⟩ := nearby hd wb wc ab bc ba bb m0 m1
    exact ⟨fun m3 m4 => m4 (left m3), fun m5 m6 m3 => m3 (right m5 m6)⟩) u
  have := complements (Catch d a c) u 3
  have := complements (Catch d a c) u 5
  have := complements (Catch d a c) u 7
  omega

/-- The same improvements for arbitrarily deep resets. -/
theorem cofinal_small (hd : Recurrence d) (edge : d 0 0 = true) (clocks : PrefixClocks d)
    (u : Nat) : 1 ≤ count (Deep d) u 3 ∧ 2 ≤ count (Deep d) u 5 ∧ 3 ≤ count (Deep d) u 7 := by
  obtain ⟨k,hk⟩ := cutoff d u 7
  obtain ⟨a,ha,wa,ba⟩ := unbounded_anchors hd edge clocks k
  obtain ⟨b,hb,wb,bb⟩ := unbounded_anchors hd edge clocks (a+5)
  obtain ⟨c,hc,wc,_⟩ := unbounded_anchors hd edge clocks (b+5)
  obtain ⟨three,five,seven⟩ := small hd wb wc hb hc ba bb u
  have le (n : Nat) (hn : n ≤ 7) : count (Catch d a c) u n ≤ count (Deep d) u n :=
    count_mono _ _ _ _ (fun i hi => hk i (by omega) a c ha)
  exact ⟨Nat.le_trans three (le 3 (by decide)), Nat.le_trans five (le 5 (by decide)),
    Nat.le_trans seven (le 7 (by decide))⟩

end PhaseTwo.Opposition
