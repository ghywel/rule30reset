module
public import Ruliology.CellularAutomata.Rule30EdgeLocation

/-!
# Consecutive windows rejecting every short period

For every Q ≥ 2 and L ≥ 1, L consecutive windows of length 2Q−2+L
each fail all periods from 1 to Q. For the single seed observed
at the centre and through its OR mask, their first start lies
between a and 2a+L. For a centre with one white date per cycle
on a finite interval, read just the eastern neighbour on white dates.

The general overlap lemma extends one period across a chain of
overlapping windows whose individual periods may vary. Its width
is sharp on binary words. The discrepancy inputs come from
`Rule30EdgeLocation`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WindowPeriods

open Rule30EdgeLocation Rule30Jen

/-! ## Allow the proposed period to vary with the window -/

/-- A local period. The window includes s and excludes s+w. -/
def Fits {α : Type} (x : Nat → α) (s w p : Nat) : Prop :=
  ∀ i, s ≤ i → i+p < s+w → x i = x (i+p)

private theorem same_on {α : Type} {x : Nat → α} {a b : Nat} (le : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → x i = x (i+1)) : x a = x b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    exact (ih (by omega) (fun i h k => step i h (by omega))).trans (step b (by omega) (by omega))

/-- Suppose every period p up to Q fails on [a+L−1,B]. Then L consecutive short windows each reject all the
periods, even when a different period may be chosen in each window. -/
theorem moving_periods {α : Type} (x : Nat → α) {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a+L+2*Q ≤ B+3)
    (bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) :
    ∃ s, a ≤ s ∧ s+L+2*Q ≤ B+3 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q → ¬ Fits x j (min (2*Q-2+L) (B+1-j)) p := by
  apply Classical.byContradiction
  intro no
  have find (s : Nat) (u : a ≤ s) (v : s+L+2*Q ≤ B+3) :
      ∃ j p, s ≤ j ∧ j < s+L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (min (2*Q-2+L) (B+1-j)) p := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨s,u,v,fun j h g p r d fit => miss ⟨j,p,h,g,r,d,fit⟩⟩
  obtain ⟨j,p,hj,ju,hp,pq,f⟩ := find a (by omega) room
  have extend (i : Nat) (lo : j ≤ i) (hi : i+p ≤ B) : x i = x (i+p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i+p < j+(2*Q-2+L)
      · exact f i lo (by omega)
      obtain ⟨k,q,l,u,g,h,r⟩ := find (i+p+3-(2*Q+L)) (by omega) (by omega)
      by_cases same : p=q
      · subst q
        exact r i (by omega) (by omega)
      by_cases near : 2*Q-1 ≤ p+q
      · by_cases large : p=Q
        · have along : x (i-q+1) = x i := by
            apply same_on (x:=x) (by omega)
            intro t ht ht'
            have e₁ := ih t (by omega) (by omega) (by omega)
            have e₂ := r (t+1) (by omega) (by omega)
            rw [show t+1+q=t+p by omega] at e₂
            exact e₁.trans e₂.symm
          have e₁ := r (i-q+1) (by omega) (by omega)
          have e₂ := r (i+1) (by omega) (by omega)
          rw [show i-q+1+q=i+1 by omega] at e₁
          rw [show i+1+q=i+p by omega] at e₂
          exact along.symm.trans (e₁.trans e₂)
        · have along : x (i-p) = x (i-1) := by
            apply same_on (x:=x) (by omega)
            intro t ht ht'
            have e₁ := r t (by omega) (by omega)
            have e₂ := ih (t+1) (by omega) (by omega) (by omega)
            rw [show t+1+p=t+q by omega] at e₂
            exact e₁.trans e₂.symm
          have e₁ := ih (i-p) (by omega) (by omega) (by omega)
          have e₂ := r (i-1) (by omega) (by omega)
          rw [show i-p+p=i by omega] at e₁
          rw [show i-1+q=i+p by omega] at e₂
          exact e₁.symm.trans (along.trans e₂)
      have v := ih (i-q) (by omega) (by omega) (by omega)
      have left := r (i-q) (by omega) (by omega)
      have right := r (i-q+p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : q ≤ i)] at left
      rw [show i-q+p+q=i+p by omega] at right
      exact left.symm.trans (v.trans right)
  obtain ⟨i,lo,hi,d⟩ := bad p hp pq
  exact d (extend i (by omega) hi)

/-- The width in moving_periods cannot be reduced for arbitrary binary
streams. Two pulse trains with spacings Q and Q−1 share 2Q−3 samples. -/
theorem moving_periods_sharp {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, L-1 ≤ i ∧ i+p ≤ L+2*Q-2 ∧ x i ≠ x (i+p)) ∧
      ∀ s, ∃ j p, s ≤ j ∧ j < s+L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (2*Q-3+L) p := by
  let c := L+Q-1
  let x := fun t => if t < c then decide ((c-t)%Q=0) else decide ((t-c)%(Q-1)=0)
  have white (t : Nat) (lo : c-Q < t) (hi : t < c+Q-1) (ne : t ≠ c) : x t = false := by
    unfold x
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
  refine ⟨x, ?_, ?_⟩
  · intro p g u
    by_cases e : p=Q
    · refine ⟨c-1, by omega, by omega, ?_⟩
      rw [white _ (by omega) (by omega) (by omega)]
      simp [x, show ¬ c-1+p<c by omega, show c-1+p-c=Q-1 by omega]
    · refine ⟨c-Q, by omega, by omega, ?_⟩
      rw [white (c-Q+p) (by omega) (by omega) (by omega)]
      simp [x, show c-Q<c by omega, show c-(c-Q)=Q by omega]
  intro s
  by_cases early : s ≤ 1
  · refine ⟨s,Q,by omega,by omega,by omega,by omega,?_⟩
    intro i hi hu
    by_cases e : i+Q < c
    · simp [x,e,show i<c by omega,show c-i=c-(i+Q)+Q by omega,Nat.add_mod_right]
    by_cases h : i+Q=c
    · simp [x,h,show i<c by omega,show c-i=Q by omega]
    rw [white i (by omega) (by omega) (by omega),white (i+Q) (by omega) (by omega) (by omega)]
  · refine ⟨s+L-1,Q-1,by omega,by omega,by omega,by omega,?_⟩
    intro i hi hu
    by_cases e : i<c
    · rw [white i (by omega) (by omega) (by omega),white (i+(Q-1)) (by omega) (by omega) (by omega)]
    simp [x,e,show ¬ i+(Q-1)<c by omega,show i+(Q-1)-c=i-c+(Q-1) by omega,Nat.add_mod_right]

/-- The deadline in moving_periods cannot be reduced. A single pulse at
the last available position B defeats every period, but every earlier
start sees an all-zero window of the required width. -/
theorem moving_deadline_sharp {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a+L+2*Q ≤ B+3) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) ∧
      ∀ s, s+L+2*Q < B+3 → Fits x s (2*Q-2+L) 1 := by
  refine ⟨fun t => decide (t=B),?_,?_⟩
  · intro p hp pq
    refine ⟨B-p,by omega,by omega,?_⟩
    simp [show B-p ≠ B by omega,show B-p+p = B by omega]
  · intro s hs i lo hi
    simp [show i ≠ B by omega,show i+1 ≠ B by omega]

/-- A uniform saving in a repeat bound improves the deadline by
the same amount. It suffices to check repeats from a+L−1. -/
theorem observed_run_of_margin {α : Type} (x : Nat → α) {a Q L D : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (width : D ≤ a+L)
    (margin : ∀ p d, 0 < p → p ≤ Q → 2 ≤ d →
      (∀ k < d, x (a+L-1+k) = x (a+L-1+p+k)) → d+D ≤ a+L-1+p) :
    ∃ s, a ≤ s ∧ s+D ≤ 2*a+L+1 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits x j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q-D-2
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p) := by
    intro p cp dq
    let d := B+1-(a+L-1+p)
    apply Classical.byContradiction
    intro no
    have h := margin p d cp dq (by unfold d B; omega) (by
      intro k hk
      rw [show a+L-1+p+k = a+L-1+k+p by omega]
      exact Classical.byContradiction fun ne =>
        no ⟨_,by omega,by unfold d at hk; omega,ne⟩)
    unfold d B at h
    omega
  obtain ⟨s,h,g,r⟩ := moving_periods x pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-! ## The single seed -/

private theorem observed_miss {j p K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ j+p) (old : S ≤ j+p)
    (cp : 0 < p) :
    ∃ i, j ≤ i ∧ i+p+K < 2*(j+p)+2*P ∧ observed i ≠ observed (i+p) := by
  apply Classical.byContradiction
  intro no
  have rep : ∀ k < j+p+2*P-K, observed (j+p+k) = observed (j+k) := by
    intro k hk
    rw [show j+p+k=j+k+p by omega]
    exact Eq.symm (Classical.byContradiction fun e => no ⟨j+k,by omega,by omega,e⟩)
  have e := repeat_bound hp width cert old (by omega : j < j+p) rep
  omega

/-- Every settling certificate gives a deadline independent of Q. -/
theorem observed_run_of_settled {a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ a+L) (old : S ≤ a+L)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+K ≤ 2*a+L+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q+2*P-K-3
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ observed i ≠ observed (i+p) := by
    intro p cp dq
    obtain ⟨i,h,g,d⟩ := observed_miss (j:=a+L-1) cert hp (by omega) (by omega) cp
    exact ⟨i,h,by unfold B; omega,d⟩
  obtain ⟨s,h,g,r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

private theorem initial : ∀ j p : Fin 4, 0 < p.val → j.val+p.val < 4 →
    ∃ i : Fin 6, j.val ≤ i.val ∧ i.val+p.val < 2*(j.val+max p.val 2) ∧
      observed i.val ≠ observed (i.val+p.val) := by
  decide +kernel

/-- Starting at any date, including genesis. -/
theorem observed_run_any (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2*a+L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q-3
  have cert : Settled 2 1 4 := of_return (T:=2) (by decide)
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ observed i ≠ observed (i+p) := by
    intro p cp dq
    by_cases early : a+L-1+p < 4
    · obtain ⟨i,h,g,d⟩ := initial ⟨a+L-1,by omega⟩ ⟨p,by omega⟩ cp early
      change i.val+p < 2*(a+L-1+max p 2) at g
      exact ⟨i.val,h,by unfold B; omega,d⟩
    obtain ⟨i,h,g,d⟩ := observed_miss (j:=a+L-1) cert (by decide) (by omega) (by omega) cp
    exact ⟨i,h,by unfold B; omega,d⟩
  obtain ⟨s,h,g,r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-! ## The neighbour alone on a finite stretch of white dates -/

private theorem white_period {T r u p n : Nat} (start : T ≤ u) (pos : 0 < r)
    (run : ∀ t, u ≤ t → t < u+r*p+n →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∀ k < n, cell (u+r*p+k) 0 = cell (u+k) 0 := by
  intro k hk
  have same : cell (u+r*p+k) 0 = false ↔ cell (u+k) 0 = false := by
    rw [run _ (by omega) (by omega),run _ (by omega) (by omega)]
    constructor
    · rintro ⟨j,hj⟩
      have g : p ≤ j := Nat.le_of_mul_le_mul_left (by omega : r*p ≤ r*j) pos
      exact ⟨j-p,by rw [Nat.mul_sub]; omega⟩
    · rintro ⟨j,hj⟩
      exact ⟨j+p,by rw [Nat.mul_add]; omega⟩
  cases f : cell (u+r*p+k) 0 <;> cases g : cell (u+k) 0 <;> simp [f,g] at same ⊢

/-- A common input for a finite certificate or an eventual repeat bound.
Centre agreement exposes a white date when the eastern readings differ. -/
def Witness (K P S : Nat) : Prop :=
  ∀ u v : Nat, K ≤ v → S ≤ v → u < v →
    (∀ k < v-K+2*P, cell (v+k) 0 = cell (u+k) 0) →
    ∃ k, k+1 < v-K+2*P ∧ cell (u+k) 0 = false ∧ cell (v+k) 1 ≠ cell (u+k) 1

private theorem sample_miss {T r j p K P S : Nat} (witness : Witness K P S)
    (stride : 0 < r) (lag : 0 < p)
    (width : K ≤ T+r*j+r*p) (old : S ≤ T+r*j+r*p)
    (run : ∀ t, T+r*j ≤ t → t+K+1 ≤ 2*(T+r*j+r*p)+2*P →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ i, j ≤ i ∧ T+r*(i+p)+K+2 ≤ 2*(T+r*j+r*p)+2*P ∧
      cell (T+r*i) 1 ≠ cell (T+r*(i+p)) 1 := by
  let u := T+r*j
  have inc := Nat.mul_pos stride lag
  have lead : T ≤ u := by unfold u; omega
  have h : ∀ k < u+r*p-K+2*P, cell (u+r*p+k) 0 = cell (u+k) 0 := by
    intro k hk
    exact white_period (n:=u+r*p-K+2*P) lead stride
      (fun t a b => run _ a (by unfold u at b; omega)) k hk
  obtain ⟨k,lim,w,ne⟩ := witness u (u+r*p) width old (by omega) h
  obtain ⟨i,e⟩ := (run (u+k) (by unfold u; omega)
    (by unfold u at *; omega)).mp w
  have f : u+r*p+k = T+r*(i+p) := by rw [Nat.mul_add]; omega
  exact ⟨i,Nat.le_of_mul_le_mul_left (by unfold u at e; omega : r*j ≤ r*i) stride,
    by unfold u at *; omega, by rw [← e, ← f]; exact Ne.symm ne⟩

/-- Suppose a finite centre interval is white precisely on the
dates T+r*k. On that interval, sample the east neighbour at those dates.
The last of L consecutive rejecting starts has a bound independent of Q.
The interval includes all samples of all L windows. -/
theorem eastern_run_of_witness {T r a Q L K P S : Nat}
    (witness : Witness K P S) (hp : 0 < P) (stride : 0 < r)
    (width : K ≤ T+r*(a+L)) (old : S ≤ T+r*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+r*a ≤ t → t+K+1 ≤ 2*(T+r*(a+L-1)+r*Q)+2*P+r*(L-1) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+K+2 ≤ 2*(T+r*(a+L))+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+r*k) 1) j (2*Q-2+L) p := by
  let u := T+r*(a+L-1)
  have e : u+r = T+r*(a+L) := by
    unfold u
    rw [Nat.add_assoc,← Nat.mul_succ,show (a+L-1).succ = a+L by omega]
  have start := Nat.mul_le_mul_left r (by omega : a ≤ a+L-1)
  let B := (2*(u+r*Q)+2*P-K-2-T)/r
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧
        cell (T+r*i) 1 ≠ cell (T+r*(i+p)) 1 := by
    intro p cp dq
    have low : r ≤ r*p := by simpa using Nat.mul_le_mul_left r cp
    have high := Nat.mul_le_mul_left r dq
    obtain ⟨i,l,g,b⟩ := sample_miss (T:=T) (j:=a+L-1) witness stride cp
      (by unfold u at e; omega) (by unfold u at e; omega)
      (fun t h g => run _ (by omega) (by omega))
    refine ⟨i,l,(Nat.le_div_iff_mul_le stride).mpr ?_,b⟩
    rw [Nat.mul_comm]
    unfold u
    omega
  have room : a+L+2*Q ≤ B+3 := by
    suffices a+L+2*Q-3 ≤ B by omega
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm r 2,Nat.mul_succ r 2]
    omega
  obtain ⟨s,h,g,m⟩ := moving_periods (fun k => cell (T+r*k) 1) pos len room bad
  have b := Nat.mul_le_mul_left r g
  rw [Nat.mul_add,Nat.mul_left_comm r 2,Nat.mul_add r B] at b
  have v : r*B ≤ 2*(u+r*Q)+2*P-K-2-T := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  refine ⟨s,h,?_,fun j l z p hp pq ok =>
    m j l z p hp pq (fun i a b => ok i a (by omega))⟩
  rw [Nat.mul_sub,Nat.mul_one]
  rw [Nat.mul_succ r 2] at b
  have high : r ≤ r*Q := by simpa using Nat.mul_le_mul_left r (by omega : 1 ≤ Q)
  omega

/-- Every settling certificate supplies an eastern deadline. -/
theorem eastern_run_of_settled {T r a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (stride : 0 < r)
    (width : K ≤ T+r*(a+L)) (old : S ≤ T+r*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+r*a ≤ t → t+K+1 ≤ 2*(T+r*(a+L-1)+r*Q)+2*P+r*(L-1) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+K+2 ≤ 2*(T+r*(a+L))+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+r*k) 1) j (2*Q-2+L) p := by
  refine eastern_run_of_witness (T:=T) (P:=P) ?_ hp stride width old pos len run
  intro u v wk ov lt eq
  obtain ⟨k,lim,_,w,ne,_⟩ := white_witness (u:=u) (s:=v)
    hp wk (settled_later cert ov) lt eq
  exact ⟨k,lim,w,ne⟩

end Ruliology.CellularAutomata.Rule30WindowPeriods
