module
public import Ruliology.CellularAutomata.Rule30Quiet

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WindowPeriods

open Rule30EdgeLocation Rule30Quiet Rule30Jen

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

/-- Suppose every period p up to Q fails by position B, from each of the
first L starts. Then L consecutive short windows each reject all the
periods, even when a different period may be chosen in each window. -/
theorem moving_periods {α : Type} (x : Nat → α) {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a+L+2*Q ≤ B+3)
    (bad : ∀ j, a ≤ j → j < a+L → ∀ p, 0 < p → p ≤ Q →
      ∃ i, j ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) :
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
  obtain ⟨i,lo,hi,d⟩ := bad j hj ju p hp pq
  exact d (extend i lo hi)

/-- The width in moving_periods cannot be reduced for arbitrary binary
streams. Two pulse trains with spacings Q and Q−1 share 2Q−3 samples. -/
theorem moving_periods_sharp {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ x : Nat → Bool,
      (∀ j, j < L → ∀ p, 0 < p → p ≤ Q →
        ∃ i, j ≤ i ∧ i+p ≤ L+2*Q-2 ∧ x i ≠ x (i+p)) ∧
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
  · intro j h p g u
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

/-- Every settling certificate gives a deadline independent of Q. -/
theorem observed_run_of_settled {a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ a+1) (old : S ≤ a+1)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+K ≤ 2*a+L+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q+2*P-K-3
  have bad : ∀ j, a ≤ j → j < a+L → ∀ p, 0 < p → p ≤ Q →
      ∃ i, j ≤ i ∧ i+p ≤ B ∧ observed i ≠ observed (i+p) := by
    intro j l u p cp dq
    apply Classical.byContradiction
    intro no
    have rep : ∀ k < j+p+2*P-K, observed (j+p+k) = observed (j+k) := by
      intro k hk
      rw [show j+p+k=j+k+p by omega]
      exact Eq.symm (Classical.byContradiction fun e => no ⟨j+k,by omega,by unfold B; omega,e⟩)
    have e := repeat_bound hp (by omega : K ≤ j+p) cert (by omega) (by omega : j < j+p) rep
    omega
  obtain ⟨s,h,g,r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-- Starting at any date, including genesis. -/
theorem observed_run_any (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2*a+L+2 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p :=
  observed_run_of_settled (of_return (K:=0) (P:=1) (T:=0) (by decide))
    (by decide) (by omega) (by omega) pos len

/-- A later deadline improved by the long settling certificate. -/
theorem observed_run {a Q L : Nat} (old : 176967 ≤ a) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+87834 ≤ 2*a+L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  obtain ⟨s,h,g,r⟩ := observed_run_of_settled (a:=a) front (by decide) (by omega) (by omega) pos len
  exact ⟨s,h,by omega,r⟩

/-- In any finite 0111 stretch of the stated length, read only site +1
at white dates. From L consecutive starts, no block of 2Q−2+L samples
has any period in 1..Q. Only the required stretch length depends on Q. -/
theorem eastern_run {T a Q L : Nat} (old : 176964 ≤ T+4*a)
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+4*a ≤ t → t+87843 ≤ 2*(T+4*a)+12*L+8*Q →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ s ∧ T+4*(s+L-1)+87836 ≤ 2*(T+4*a)+8*L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (samples T) j (2*Q-2+L) p := by
  let B := (2*(T+4*a)+8*(L+Q)-87844-T)/4
  have bad : ∀ j, a ≤ j → j < a+L → ∀ p, 0 < p → p ≤ Q →
      ∃ i, j ≤ i ∧ i+p ≤ B ∧ samples T i ≠ samples T (i+p) := by
    intro j l u p cp dq
    obtain ⟨i,h,g,f⟩ := sampled_lag (T:=T) (a:=T+4*j) (by omega) cp (by omega)
      (fun t lo hi => run t (by omega) (by omega))
    exact ⟨i,by omega,by unfold B; omega,f⟩
  obtain ⟨s,h,g,r⟩ := moving_periods (samples T) pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

end Ruliology.CellularAutomata.Rule30WindowPeriods
