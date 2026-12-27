import Swings

namespace Rule30ColumnControl
open Ruliology.CellularAutomata Rule30LeftAntiPeriod

/-- The spin sum is exactly the signed discrepancy in the kit's definition. -/
theorem lead_count (x : Int → Bool) (i : Int) (n : Nat) :
    lead x i n = 2 * (blackCountFor (fun t => Rule30Realization.evol x t i) n : Int) - n := by
  unfold lead
  induction n with
  | zero => simp [sumFrom,blackCountFor]
  | succ n ih =>
    rw [sumFrom_last, Nat.zero_add, ih, blackCountFor_succ]
    cases Rule30Realization.evol x n i <;> simp [spin] <;> omega

theorem half_of_lead {x : Int → Bool} {i : Int}
    (h : ∀ M : Nat, ∃ N, ∀ n : Nat, N ≤ n → -(n:Int) ≤ M * lead x i n ∧ M * lead x i n ≤ n) :
    HalfDensity (fun t => Rule30Realization.evol x t i) := by
  intro k _
  obtain ⟨N,a⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have u := a n hn
  rw [← lead_count]
  have e := Int.natAbs_mul (k:Int) (lead x i n)
  rw [Int.natAbs_natCast] at e
  omega

-- The two finite selection lemmas are from R416, BallotReturns.
variable {b : Nat}
private theorem first {P : Nat → Prop} (h : P b) :
    ∃ j, j ≤ b ∧ P j ∧ ∀ i, i < j → ¬ P i := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases p : ∃ i, i < b ∧ P i
    · obtain ⟨i,l,q⟩ := p
      obtain ⟨j,v,w,r⟩ := ih i l q
      exact ⟨j, by omega, w, r⟩
    · exact ⟨b, Nat.le_refl _, h, fun i l q => p ⟨i,l,q⟩⟩

private theorem last {P : Nat → Prop} (h : ∃ i, i < b ∧ P i) :
    ∃ j, j < b ∧ P j ∧ ∀ i, j < i → i < b → ¬ P i := by
  induction b with
  | zero => obtain ⟨_,l,_⟩ := h; omega
  | succ b ih =>
    by_cases p : P b
    · exact ⟨b,by omega,p,fun i l r => by omega⟩
    · obtain ⟨i,l,q⟩ := h
      have : i ≠ b := fun e => p (e ▸ q)
      obtain ⟨j,v,w,r⟩ := ih ⟨i,by omega,q⟩
      refine ⟨j,by omega,w,?_⟩
      intro t lt ht pt
      have : t ≠ b := fun e => p (e ▸ pt)
      exact r t lt (by omega) pt

/-- A completed first return to level L, with more than B ticks on *each* side of
a large peak. Apply to minus the walk to get returns from below. -/
def ReturnsAbove (d : Nat → Int) (g : Nat → Nat) : Prop :=
  ∀ (L : Int) (T B : Nat), ∃ a n b : Nat, T ≤ a ∧ a+B < n ∧ n+B < b ∧
    d a = L ∧ d b = L ∧ (∀ t, a < t → t < b → L < d t) ∧ (n:Int) ≤ g n * d n

private theorem around {d : Nat → Int} {g : Nat → Nat}
    (step : ∀ t, d (t+1) ≤ d t + 1 ∧ d t ≤ d (t+1) + 1)
    (up : ∀ k : Nat, ∃ n : Nat, k < n ∧ (k:Int) < d n ∧ (n:Int) ≤ g n * d n)
    (down : ∀ k : Nat, ∃ n : Nat, k < n ∧ d n < -(k:Int)) : ReturnsAbove d g := by
  intro L T B
  obtain ⟨u,lu,vu⟩ := down (T+L.natAbs)
  obtain ⟨n,ln,vn,peak⟩ := up (u+L.natAbs+B)
  obtain ⟨v,lv,vv⟩ := down (n+L.natAbs)
  obtain ⟨a,an,⟨ta,da⟩,after⟩ := last (P:=fun t => T ≤ t ∧ d t ≤ L) (b:=n)
    ⟨u,by omega,by omega,by omega⟩
  obtain ⟨b,_,⟨nb,db⟩,before⟩ := first (P:=fun t => n < t ∧ d t ≤ L) (b:=v) ⟨by omega,by omega⟩
  have inside (t) (at' : a < t) (tb : t < b) : L < d t := by
    by_cases h : t < n
    · have := after t at' h; omega
    · have := before t tb; by_cases e : t = n
      · subst t; omega
      · omega
  have size (t k : Nat) : d (t+k) ≤ d t + k ∧ d t ≤ d (t+k) + k := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc]; have := step (t+k); omega
  have l := size a (n-a)
  have r := size n (b-n)
  rw [Nat.add_sub_of_le (by omega)] at l r
  have a1 := inside (a+1) (by omega) (by omega)
  have b1 := inside (b-1) (by omega) (by omega)
  have s := step a
  have e := step (b-1)
  rw [show b-1+1=b by omega] at e
  exact ⟨a,n,b,ta,by omega,by omega,by omega,by omega,inside,peak⟩

/-- On one full-line history every column balances and has arbitrarily long, arbitrarily
late first returns to every integer level, from both sides. -/
theorem allReturns (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ i : Int,
      HalfDensity (fun t => Rule30Realization.evol x t i) ∧
      ¬ Rule30Jen.EventuallyPeriodic (fun t => Rule30Realization.evol x t i) ∧
      ReturnsAbove (lead x i) g ∧ ReturnsAbove (fun n => -lead x i n) g := by
  obtain ⟨x,right,all⟩ := oscillating g grow R
  refine ⟨x,right,fun i => ?_⟩
  obtain ⟨fair,both,aper⟩ := all i
  have step (t) : lead x i (t+1) ≤ lead x i t + 1 ∧ lead x i t ≤ lead x i (t+1) + 1 := by
    unfold lead
    rw [sumFrom_last,Nat.zero_add]
    have := spin_abs (Rule30Realization.evol x t i)
    omega
  refine ⟨half_of_lead fair,aper,around step ?_ ?_,around (fun t => by have := step t; omega) ?_ ?_⟩
  · intro k
    obtain ⟨a,_,h,_,p,_,u,_⟩ := both k
    exact ⟨a,h,p,u⟩
  · intro k
    obtain ⟨a,b,h,h',_,m,_⟩ := both k
    exact ⟨b,by omega,m⟩
  · intro k
    obtain ⟨a,b,h,h',_,m,_,u⟩ := both k
    exact ⟨b,by omega,by omega,u⟩
  · intro k
    obtain ⟨a,_,h,_,p,_⟩ := both k
    exact ⟨a,h,by omega⟩

end Rule30ColumnControl
#print axioms Rule30ColumnControl.allReturns
