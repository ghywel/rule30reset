import LeadCurves

namespace Rule30ColumnControl
open Ruliology.CellularAutomata

private def tent (a r n : Nat) := min (n-a) (3*a-n) / (r+1)

private theorem slope {u v n M r : Nat} (hm : M ≤ r) (h : u ≤ v+n) :
    M * (u / (r+1)) ≤ M * (v / (r+1)) + n + M := by
  have h₁ := Nat.div_mul_le_self u (r+1)
  have h₂ := Nat.lt_mul_div_succ v (show 0 < r+1 by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (r+1)] at h₂
  by_cases le : u / (r+1) ≤ v / (r+1) + 1
  · have b := Nat.mul_le_mul_left M le
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  · have b := Nat.mul_le_mul_right (u/(r+1) - (v/(r+1)+1)) (show M ≤ r+1 by omega)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm (r+1) (u/(r+1)), Nat.mul_comm (r+1) (v/(r+1))] at b
    omega

private theorem tentBound (A : Nat → Nat) (sep : ∀ r, 3*A r < A (r+1))
    (M r t n : Nat) :
    (M:Int) * (tent (A r) r (t+n) - (tent (A r) r t : Int)) ≤ n + M + M * (A M : Int) ∧
    (M:Int) * (tent (A r) r t - (tent (A r) r (t+n) : Int)) ≤ n + M + M * (A M : Int) := by
  rw [Int.mul_sub, Int.mul_sub]
  simp only [← Int.natCast_mul]
  by_cases h : M ≤ r
  · have a := slope (u := min (t+n-A r) (3*A r-(t+n))) (v := min (t-A r) (3*A r-t))
      (n := n) h (by omega)
    have b := slope (v := min (t+n-A r) (3*A r-(t+n))) (u := min (t-A r) (3*A r-t))
      (n := n) h (by omega)
    unfold tent
    omega
  · have mono : ∀ d, A r ≤ A (r+d) := by
      intro d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => have := sep (r+d); rw [← Nat.add_assoc]; omega
    have z := mono (M-r)
    rw [Nat.add_sub_of_le (show r ≤ M by omega)] at z
    have small (k : Nat) : M * tent (A r) r k ≤ M * A M :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.div_le_self _ _) (by omega))
    have := small t
    have := small (t+n)
    omega

private theorem tents (A : Nat → Nat) (sep : ∀ r, 3*A r < A (r+1))
    (μ : Nat → Int) (sgn : ∀ r, μ r = -1 ∨ μ r = 0 ∨ μ r = 1) :
    ∃ F, Flat F ∧ ∀ r, F (2*A r) = μ r * (tent (A r) r (2*A r) : Int) := by
  have far {r s : Nat} (h : r < s) : 3*A r < A s := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]; clear hd
    induction d with
    | zero => exact sep r
    | succ d ih => have hstep := sep (r.succ+d); rw [← Nat.add_assoc]; omega
  let y (r t : Nat) := μ r * (tent (A r) r t : Int)
  have pick (t : Nat) : ∃ j : Nat, ∀ r, r ≠ j → y r t = 0 := by
    by_cases ex : ∃ j, A j < t ∧ t < 3*A j
    · obtain ⟨j,hj⟩ := ex
      refine ⟨j, fun r hr => ?_⟩
      have d : min (t-A r) (3*A r-t) = 0 := by
        rcases Nat.lt_or_gt_of_ne hr with h | h
        · have := far h; omega
        · have := far h; omega
      simp [y, tent, d]
    · exact ⟨0, fun r _ => by
        have d : min (t-A r) (3*A r-t) = 0 := by
          have : ¬ (A r < t ∧ t < 3*A r) := fun h => ex ⟨r,h⟩
          omega
        simp [y, tent, d]⟩
  let j (t : Nat) := Classical.choose (pick t)
  have off (t r : Nat) (h : r ≠ j t) : y r t = 0 := Classical.choose_spec (pick t) r h
  refine ⟨fun t => y (j t) t, fun M => ?_, fun r => ?_⟩
  · refine ⟨2*M + 2*M*A (2*M), fun t n => ?_⟩
    have piece (r) :
        let d := (2*M:Int) * (y r (t+n) - y r t)
        let b := (n:Int) + 2*M + 2*M*(A (2*M):Int);
        -b ≤ d ∧ d ≤ b := by
      have h := tentBound A sep (2*M) r t n
      simp only [Int.natCast_mul] at h
      rcases sgn r with e|e|e <;> simp only [y,e] <;> constructor <;> grind
    have h₁ := piece (j t)
    have h₂ := piece (j (t+n))
    dsimp only at h₁ h₂
    simp only [Int.natCast_mul,Int.natCast_add]
    by_cases hj : j t = j (t+n)
    · rw [hj]
      constructor <;> grind
    · rw [off (t+n) (j t) hj] at h₁
      rw [off t (j (t+n)) (Ne.symm hj)] at h₂
      constructor <;> grind
  · change y (j (2*A r)) (2*A r) = y r (2*A r)
    by_cases eq : j (2*A r) = r
    · rw [eq]
    have z := off (2*A r) r (Ne.symm eq)
    have d : min (2*A r-A (j (2*A r))) (3*A (j (2*A r))-2*A r) = 0 := by
      rcases Nat.lt_or_gt_of_ne eq with h | h
      · have := far h; omega
      · have := far h; omega
    rw [z]; simp [y,tent,d]

private theorem dates (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ A : Nat → Nat, (∀ r, 3*A r < A (r+1)) ∧ ∀ r, r+1 ≤ 2*A r ∧
      4*(r+1) ≤ g (2*A r) ∧
      let H := tent (A r) r (2*A r)
      A r = (r+1)*H ∧ 8*(r+1) ≤ H ∧ 2*(2*A r).sqrt ≤ H := by
  let need (r : Nat) := Classical.choose (grow (4*(r+1)))
  let H : Nat → Nat := fun r =>
    Nat.rec (8 + need 0) (fun j h => 3*((j+1)*h) + 8*(j+2) + need (j+1)) r
  let A (r : Nat) := (r+1)*H r
  have eq (r) : H (r+1) = 3*A r + 8*(r+2) + need (r+1) := rfl
  have low (r) : 8*(r+1) + need r ≤ H r := by
    cases r with
    | zero => exact Nat.le_refl _
    | succ r => rw [eq]; omega
  have big (r) : H r ≤ A r := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨A, fun r => ?_, fun r => ?_⟩
  · have u := big (r+1); rw [eq] at u; omega
  · have l := low r
    have b := big r
    have peak : tent (A r) r (2*A r) = H r := by
      unfold tent
      rw [show min (2*A r-A r) (3*A r-2*A r) = A r by omega]
      exact Nat.mul_div_cancel_left _ (by omega)
    dsimp only
    rw [peak]
    refine ⟨by omega, Classical.choose_spec (grow (4*(r+1))) _ (by change need r ≤ _; omega),
      rfl, by omega, ?_⟩
    apply Nat.mul_self_le_mul_self_iff.mp
    have h := Nat.sqrt_le (2*A r)
    have u := Nat.mul_le_mul_right (H r) (show 8*(r+1) ≤ H r by omega)
    have eq' : 8*(r+1)*H r = 4*(2*A r) := by unfold A; grind
    rw [eq'] at u
    grind

private theorem fairLead (F D : Nat → Int) (flat : Flat F)
    (track : ∀ M : Nat, ∃ N, ∀ n : Nat, N ≤ n →
      -(n:Int) ≤ M * (D n - F n) ∧ M * (D n - F n) ≤ n) :
    ∀ M : Nat, ∃ N, ∀ n : Nat, N ≤ n → -(n:Int) ≤ M * D n ∧ M * D n ≤ n := by
  intro M
  obtain ⟨b,hb⟩ := flat (4*M)
  obtain ⟨k,hk⟩ := track (4*M)
  refine ⟨k+b+((4*(M:Int))*F 0).natAbs, fun n hn => ?_⟩
  have a := hb 0 n
  have h := hk n (by omega)
  simp only [Nat.zero_add,Int.natCast_mul,Int.mul_sub, Int.mul_assoc] at a h
  rw [Int.mul_assoc] at hn
  omega

/-- The dates depend only on the desired rate. At each date prescribe separately in each
column a large positive lead, a large negative lead, or near equality. Each fixed column
follows all sufficiently late requests and has limiting black density one half. -/
theorem swingTimes (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ N : Nat → Nat, (∀ r, r+1 ≤ N r) ∧ (∀ r, 3*N r < N (r+1)) ∧
    ∀ (μ : Nat → Int → Int), (∀ r i, μ r i = -1 ∨ μ r i = 0 ∨ μ r i = 1) →
    ∀ R : Int → Bool, ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
      (∀ i : Int, ∀ M : Nat, ∃ b, ∀ n : Nat, b ≤ n →
        -(n:Int) ≤ M * lead x i n ∧ M * lead x i n ≤ n) ∧
      ∀ i : Int, ∃ k, ∀ r, k ≤ r →
        (μ r i = 0 → -(g (N r):Int) ≤ lead x i (N r) ∧ lead x i (N r) ≤ g (N r)) ∧
        (μ r i ≠ 0 → (r:Int)+1 ≤ μ r i * lead x i (N r) ∧
          (N r:Int) ≤ g (N r) * (μ r i * lead x i (N r))) := by
  obtain ⟨A, sep, spec⟩ := dates g grow
  refine ⟨fun r => 2*A r, fun r => (spec r).1, fun r => by have := sep r; dsimp only; omega,
    fun μ sgn R => ?_⟩
  have pick (i : Int) := tents A sep (fun r => μ r i) (fun r => sgn r i)
  let F i := Classical.choose (pick i)
  have flat (i) : Flat (F i) := (Classical.choose_spec (pick i)).1
  let h (n : Nat) := min (g n) n.sqrt
  have diverge : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ h n := by
    intro m
    obtain ⟨k,hk⟩ := grow m
    refine ⟨k+m*m, fun n hn => ?_⟩
    have := hk n (by omega)
    have b : m ≤ n.sqrt := by
      apply Classical.byContradiction; intro hs
      have v := Nat.mul_self_le_mul_self_iff.mpr (show n.sqrt.succ ≤ m by omega)
      have u := Nat.lt_succ_sqrt n
      omega
    unfold h; omega
  obtain ⟨x, right, tracks⟩ := trackCurves F flat h diverge R
  refine ⟨x, right, fun i => fairLead (F i) _ (flat i) (fun M => ?_), fun i => ?_⟩
  · obtain ⟨k,b⟩ := tracks i M
    refine ⟨k, fun n hn => ?_⟩
    have t := b n hn
    have l : n.sqrt ≤ n := by
      by_cases u : 0 < n.sqrt
      · exact Nat.le_trans (Nat.le_mul_of_pos_left _ u) (Nat.sqrt_le n)
      · omega
    unfold h at t; omega
  · obtain ⟨k,b⟩ := tracks i 1
    refine ⟨k, fun r hr => ?_⟩
    obtain ⟨lo, large, area, high, low⟩ := spec r
    have t := b (2*A r) (by omega)
    have peak : F i (2*A r) = μ r i * (tent (A r) r (2*A r) : Int) :=
      (Classical.choose_spec (pick i)).2 r
    simp only [peak,h,Int.natCast_one,Int.one_mul] at t
    dsimp only
    constructor
    · intro e; rw [e, Int.zero_mul] at t; omega
    · intro ne
      have z : (tent (A r) r (2*A r) : Int) ≤ 2*(μ r i * lead x i (2*A r)) := by
        rcases sgn r i with e|e|e <;> simp [e] at t ne ⊢ <;> omega
      refine ⟨by omega, ?_⟩
      have m := Int.mul_le_mul (show (4*((r:Int)+1)) ≤ (g (2*A r):Int) by omega)
        (Int.le_refl (μ r i * lead x i (2*A r))) (by omega) (by omega)
      have u := Int.mul_le_mul_of_nonneg_left z (show 0 ≤ 2*((r:Int)+1) by omega)
      have ca := congrArg Int.ofNat area
      change (A r:Int) = (((r+1)*tent (A r) r (2*A r):Nat):Int) at ca
      rw [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at ca
      rw [Int.natCast_mul, ca]
      grind

private theorem periodBound (v : Nat → Bool) (per : Rule30Jen.EventuallyPeriodic v) :
    ∃ B : Nat, (∀ n, -(B:Int) ≤ sumFrom (fun t => spin (v t)) 0 n) ∨
               (∀ n, sumFrom (fun t => spin (v t)) 0 n ≤ B) := by
  obtain ⟨T,P,hP,h⟩ := per
  let f t := spin (v t)
  have step (n : Nat) (hn : T ≤ n) : sumFrom f 0 (n+P) = sumFrom f 0 n + sumFrom f T P := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have z : sumFrom f (T+P) m = sumFrom f T m := by
      rw [← sumFrom_shift]
      exact sumFrom_congr fun t ht _ => congrArg spin (h t ht)
    rw [show T+m+P=T+P+m by omega, sumFrom_split, Nat.zero_add, z,
        sumFrom_split f 0 T P, sumFrom_split f 0 T m, Nat.zero_add]
    omega
  have small (n : Nat) (hn : n < T+P) :
      -((T+P:Nat):Int) ≤ sumFrom f 0 n ∧ sumFrom f 0 n ≤ ((T+P:Nat):Int) := by
    have a := begin_bound (f:=f) (fun t => by unfold f; have := spin_abs (v t); omega) n
    omega
  refine ⟨T+P, ?_⟩
  rcases Int.le_total 0 (sumFrom f T P) with hp|hp
  · left
    change ∀ n, -((T+P:Nat):Int) ≤ sumFrom f 0 n
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases u : n < T+P
      · exact (small _ u).1
      have := ih (n-P) (by omega)
      have s := step (n-P) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at s
      omega
  · right
    change ∀ n, sumFrom f 0 n ≤ ((T+P:Nat):Int)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases u : n < T+P
      · exact (small _ u).2
      have := ih (n-P) (by omega)
      have s := step (n-P) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at s
      omega

/-- One history with the given east. Every column balances, oscillates with unbounded
excursions of both signs, and is not eventually periodic. Each excursion can be required
to exceed n/g(n) for any given divergent g. -/
theorem oscillating (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n)
    (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ i : Int,
      (∀ M : Nat, ∃ b, ∀ n : Nat, b ≤ n → -(n:Int) ≤ M * lead x i n ∧ M * lead x i n ≤ n) ∧
      (∀ B : Nat, ∃ a b : Nat, B < a ∧ a < b ∧ (B:Int) < lead x i a ∧ lead x i b < -(B:Int) ∧
        (a:Int) ≤ g a * lead x i a ∧ (b:Int) ≤ g b * (-lead x i b)) ∧
      ¬ Rule30Jen.EventuallyPeriodic (fun t => Rule30Realization.evol x t i) := by
  obtain ⟨N, late, up, choose⟩ := swingTimes g grow
  let μ (r : Nat) (_i : Int) := if r%2 = 0 then (1:Int) else -1
  obtain ⟨x, right, fair, spec⟩ := choose μ (fun r _ => by unfold μ; split <;> omega) R
  refine ⟨x, right, fun i => ⟨fair i, ?_⟩⟩
  obtain ⟨k,hk⟩ := spec i
  have both (B : Nat) : ∃ a b : Nat, B < a ∧ a < b ∧ (B:Int) < lead x i a ∧
      lead x i b < -(B:Int) ∧ (a:Int) ≤ g a * lead x i a ∧ (b:Int) ≤ g b * (-lead x i b) := by
    let r := 2*(k+B)
    have e : μ r i = 1 := by simp [μ,r]
    have o : μ (r+1) i = -1 := by simp [μ,r]
    have p := (hk r (by unfold r; omega)).2 (by omega)
    have m := (hk (r+1) (by unfold r; omega)).2 (by omega)
    rw [e,Int.one_mul] at p
    rw [o,Int.neg_one_mul] at m
    have l := late r
    have u := up r
    exact ⟨N r,N (r+1),by unfold r at *; omega,by omega,by unfold r at *; omega,
      by unfold r at *; omega,p.2,m.2⟩
  refine ⟨both, fun per => ?_⟩
  obtain ⟨B, bound⟩ := periodBound _ per
  obtain ⟨a,b,_,_,p,m,_⟩ := both B
  unfold lead at p m
  rcases bound with low|high
  · exact Int.not_le.mpr m (low b)
  · exact Int.not_le.mpr p (high a)

end Rule30ColumnControl
#print axioms Rule30ColumnControl.swingTimes
#print axioms Rule30ColumnControl.oscillating
