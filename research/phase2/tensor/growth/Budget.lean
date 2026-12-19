module
public import Ruliology.CellularAutomata.Rule30DiagonalReversal

/-!
# How often can a periodic report restart?

A start s is clean if the target agrees at every white date s+i,
i ≥ n, still undecided even with all i ticks since that start. The
two-start test only needs observations up to twice the later start.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen
namespace Full

/-- A forced disagreement with the proposed report, relative to a launch at s. -/
def Miss {D : Nat} (F : AlignedReadout D) (target : Nat → Bool) (s i : Nat) : Prop :=
  cell (s+i) 0 = false ∧ F (aligned D (s+i)) ≠ target (s+i) ∧
  ¬Determined i cell (s+i)

/-- Finite, with no periodicity premise. Matching the target through u−1
and the centre through u already forces a missed prediction at one start. -/
theorem clash {D n t u : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (lt : t < u) (first : Match t u n)
    (c : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    {target : Nat → Bool} (e : ∀ i < u, target (t+i) = target (u+i)) :
    ∃ i, n ≤ i ∧ i < u ∧ (Miss F target t i ∨ Miss F target u i) := by
  obtain ⟨i,hi,dep,white,_,west,tri⟩ := witnessPatch t u (n+1) lt c first
  have patch : SamePatch i cell (t+i) cell (u+i) := by
    refine ⟨fun s hs d hd => ?_,?_⟩
    · rw [show t+i-s=t+(i-s) by omega,show u+i-s=u+(i-s) by omega]
      exact tri (i-s) d (by omega)
    · rw [Nat.add_assoc, Nat.add_assoc]; exact c _ (by omega)
  have diff : cell (t+i) (-1) ≠ cell (u+i) (-1) := west 1 (by decide) (by omega)
  have opp := separate hd loss (by omega) (by omega) (by omega) patch white diff
  refine ⟨i,by omega,hi,?_⟩
  by_cases q : F (aligned D (t+i)) = target (t+i)
  · right
    exact ⟨(c i (by omega)).symm.trans white,
      fun r => opp (q.trans ((e i hi).trans r.symm)),
      fun h => diff (h.sound orbit_cell orbit_cell patch.symm (by omega)).symm⟩
  · left
    exact ⟨white,q,fun h => diff (h.sound orbit_cell orbit_cell patch (by omega))⟩

/-- All clean launches on a given phase have distinct n-tick W words.
The same argument works for a target that repeats just on this window. -/
theorem restartBound {D A B P n K : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (hp : 0 < P) (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    {target : Nat → Bool} (clock : ∀ t ≥ A, t+P < 2*B → target (t+P) = target t)
    (cap : Cap A P n K)
    (starts : List Nat) (inc : starts.Pairwise (· < ·))
    (domain : ∀ t ∈ starts, A ≤ t ∧ t < B)
    (clean : ∀ t ∈ starts, ∀ i, n ≤ i → i < B → ¬Miss F target t i) :
    starts.length ≤ P*K := by
  let part := fun r => starts.filter (fun t => decide ((t-A)%P = r))
  have each (r : Nat) : (part r).length ≤ K := by
    apply Nat.le_of_not_lt
    intro lg
    let a := fun j => ((part r).getD j 0 - A) / P
    obtain ⟨i,j,ij,hj,eq⟩ := cap (A+r) (by omega) (Nat.one_dvd _) a
    have pos (k : Nat) (hk : k < (part r).length) :
        (part r)[k] = A+r+a k*P ∧ A+r+a k*P ∈ starts := by
      obtain ⟨mem,hr⟩ := List.mem_filter.mp (List.getElem_mem (l:=part r) hk)
      have h := (domain _ mem).1
      have re : ((part r)[k]-A)%P = r := of_decide_eq_true hr
      have f : (part r)[k] = A+r+a k*P := by
        simp only [a,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
        rw [Nat.mul_comm]
        have := Nat.mod_add_div ((part r)[k]-A) P
        omega
      exact ⟨f,f ▸ mem⟩
    have ord : (part r).Pairwise (· < ·) := inc.filter _
    have sl := List.pairwise_iff_getElem.mp ord
    have lt := sl i j (by omega) (by omega) ij
    obtain ⟨xi,mi⟩ := pos i (by omega)
    obtain ⟨xj,mj⟩ := pos j (by omega)
    rw [xi,xj] at lt
    have ce (k : Nat) : cell (A+r+a i*P+k) 0 = cell (A+r+a j*P+k) 0 := by
      rw [Nat.add_right_comm (A+r) _ k,Nat.add_right_comm (A+r) (a j*P) k,
        periodic_mul (f:=fun t => cell t 0) per (a i) _ (by omega),
        periodic_mul (f:=fun t => cell t 0) per (a j) _ (by omega)]
    have bound := (domain _ mj).2
    have te (k : Nat) (hk : k < A+r+a j*P) :
        target (A+r+a i*P+k) = target (A+r+a j*P+k) := by
      have go (g : Nat) (hg : A+r+g*P < B) :
          target (A+r+g*P+k) = target (A+r+k) := by
        induction g with
        | zero => simp
        | succ g ih =>
          rw [Nat.succ_mul,← Nat.add_assoc] at hg ⊢
          rw [Nat.add_right_comm (A+r+g*P),clock _ (by omega) (by omega), ih (by omega)]
      exact (go _ (by omega)).trans (go _ bound).symm
    obtain ⟨k,hk,kb,bad⟩ := clash hd loss deep lt eq (fun t _ => ce t) te
    exact bad.elim (clean _ mi k hk (by omega)) (clean _ mj k hk (by omega))
  have sub : starts ⊆ (List.range P).flatMap part := by
    intro t mem
    exact List.mem_flatMap.mpr ⟨(t-A)%P,List.mem_range.mpr (Nat.mod_lt _ hp),
      List.mem_filter.mpr ⟨mem,by simp⟩⟩
  have nod : starts.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) inc
  have total (l : List Nat) : (l.flatMap part).length ≤ l.length*K := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := each a
      omega
  exact Nat.le_trans (nod.length_le_of_subset sub) (by simpa using total (List.range P))

/-- Total charges in the half-open time window [lo, hi). -/
def bill (price : Nat → Nat) (lo hi : Nat) :=
  ((List.range' lo (hi-lo)).map price).sum

/-- A price at t pays one unit per possible spoiled launch.
No assumption on how prices vary with t is required. -/
def Pays {D : Nat} (F : AlignedReadout D) (target : Nat → Bool)
    (A B n : Nat) (price : Nat → Nat) :=
  ∀ s i, A ≤ s → s < B → n ≤ i → i < B →
    Miss F target s i → i-n < price (s+i)

/-- Charge backward intervals to dates just once. At most PK launches
are clean. A local cutoff U is allowed if all relevant misses precede it. -/
theorem charge {D A B P n K : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (hp : 0 < P) (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    {target : Nat → Bool} (clock : ∀ t ≥ A, t+P < 2*B → target (t+P) = target t)
    (cap : Cap A P n K)
    {price : Nat → Nat} (pay : Pays F target A B n price)
    {b U : Nat} (hb : b ≤ B)
    (stop : ∀ s i, A ≤ s → s < b → n ≤ i → i < B → Miss F target s i → s+i < U) :
    b ≤ A+P*K+bill price (A+n) U := by
  let all := List.range' A (b-A)
  let pre := fun t => (List.range (price t)).map (fun j => t-n-j)
  let dates := List.range' (A+n) (U-(A+n))
  let charged := dates.flatMap pre
  let good := all.filter (fun s => decide (s ∉ charged))
  have info {s : Nat} (h : s ∈ good) : A ≤ s ∧ s < b ∧ s ∉ charged := by
    obtain ⟨m,e⟩ := List.mem_filter.mp h
    obtain ⟨j,hj,q⟩ := List.mem_range'.mp m
    rw [Nat.one_mul] at q
    exact ⟨by omega,by omega,of_decide_eq_true e⟩
  have clean : ∀ s ∈ good, ∀ i, n ≤ i → i < B → ¬Miss F target s i := by
    intro s hs i lo hi bad
    obtain ⟨l,h,no⟩ := info hs
    have u := stop s i l h lo hi bad
    apply no
    apply List.mem_flatMap.mpr
    refine ⟨s+i,List.mem_range'.mpr ⟨s+i-(A+n),by omega,by rw [Nat.one_mul]; omega⟩,?_⟩
    exact List.mem_map.mpr ⟨i-n,List.mem_range.mpr (pay s i l (by omega) lo hi bad),by omega⟩
  have num := restartBound hd loss deep hp per clock cap good
    ((List.pairwise_lt_range' 1).filter _) (fun s h => by have := info h; omega) clean
  have sub : all ⊆ good ++ charged := by
    intro t ht
    apply List.mem_append.mpr
    by_cases q : t ∈ charged
    · exact .inr q
    · exact .inl (List.mem_filter.mpr ⟨ht,by simp [q]⟩)
  have size := (List.nodup_range' 1).length_le_of_subset sub
  have cost : charged.length = bill price (A+n) U := by
    simp only [charged,dates,List.length_flatMap,pre,List.length_map,List.length_range,bill]
  rw [List.length_append,cost] at size
  simp only [List.length_range'] at size
  omega

/-- A finite tail bound. The phase vocabulary is paid once, not once per miss. -/
theorem halfBill {D A B P n K : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (hp : 0 < P) (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    {target : Nat → Bool} (clock : ∀ t ≥ A, t+P < 2*B → target (t+P) = target t)
    (cap : Cap A P n K)
    {price : Nat → Nat} (pay : Pays F target A B n price) :
    B ≤ A+P*K+bill price (A+n) (2*B) :=
  charge hd loss deep hp per clock cap pay (Nat.le_refl _) (by intros; omega)

theorem bill_split (price : Nat → Nat) {a b c : Nat} (l : a ≤ b) (r : b ≤ c) :
    bill price a c = bill price a b + bill price b c := by
  unfold bill
  rw [show c-a=b-a+(c-b) by omega,← List.range'_append_1,
    show a+(b-a)=b by omega,List.map_append,List.sum_append]

theorem bill_mono_add (price : Nat → Nat) {lo mid t : Nat} (l : lo ≤ mid) (r : mid ≤ t) :
    bill price lo mid + price t ≤ bill price lo (t+1) := by
  rw [bill_split price (a:=lo) (b:=t) (c:=t+1) (by omega) (by omega),bill_split price l r]
  have e : bill price t (t+1) = price t := by
    simp [bill]
  omega

/-- Somewhere between B and 2B the running total already reaches one
unit per tick, up to the initial age, vocabulary and startup allowance.
If the budget at B is too small, the next covering interval repairs it. -/
theorem peakBill {D A B P n K : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (hp : 0 < P) (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    {target : Nat → Bool} (clock : ∀ t ≥ A, t+P < 2*B → target (t+P) = target t)
    (cap : Cap A P n K)
    {price : Nat → Nat} (pay : Pays F target A B n price) :
    ∃ Y, B ≤ Y ∧ Y ≤ 2*B ∧ Y ≤ A+P*K+n+bill price (A+n) Y := by
  by_cases ok : B ≤ A+P*K+n+bill price (A+n) B
  · exact ⟨B,by omega,by omega,ok⟩
  apply Classical.byContradiction
  intro no
  let b := A+P*K+bill price (A+n) B+1
  have st : ∀ s i, A ≤ s → s < b → n ≤ i → i < B → Miss F target s i → s+i < B := by
    intro s i l h m r miss
    by_cases early : s+i < B
    · exact early
    have p := pay s i l (by unfold b at h; omega) m r miss
    have g := bill_mono_add price (lo:=A+n) (mid:=B) (t:=s+i) (by omega) (by omega)
    apply False.elim
    apply no
    unfold b at h
    exact ⟨s+i+1,by omega,by omega,by omega⟩
  have z := charge hd loss deep hp per clock cap pay (b:=b) (by unfold b; omega) st
  unfold b at z
  omega

end Full
end Ruliology.CellularAutomata.Rule30DiagonalReversal
