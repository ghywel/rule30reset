module

public import Budget

/-!
# Periodic replacement costs at least one extra tick per tick along a subsequence

Measure only the excess above a free logarithmic allowance. The price may
be unbounded and may be concentrated on a set of density zero.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen
namespace Full

/-- At bad dates assign a memory above the age to allow arbitrary corruption. -/
def Kept {D : Nat} (F : AlignedReadout D) (N : Nat) (memory : Nat → Nat)
    (label : Nat → Bool) : Prop :=
  ∀ t ≥ N, memory t ≤ t → cell t 0 = false → ¬Determined (memory t) cell t →
    F (aligned D t) = label t

/-- Only the costs at disagreements with the target on white dates matter. -/
theorem payExcess {D A B n : Nat} {F : AlignedReadout D}
    {target : Nat → Bool} {memory price : Nat → Nat}
    (keep : Kept F A memory target)
    (cost : ∀ t ≥ A+n, t < 2*B → cell t 0 = false → F (aligned D t) ≠ target t →
      memory t ≤ n + price t) :
    Pays F target A B n price := by
  intro s i lo hi depth late miss
  obtain ⟨white,bad,openAt⟩ := miss
  have g := cost (s+i) (by omega) (by omega) white bad
  have big : i < memory (s+i) := by
    apply Nat.lt_of_not_le
    exact fun h => bad (keep _ (by omega) (by omega) white
      (fun j => openAt (j.mono h (by omega))))
  omega

private theorem total (price : Nat → Nat) (a y : Nat) :
    bill price a y ≤ bill price 0 y := by
  by_cases h : a ≤ y
  · rw [bill_split price (Nat.zero_le a) h]
    exact Nat.le_add_left _ _
  · simp [bill,show y-a=0 by omega]

/-- No restriction on individual spikes. The prefix average is eventually
at most (q−1)/q for some positive denominator q. -/
def Small (price : Nat → Nat) : Prop :=
  ∃ q N : Nat, 0 < q ∧ ∀ y ≥ N, q * bill price 0 y + y ≤ q*y

/-- An excess obstruction at a single scale. The target need only follow
its clock through the comparison window. -/
theorem expensive {D A B P n K q : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (deep : D-1 ≤ n)
    (hp : 0 < P) (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    {target : Nat → Bool} (clock : ∀ t ≥ A, t+P < 2*B → target (t+P) = target t)
    (cap : Cap A P n K)
    {price memory : Nat → Nat} (keep : Kept F A memory target)
    (cost : ∀ t ≥ A+n, t < 2*B → cell t 0 = false → F (aligned D t) ≠ target t →
      memory t ≤ n + price t)
    (room : q*(A+P*K+n) < B) :
    ∃ y, B ≤ y ∧ y ≤ 2*B ∧ q*y < q * bill price 0 y + y := by
  obtain ⟨y,lo,hi,e⟩ := peakBill hd loss deep hp per clock cap (payExcess keep cost)
  have f := Nat.mul_le_mul_left q (Nat.le_trans e
    (Nat.add_le_add_left (total price (A+n) y) _))
  rw [Nat.mul_add] at f
  exact ⟨y,lo,hi,by omega⟩

/-- Any phase vocabulary bounds at arbitrarily large widths,
with one free bit's worth of slack per block, give the average result. -/
theorem blockExcess {D N a b H C : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F) (ha : 0 < a) (hb : 2 ≤ b)
    (cover : ∀ A P, N ≤ A → 0 < P → (∀ t ≥ A, cell (t+P) 0 = cell t 0) →
      ∃ S ≥ A, ∀ m, 0 < m → Cap S P (a*b*m) (C*2^((b-1)*m)))
    {target : Nat → Bool} {price memory : Nat → Nat}
    (keep : Kept F N memory target)
    (cost : ∀ t ≥ N, cell t 0 = false → F (aligned D t) ≠ target t →
      memory t ≤ a*t.log2 + H + price t)
    (small : Small price)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬EventuallyPeriodic target := by
  intro bad
  obtain ⟨q,U,hq,bound⟩ := small
  obtain ⟨T,P,hp,per,clk⟩ := common_period ep bad
  obtain ⟨S,hs,cap⟩ := cover (T+N) P (by omega) hp (fun t h => per t (by omega))
  let c := S+P*C+a*b
  let r := q*c+U+1
  let m := r+H+D
  let k := (b-1)*m
  let B := 2^(k+r)
  have h1 : 0 < r := by unfold r; omega
  have mh : 0 < m := by unfold m; omega
  have fit : b*m = k+m := by
    unfold k
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  have msmall : m ≤ 2^k := by
    have h := Nat.mul_le_mul_right m (show 1 ≤ b-1 by omega)
    rw [Nat.one_mul] at h
    exact Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self)
  have scale : a*b*m = a*(k+r)+a*(H+D) := by
    rw [Nat.mul_assoc,fit,← Nat.mul_add]
    congr 1
    unfold m
    omega
  have spare := Nat.le_mul_of_pos_left (H+D) ha
  have room : q*(S+P*(C*2^k)+a*b*m) < B := by
    have h : S+P*(C*2^k)+a*b*m ≤ c*2^k := by
      have low := Nat.le_mul_of_pos_right S (Nat.pow_pos (by decide) : 0 < 2^k)
      have high := Nat.mul_le_mul_left (a*b) msmall
      unfold c
      rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc P C]
      omega
    have f : q*c < 2^r := Nat.lt_trans (by unfold r; omega) Nat.lt_two_pow_self
    have g := Nat.mul_lt_mul_of_pos_right f (Nat.pow_pos (by decide) : 0 < 2^k)
    rw [Nat.mul_comm (2^r),← Nat.pow_add] at g
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q h) (by rw [← Nat.mul_assoc]; exact g)
  have mem : Kept F S memory target := fun t ht => keep t (by omega)
  have budget : ∀ t ≥ S+a*b*m, t < 2*B → cell t 0 = false →
      F (aligned D t) ≠ target t → memory t ≤ a*b*m + price t := by
    intro t ht hu white opp
    have lt : t.log2 ≤ k+r := by
      by_cases z : t = 0
      · simp [z]
      · have h := (Nat.log2_lt z (k:=k+r+1)).mpr
            (by rw [Nat.pow_succ,Nat.mul_comm]; exact hu)
        omega
    have v := Nat.mul_le_mul_left a lt
    have h := cost t (by omega) white opp
    omega
  obtain ⟨y,lo,_,big⟩ := expensive hd loss (by omega) hp (fun t h => per t (by omega))
    (fun t h _ => clk t (by omega)) (cap m mh) mem budget room
  have u : U < B := Nat.lt_trans (show U < k+r by unfold r; omega) Nat.lt_two_pow_self
  exact Nat.not_le_of_lt big (bound y (by omega))

private theorem eachBlock {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (s : Nat) (hs : T ≤ s) :
    ((List.range (p+1)).filter fun j => !cell (s+j) 0).length ≤ p := by
  have l := List.length_filter_le (fun i => !cell (s+i) 0) (List.range (p+1))
  apply Nat.le_of_not_lt
  intro full
  have eq : ((List.range (p+1)).filter fun i => !cell (s+i) 0).length =
      (List.range (p+1)).length := by rw [List.length_range] at *; omega
  have all := List.length_filter_eq_length_iff.mp eq
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨s,false,fun t ht => ?_⟩
  have j := Nat.mod_lt (t-s) hp
  have w := all _ (List.mem_range.mpr (Nat.lt_succ_of_lt j))
  have hit := periodic_mul (f:=fun t => cell t 0) per ((t-s)/p) (s+(t-s)%p) (by omega)
  rw [Nat.mul_comm _ p, Nat.add_assoc,Nat.mod_add_div,show s+(t-s)=t by omega] at hit
  simpa [hit] using w

private theorem allBlocks {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (s : Nat) (hs : T ≤ s) (m : Nat) :
    ((List.range ((p+1)*m)).filter fun j => !cell (s+j) 0).length ≤ p*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add,List.filter_append,List.length_append,
      List.filter_map,List.length_map,Nat.mul_succ]
    apply Nat.add_le_add ih
    simpa only [Function.comp_def,Nat.add_assoc] using
      eachBlock hp per (s+(p+1)*m) (by omega)

/-- The extension of S49 available with its original imports.
The decoder may spend an unbounded extra amount above the ordinary
binary logarithm if its average excess stays strictly below one. -/
theorem logExcess {D N H : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Lossless F)
    {target : Nat → Bool} {price memory : Nat → Nat}
    (keep : Kept F N memory target)
    (cost : ∀ t ≥ N, cell t 0 = false → F (aligned D t) ≠ target t →
      memory t ≤ t.log2 + H + price t)
    (small : Small price)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬EventuallyPeriodic target := by
  obtain ⟨T,p,hp,per⟩ := ep
  apply blockExcess (a:=1) (b:=p+1) (C:=1) (H:=H) hd loss (by decide) (by omega) _
    keep (by simpa only [Nat.one_mul] using cost) small ⟨T,p,hp,per⟩
  intro A P _ _ c
  refine ⟨T+A,by omega,?_⟩
  intro m _
  rw [Nat.one_mul,Nat.one_mul,Nat.add_sub_cancel]
  apply maskedCap (fun t ht => c t (by omega))
  intro S h _
  simpa only [delayedPrefix,Nat.add_sub_cancel] using allBlocks hp per S (by omega) m

end Full
end Ruliology.CellularAutomata.Rule30DiagonalReversal
