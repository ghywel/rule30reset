import Shell
import Ruliology.CellularAutomata.Rule30SourceTransitions

/-! A local certificate of a break in alternation, and a bound for the imbalance. -/
namespace PhaseTwo.Breaks
open PhaseTwo.Reader PhaseTwo.Reader.Cmd PhaseTwo.Five
open Ruliology.CellularAutomata Rule30Prize Rule30Jen Rule30DilationAndHigherMoments
open Rule30SourceDensityRegion

/-- The five words K, 00, 11, 0F1 and 1F0. An endpoint is counted once. -/
def hit (a b c : Cmd) : Bool :=
  match c with
  | keep => true
  | toggle => false
  | forceBit x =>
    match b with
    | forceBit y => x == y
    | keep => false
    | toggle => match a with
      | forceBit z => x != z
      | _ => false

def event (q : Nat → Int) (t : Nat) :=
  hit (mid (q (t-2))) (mid (q (t-1))) (mid (q t))

/-- A hit forces equal colours. Conversely, an equal pair which is not
marked itself has a K one or two ticks back. -/
theorem sandwich {q : Nat → Int} (ok : FiveFits q) (t : Nat) (ht : 7 ≤ t) :
    (event q t = true → center t = center (t-1)) ∧
    (center t = center (t-1) → event q t = true ∨
      mid (q (t-1)) = keep ∨ mid (q (t-2)) = keep) := by
  have localLaw : ∀ (a b c : Cmd) (u : Bool), (a = toggle → hard b) →
      let v := run b (run a u)
      (hit a b c = true → run c v = v) ∧
      (run c v = v → hit a b c = true ∨ b = keep ∨ a = keep) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide +revert +kernel
  have f := (tracks ok).1
  have h := f.after (t-2) (by omega)
  rw [show t-2+1=t-1 by omega] at h
  unfold event
  rw [f.step t (by omega),f.step (t-1) (by omega),show t-1-1=t-2 by omega,f.step (t-2) (by omega)]
  exact localLaw _ _ _ _ h

theorem period_two_iff {q : Nat → Int} (ok : FiveFits q) :
    (∃ T, ∀ t, T ≤ t → center (t+2) = center t) ↔
    ∃ T, ∀ t, T ≤ t → event q t = false := by
  have equiv : (∃ T, ∀ t, T ≤ t → center (t+2) = center t) ↔ Alternates center := by
    exact (singleton_middle_bounded_iff_period_two (-1)).symm.trans
      (bounded_iff_alternates (u:=cell) (fun _ _=>rfl) (-1))
  rw [equiv]
  constructor
  · rintro ⟨T,alt⟩
    refine ⟨T+7,?_⟩
    intro t ht
    cases e : event q t with
    | false => rfl
    | true =>
      have h := alt (t-1) (by omega)
      rw [show t-1+1=t by omega,(sandwich ok t (by omega)).1 e] at h
      cases z : center (t-1) <;> simp [z] at h
  · rintro ⟨T,h⟩
    refine ⟨T+7,?_⟩
    intro t ht
    have ne : center (t+1) ≠ center t := by
      intro eq
      rcases (sandwich ok (t+1) (by omega)).2 eq with z|z|z
      · rw [h _ (by omega)] at z; contradiction
      · have v := h (t+1-1) (by omega)
        unfold event at v
        rw [z] at v; contradiction
      · have v := h (t+1-2) (by omega)
        unfold event at v
        rw [z] at v; contradiction
    cases l : center (t+1) <;> cases r : center t <;> simp [l,r] at *

def count (q : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 => count q n + (if event q n then 1 else 0)

private theorem keep_hit {q : Nat → Int} {t : Nat} (e : mid (q t) = keep) :
    event q t = true := by unfold event; rw [e]; rfl

/-- A sparse set of marked endpoints implies balance. No hypothesis
about the relative number of black and white forced instructions. -/
theorem imbalance {q : Nat → Int} (ok : FiveFits q) (n : Nat) :
    (centerDiscDm n).natAbs ≤ 3 * count q n + 10 := by
  have work : ∀ t, 7 ≤ t →
      (traceDiscDm center (t+1) + traceDiscDm center t).natAbs ≤
      2*(count q (t+1) + count q t + count q (t-1))+15 := by
    intro t ht
    induction ht with
    | refl =>
      have p := traceDiscDm_natAbs_le center (7+1)
      have u := traceDiscDm_natAbs_le center 7
      exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
    | @step t ht ih =>
      change 7 ≤ t at ht
      have step := (sandwich ok (t+1) (by omega)).2
      have e1 : traceDiscDm center (t+1) = traceDiscDm center t + spinValDm (center t) := rfl
      have e2 : traceDiscDm center (t+2) = traceDiscDm center (t+1) + spinValDm (center (t+1)) := rfl
      have c0 : count q t = count q (t-1) + (if event q (t-1) then 1 else 0) := by
        conv => lhs; rw [show t = t-1+1 by omega,count]
      have c1 : count q (t+1) = count q t + (if event q t then 1 else 0) := rfl
      have c2 : count q (t+2) = count q (t+1) + (if event q (t+1) then 1 else 0) := rfl
      have gap : center (t+1) = center t → count q (t+2) ≥ count q (t-1)+1 := by
        intro eq
        rcases step eq with z|z|z
        · rw [z] at c2; simp only [ite_true] at c2; omega
        · have r : event q t = true := keep_hit z
          rw [r] at c1; simp only [ite_true] at c1; omega
        · have r : event q (t-1) = true := by
            rw [show t+1-2=t-1 by omega] at z
            exact keep_hit z
          rw [r] at c0; simp only [ite_true] at c0; omega
      have step' : traceDiscDm center (t+2) + traceDiscDm center (t+1) =
          (traceDiscDm center (t+1) + traceDiscDm center t) +
          (spinValDm (center (t+1)) + spinValDm (center t)) := by omega
      change (traceDiscDm center (t+2) + traceDiscDm center (t+1)).natAbs ≤
        2*(count q (t+2) + count q (t+1) + count q t) + 15
      rw [step']
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      cases l : center (t+1) <;> cases r : center t <;> simp [l,r,spinValDm] at gap ⊢ <;> omega
  by_cases h : 7 ≤ n
  · have a := work n h
    have l : traceDiscDm center (n+1) = traceDiscDm center n + spinValDm (center n) := rfl
    have r : count q n = count q (n-1) + (if event q (n-1) then 1 else 0) := by
      conv => lhs; rw [show n = n-1+1 by omega,count]
    rw [count] at a
    have eq : 2 * traceDiscDm center n =
        (traceDiscDm center (n+1)+traceDiscDm center n) - spinValDm (center n) := by omega
    have tri := Int.natAbs_add_le (traceDiscDm center (n+1)+traceDiscDm center n) (-(spinValDm (center n)))
    rw [←Int.sub_eq_add_neg, ←eq, Int.natAbs_mul, Int.natAbs_neg] at tri
    have sc : (spinValDm (center n)).natAbs = 1 := by cases center n <;> rfl
    rw [sc,show (2:Int).natAbs = 2 by rfl] at tri
    have inc : (if event q n then 1 else 0 : Nat) ≤ 1 := by split <;> decide
    unfold centerDiscDm
    omega
  · have l := traceDiscDm_natAbs_le center n
    unfold centerDiscDm
    omega

def Sparse (q : Nat → Int) :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * count q n ≤ n

theorem sparse_balance {q : Nat → Int} (ok : FiveFits q) (h : Sparse q) : Problem2 := by
  intro k hk
  obtain ⟨N,hn⟩ := h (6*k) (by omega)
  refine ⟨N+20*k,?_⟩
  intro n l
  have z := Nat.mul_le_mul_left (2*k) (imbalance ok n)
  rw [centerDiscDm_eq_prize, Nat.mul_add, ← Nat.mul_assoc, show 2*k*3=6*k by omega] at z
  rw [Nat.mul_assoc 2 k] at z
  have := hn n (by omega)
  omega

#print axioms sandwich
#print axioms period_two_iff
#print axioms imbalance
#print axioms sparse_balance

def Cofinal (q : Nat → Int) := ∀ N, ∃ t, N ≤ t ∧ event q t = true

private theorem mono (q : Nat → Int) {a b : Nat} (h : a ≤ b) :
    count q a ≤ count q b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count]; omega

/-- A recurrent equal pair under a proposed period forces one hit in
every subsequent block of length 3p, measured from that pair. -/
theorem periodic_growth {q : Nat → Int} (ok : FiveFits q)
    {T p t : Nat} (hp : 0 < p) (per : ∀ j, T ≤ j → center (j+p) = center j)
    (ht : T+7 ≤ t) (hit0 : event q t = true) :
    ∀ m, m ≤ count q (t+m*(3*p)+1) := by
  have initial := (sandwich ok t (by omega)).1 hit0
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    let u := t + m*(3*p)
    let v := u + 3*p
    have eq : center v = center (v-1) := by
      have idx : v = t+((m+1)*3)*p := by
        dsimp [v,u]; rw [Nat.mul_assoc (m+1) 3 p,Nat.succ_mul m (3*p)]; omega
      rw [idx,show t+(m+1)*3*p-1=t-1+(m+1)*3*p by omega,
        periodic_mul per _ t (by omega),periodic_mul per _ (t-1) (by omega)]
      exact initial
    have hvt : t+3 ≤ v := by dsimp [v,u]; omega
    have huv : u+3 ≤ v := by dsimp [v]; omega
    have one : ∃ i, u < i ∧ i ≤ v ∧ event q i = true := by
      rcases (sandwich ok v (by omega)).2 eq with a|a|a
      · exact ⟨v,by omega,by omega,a⟩
      · exact ⟨v-1,by omega,by omega,keep_hit a⟩
      · exact ⟨v-2,by omega,by omega,keep_hit a⟩
    obtain ⟨i,l,h,z⟩ := one
    change m ≤ count q (u+1) at ih
    have a := mono q (a:=u+1) (b:=i) (by omega)
    have b := mono q (a:=i+1) (b:=v+1) (by omega)
    rw [count,z] at b
    rw [Nat.succ_mul m (3*p),←Nat.add_assoc]
    change m.succ ≤ count q (v+1)
    simp only [ite_true] at b
    omega

/-- A sufficient simultaneous criterion. No sparsity assumption is
known for the seed. -/
theorem both {q : Nat → Int} (ok : FiveFits q) (rare : Sparse q) (inf : Cofinal q) :
    Problem1 ∧ Problem2 := by
  refine ⟨?_,sparse_balance ok rare⟩
  rintro ⟨T,p,hp,per⟩
  obtain ⟨t,l,e⟩ := inf (T+7)
  obtain ⟨N,h⟩ := rare (3*p+1) (by omega)
  let m := N+t+2
  have lower := periodic_growth ok hp per l e m
  have bound := h (t+m*(3*p)+1) (by
    have b : m*1 ≤ m*(3*p) := Nat.mul_le_mul_left m (by omega)
    unfold m at *; omega)
  have d := Nat.le_trans (Nat.mul_le_mul_left (3*p+1) lower) bound
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (3*p)] at d
  unfold m at d
  omega

#print axioms both
