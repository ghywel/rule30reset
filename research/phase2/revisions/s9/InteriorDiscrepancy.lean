import Rule30RealDensityRegion
import Mathlib.Tactic

/-! Bounded prefix discrepancy at every interior point of the Rule 30
density pentagon, with an arbitrary prescribed nonnegative half-row. -/
namespace Rule30InteriorDiscrepancy

open Ruliology.CellularAutomata Rule30SourceDensityRegion Rule30DensityControl Rule30Realization
open Rule30RealDensityRegion
open Rule30SourceObservables (count source bit)

private def obs (b : Bool) (u : History) (t : Nat) : Bool :=
  if b then source (u t 0) (u t 1) else u t 0

private def qty (b : Bool) (u : History) (n : Nat) : ℝ := (count (obs b u) n : ℤ)

private theorem count_range (f : Nat→Bool) (n : Nat) : 0≤count f n ∧ count f n≤(n:Int) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := Rule30SourceObservables.bit_bounds (f n)
    rw [count,Int.natCast_succ];omega

private theorem same_count (f g : Nat→Bool) (n : Nat) (h : ∀ i,i<n→f i=g i) : count f n=count g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,count,ih (fun i hi=>h i (by omega)),h n (by omega)]

private structure State (B : ℝ) where
  row : Row
  error : Bool → ℝ
  bound : ∀ b, |error b|≤B

private theorem fixed_block (c a δ : ℝ) (hδ : 0<δ)
    (room : ∀ v w : ℝ, |v-c|≤δ → |w-a|≤δ → InPentagon v w)
    (T : Nat) (hp : 0<T) (size : 210000*((T:ℝ)+1) ≤ (δ*T)^2) (r : Row) :
    ∃ x : ℤ→Bool, (∀ j : Nat, evol x 0 j=r j) ∧ ∀ n : Nat,
      |(black (evol x) 0 0 n : ℝ)-c*n| ≤ δ*T+T ∧
      |(ends (evol x) 0 0 n : ℝ)-a*n| ≤ δ*T+T := by
  classical
  let q (b : Bool) := if b then a else c
  let B := δ*T
  have tPos : (0:ℝ)<T := by exact_mod_cast hp
  have nonneg : 0≤B := mul_nonneg hδ.le tPos.le
  have rates (b : Bool) : 0≤q b ∧ q b≤1 := by
    obtain ⟨h₁,h₂,_,_,h₅⟩ := room c a (by simpa using hδ.le) (by simpa using hδ.le)
    cases b <;> dsimp [q] <;> constructor <;> linarith
  have extend (s : State B) : ∃ (x : ℤ→Bool) (s' : State B),
      (∀ j : Nat, evol x 0 j=s.row j) ∧ (∀ j : Nat, s'.row j=evol x T j) ∧
      ∀ b, s'.error b=s.error b+qty b (evol x) T-q b*T := by
    let y b := q b - s.error b/T
    have close (b : Bool) : |y b-q b|≤δ := by
      rw [show y b-q b= -(s.error b/T) by dsimp [y]; ring,abs_neg,abs_div,abs_of_pos tPos]
      exact (div_le_iff₀ tPos).mpr (s.bound b)
    obtain ⟨x,hx,est⟩ := quantitative_realization (room (y false) (y true) (close false) (close true)) s.row
    have h (b : Bool) : (qty b (evol x) T - y b*T)^2 ≤ 210000*((T:ℝ)+1) := by
      cases b
      · change ((count (fun t=>evol x t 0) T : ℝ)-y false*T)^2 ≤ _
        simpa [black] using (est T).1
      · change ((count (fun t=>source (evol x t 0) (evol x t 1)) T : ℝ)-y true*T)^2 ≤ _
        simpa [ends] using (est T).2
    let e b := s.error b + qty b (evol x) T - q b*T
    have bounded (b : Bool) : |e b|≤B := by
      have identity : e b=qty b (evol x) T-y b*T := by
        dsimp [e,y];field_simp;ring
      have hh := (h b).trans size
      rw [← identity] at hh
      exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg nonneg)
    exact ⟨x,⟨fun j => evol x T j,e,bounded⟩,hx,fun _=>rfl,fun _=>rfl⟩
  choose orbit nextState initial finalRow finalError using extend
  let first : State B := ⟨r,fun _=>0,fun _=> by simpa using nonneg⟩
  let st : Nat→State B := Nat.rec first (fun _ s=>nextState s)
  let U (k t : Nat) := evol (orbit (st k)) t
  have enter (k j : Nat) : U k 0 j=(st k).row j := initial _ j
  have seam (k j : Nat) : U (k+1) 0 j=U k T j := (enter (k+1) j).trans (finalRow (st k) j)
  let stream (n : Nat) : Row := fun j => U (n/T) (n%T) j
  have slice (k h : Nat) (lt : h<T) (j : Nat) : stream (k*T+h) j=U k h j := by
    simp [stream,Nat.add_comm (k*T) h,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  have whole (k h : Nat) (le : h≤T) (j : Nat) : stream (k*T+h) j=U k h j := by
    rcases eq_or_lt_of_le le with eq|lt
    · subst h;rw [← Nat.succ_mul]
      simpa using (slice (k+1) 0 hp j).trans (seam k j)
    · exact slice k h lt j
  have phys (n : Nat) : OpenStep (stream n) (stream (n+1)) := by
    intro j
    let k := n/T
    let h := n%T
    have split : k*T+h=n := by simpa [k,h,Nat.mul_comm] using Nat.div_add_mod n T
    have lt : h<T := Nat.mod_lt _ hp
    rw [← split,show k*T+h+1=k*T+(h+1) by omega,whole k (h+1) (by omega),
      slice k h lt,slice k h lt,slice k h lt]
    change _ = _
    simp only [U,evol,Int.natCast_succ,Int.add_sub_cancel]
  obtain ⟨x,realize⟩ := realize_stream stream phys
  have init (j : Nat) : evol x 0 j=r j := by
    rw [realize];simpa [st,first] using (slice 0 0 hp j).trans (enter 0 j)
  have segment (k h : Nat) (le : h≤T) (b : Bool) :
      qty b (evol x) (k*T+h) = qty b (evol x) (k*T) + qty b (U k) h := by
    have eq := same_count (fun i => obs b (evol x) (k*T+i)) (obs b (U k)) h (fun i hi => by
      have at0 := (realize (k*T+i) 0).trans (slice k i (by omega) 0)
      have at1 := (realize (k*T+i) 1).trans (slice k i (by omega) 1)
      cases b <;> simp [obs] <;> simp_all)
    unfold qty
    rw [Rule30SourceObservables.count_add,eq,Int.cast_add]
  have endpoint (k : Nat) (b : Bool) :
      qty b (evol x) (k*T)-q b*(k*T:Nat)=(st k).error b := by
    induction k with
    | zero => simp [st,first,qty,count]
    | succ k ih =>
      rw [Nat.succ_mul,segment k T (by omega)]
      have next := finalError (st k) b
      change (st (k+1)).error b = (st k).error b + qty b (U k) T - q b*T at next
      rw [Nat.cast_add,mul_add,next]
      linarith
  have every (n : Nat) (b : Bool) : |qty b (evol x) n - q b*n| ≤ B+T := by
    let k := n/T
    let h := n%T
    have split : k*T+h=n := by simpa [k,h,Nat.mul_comm] using Nat.div_add_mod n T
    have lt : h<T := Nat.mod_lt _ hp
    have cnt : 0 ≤ qty b (U k) h ∧ qty b (U k) h≤h := by
      rcases count_range (obs b (U k)) h with ⟨lo,hi⟩
      unfold qty
      exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
    have expect : 0≤q b*h ∧ q b*h≤h :=
      ⟨mul_nonneg (rates b).1 (by positivity),mul_le_of_le_one_left (by positivity) (rates b).2⟩
    have old := abs_le.mp ((st k).bound b)
    have pre := endpoint k b
    rw [←split,segment k h lt.le,Nat.cast_add,mul_add]
    have hT : (h:ℝ)≤T := by exact_mod_cast lt.le
    apply abs_le.mpr;constructor <;> linarith [pre,old.1,old.2,cnt.1,cnt.2,expect.1,expect.2]
  refine ⟨x,init,fun n=>⟨?_,?_⟩⟩
  · have e := every n false
    change |(count (fun t => evol x t 0) n : ℝ)-c*n|≤_ at e
    simpa [black,B] using e
  · have e := every n true
    change |(count (fun t => source (evol x t 0) (evol x t 1)) n : ℝ)-a*n|≤_ at e
    simpa [ends,B] using e

/-- At every interior point one real error bound works for all prefix lengths,
both observables, and every prescribed nonnegative initial half-row. -/
theorem bounded_interior (c a δ : ℝ) (hδ : 0<δ)
    (room : ∀ v w : ℝ, |v-c|≤δ → |w-a|≤δ → InPentagon v w) :
    ∃ K : ℝ, ∀ r : Row, ∃ x : ℤ→Bool, (∀ j : Nat, evol x 0 j=r j) ∧
      ∀ n : Nat, |(black (evol x) 0 0 n : ℝ)-c*n| ≤ K ∧ |(ends (evol x) 0 0 n : ℝ)-a*n| ≤ K := by
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (420000 / δ^2))
  have hc : (1:ℝ)<T := lt_of_le_of_lt (le_max_left _ _) hT
  have dpos : 0<δ^2 := sq_pos_of_pos hδ
  have ht := (div_lt_iff₀ dpos).mp (lt_of_le_of_lt (le_max_right _ _) hT)
  have big := mul_le_mul_of_nonneg_right ht.le (by positivity : 0≤(T:ℝ))
  refine ⟨δ*T+T,fun r=>fixed_block c a δ hδ room T (by exact_mod_cast (lt_trans zero_lt_one hc)) ?_ r⟩
  nlinarith

end Rule30InteriorDiscrepancy
