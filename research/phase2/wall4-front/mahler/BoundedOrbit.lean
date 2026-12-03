import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-! Fixed-denominator realizations of a word under the real tail recurrence
3 x_t = 2 x_{t+1} + b_t, with all x_t in [0,1]. Only integer arithmetic is used. -/
namespace MahlerBoundedOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundaryBarriers

def charge (d : Nat) (b : Bool) := if b then d else 0

def Orbit (b : Nat → Bool) (m : Nat → Nat) (d : Nat) : Prop :=
  d%2=1 ∧ (∀ t, m t≤d) ∧ ∀ t, 3*m t=2*m (t+1)+charge d (b t)

/-- The numerator parity recovers the emitted bit. -/
theorem digit_parity {b m d} (o : Orbit b m d) (t : Nat) :
    b t=decide (m t%2=1) := by
  obtain ⟨odd,_,rec⟩ := o
  have eq := rec t
  cases bit : b t <;> simp [bit,charge] at eq ⊢ <;> omega

private theorem deterministic {b m d} (o : Orbit b m d) {t u : Nat} (eq : m t=m u) :
    m (t+1)=m (u+1) := by
  have same : b t=b u := by rw [digit_parity o t, digit_parity o u,eq]
  have a := o.2.2 t; have c := o.2.2 u
  rw [eq,same] at a
  omega

/-- Among d+2 successive states, two coincide. The same states and digits
then repeat for ever, with the second visit at most d+1. -/
theorem periodic_of_orbit {b m d} (o : Orbit b m d) :
    ∃ T P : Nat, 0<P ∧ T+P≤d+1 ∧
      ∀ t, T≤t → m (t+P)=m t ∧ b (t+P)=b t := by
  obtain ⟨i,j,lt,bd,hit⟩ := pigeonhole_gen (List.range (d+1)) m
    (fun t => List.mem_range.mpr (by have := o.2.1 t; omega))
  simp only [List.length_range] at bd
  have future (k : Nat) : m (i+k)=m (j+k) := by
    induction k with
    | zero => simpa using hit
    | succ k ih => exact deterministic o ih
  refine ⟨i,j-i,by omega,by omega,fun t ht => ?_⟩
  have eq := (future (t-i)).symm
  rw [show j+(t-i)=t+(j-i) by omega,show i+(t-i)=t by omega] at eq
  exact ⟨eq,by rw [digit_parity o _, digit_parity o t, eq]⟩

/-! A repeated block of length p has denominator 3^p-2^p. -/

def numerator (b : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | p+1,t => charge (3^p) (b t) + 2*numerator b p (t+1)

private theorem powers (p : Nat) : 2^p≤3^p := by
  induction p with
  | zero => decide
  | succ p ih => simp only [Nat.pow_succ]; omega

private theorem powersOdd (p : Nat) : (3^p)%2=1 := by
  induction p with
  | zero => decide
  | succ p ih => rw [Nat.pow_succ]; omega

private theorem denominator_odd (p : Nat) (pos : 0<p) : (3^p-2^p)%2=1 := by
  have := powers p; have := powersOdd p
  have even : (2^p)%2=0 := by
    cases p with
    | zero => omega
    | succ p => rw [Nat.pow_succ]; omega
  omega

private theorem bounded (b) (p t : Nat) : numerator b p t≤3^p-2^p := by
  induction p generalizing t with
  | zero => simp [numerator]
  | succ p ih =>
    have lo := powers p
    have cap := ih (t+1)
    cases bit : b t <;> simp only [numerator,bit,charge,Nat.pow_succ] <;> simp <;> omega

private theorem snoc (b) (p t : Nat) :
    numerator b (p+1) t = 3*numerator b p t+charge (2^p) (b (t+p)) := by
  induction p generalizing t with
  | zero => simp [numerator,charge]
  | succ p ih =>
    change charge (3^(p+1)) (b t)+2*numerator b (p+1) (t+1) =
      3*(charge (3^p) (b t)+2*numerator b p (t+1))+charge (2^(p+1)) (b (t+(p+1)))
    rw [ih,show t+1+p=t+(p+1) by omega,Nat.pow_succ,Nat.pow_succ]
    cases b t <;> cases b (t+(p+1)) <;> simp [charge] <;> omega

theorem orbit_of_period {b : Nat → Bool} (p : Nat) (pos : 0<p)
    (periodic : ∀ t, b (t+p)=b t) :
    Orbit b (numerator b p) (3^p-2^p) := by
  refine ⟨denominator_odd p pos,bounded b p,fun t => ?_⟩
  have eq := snoc b p t
  rw [numerator,periodic] at eq
  have le := powers p
  cases bit : b t <;> simp [bit,charge] at eq ⊢ <;> omega

private theorem prepend {b : Nat → Bool} {m d} (o : Orbit (fun t => b (t+1)) m d) :
    ∃ M, Orbit b M (3*d) := by
  let M : Nat → Nat
    | 0 => 2*m 0+charge d (b 0)
    | t+1 => 3*m t
  refine ⟨M,?_,?_,?_⟩
  · have := o.1; omega
  · intro t
    cases t with
    | zero =>
      have bd := o.2.1 0
      change 2*m 0+charge d (b 0)≤3*d
      cases b 0 <;> simp [charge] <;> omega
    | succ t => have := o.2.1 t; change 3*m t≤3*d; omega
  · intro t
    cases t with
    | zero =>
      change 3*(2*m 0+charge d (b 0))=2*(3*m 0)+charge (3*d) (b 0)
      cases b 0 <;> simp [charge] <;> omega
    | succ t =>
      have eq := o.2.2 t
      change 3*(3*m t)=2*(3*m (t+1))+charge (3*d) (b (t+1))
      dsimp only at eq
      cases bit : b (t+1) <;> simp [bit,charge] at eq ⊢ <;> omega

private theorem orbit_of_tail {b : Nat → Bool} (T P : Nat) (pos : 0<P)
    (per : ∀ t, T≤t → b (t+P)=b t) :
    ∃ m, Orbit b m (3^T*(3^P-2^P)) := by
  induction T generalizing b with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using
      (show ∃ m, Orbit b m (3^P-2^P) from
        ⟨_,orbit_of_period P pos (fun t => per t (by omega))⟩)
  | succ T ih =>
    have shifted (t : Nat) (ht : T≤t) : b (t+P+1)=b (t+1) := by
      rw [show t+P+1=t+1+P by omega]; exact per _ (by omega)
    obtain ⟨m,hm⟩ := ih (b:=fun t => b (t+1)) shifted
    have lift := prepend (b:=b) hm
    rwa [Nat.pow_succ,Nat.mul_comm (3^T) 3,Nat.mul_assoc]

/-- A word has a bounded realization on one odd-denominator grid exactly
when it is eventually periodic. -/
theorem bounded_orbit_iff (b : Nat → Bool) :
    (∃ d m, Orbit b m d) ↔
      ∃ T P : Nat, 0<P ∧ ∀ t, T≤t → b (t+P)=b t := by
  constructor
  · rintro ⟨d,m,o⟩
    obtain ⟨T,P,pp,_,f⟩ := periodic_of_orbit o
    exact ⟨T,P,pp,fun t ht => (f t ht).2⟩
  · rintro ⟨T,P,pp,period⟩
    exact ⟨_, orbit_of_tail T P pp period⟩

end MahlerBoundedOrbit
