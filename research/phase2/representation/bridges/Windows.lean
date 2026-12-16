import Shell

/-! Moving counts. Only a parity comparison is needed for the first and third tests. -/
namespace PhaseTwo.Windows
open PhaseTwo.Shell PhaseTwo.Five
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30DilationAndHigherMoments
open Rule30Problem3 Rule30LinearSpeedup Rule30TuringReductions

def tally (x : Trace) (n a : Nat) : Int := traceDiscDm x (a+n) - traceDiscDm x a
def parity (x : Trace) (n a : Nat) := tally x n a % 4

variable {x : Trace} {q : Nat → Int}

/-- Every local reconstruction gives exactly the seed's count. -/
theorem read (ok : FiveFits q) {n a : Nat} (hn : 15 ≤ n) (l : n ≤ a) (u : a ≤ 2*n)
    (pass : Pass (mid ∘ q) x n) : tally x n a = tally center n a := by
  have h := (sync ok).1 n hn x pass
  suffices ∀ j, j ≤ n → tally x j a = tally center j a from this n (by omega)
  intro j
  induction j with
  | zero => simp [tally]
  | succ j ih =>
    intro hj
    specialize ih (by omega)
    unfold tally at *
    rw [← Nat.add_assoc,traceDiscDm,traceDiscDm,h _ (by omega) (by omega)]
    omega

/-- Sliding a length n window one step loses one bit and gains one. -/
theorem slide (x : Trace) (n a : Nat) :
    parity x n (a+1) = parity x n a ↔ x (a+n) = x a := by
  unfold parity tally
  rw [show a+1+n=a+n+1 by omega,traceDiscDm,traceDiscDm]
  cases l : x (a+n) <;> cases r : x a <;> simp [spinValDm] <;> omega

/-- A lag p mismatch is witnessed at one of two neighbouring multiples n,n+p.
Only the first 3p slides of either length are needed. -/
theorem witness {p t : Nat} (hp : 0 < p) (ht : 5*p ≤ t) (d : x (t+p) ≠ x t) :
    ∃ n a, p ∣ n ∧ t < n+2*p ∧ n ≤ t ∧ n ≤ a ∧ a < 2*n ∧ a < n+3*p ∧
      parity x n (a+1) ≠ parity x n a := by
  let m := t/p*p
  have h : m ≤ t := Nat.div_mul_le_self t p
  have u : t < m+p := by
    have e := Nat.mod_add_div t p
    have w := Nat.mod_lt t hp
    dsimp [m]
    rw [Nat.mul_comm (t/p)]
    omega
  have dv : p ∣ m := ⟨t/p,Nat.mul_comm _ _⟩
  by_cases e : x (t+m) = x t
  · refine ⟨m-p,t+p,Nat.dvd_sub dv (Nat.dvd_refl p),by omega,by omega,by omega,by omega,by omega,?_⟩
    intro eq
    have f := (slide _ _ _).mp eq
    rw [show t+p+(m-p)=t+m by omega] at f
    exact d (f.symm.trans e)
  · exact ⟨m,t,dv,by omega,by omega,by omega,by omega,by omega,fun eq => e ((slide _ _ _).mp eq)⟩

def Changes (x : Trace) :=
  ∀ p, 0 < p → ∀ N, ∃ n a, N ≤ n ∧ p ∣ n ∧ n ≤ a ∧ a < 2*n ∧ a < n+3*p ∧
      parity x n (a+1) ≠ parity x n a

theorem first : Problem1 ↔ Changes center := by
  constructor
  · intro h p hp N
    apply Classical.byContradiction
    intro none
    apply h
    refine ⟨N+5*p,p,hp,fun t ht => ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,a,d,b,_,l,u,v,e⟩ := witness hp (by omega) bad
    exact none ⟨n,a,by omega,d,l,u,v,e⟩
  · rintro h ⟨T,p,hp,per⟩
    obtain ⟨n,a,l,⟨j,rfl⟩,b,t1,t2,d⟩ := h p hp T
    apply d
    apply (slide ..).mpr
    have ha : T ≤ a := by omega
    clear l b d t1 t2
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega)]
      exact ih

def Small (x : Trace) :=
  ∀ k, 0 < k → ∃ N, ∀ n, N ≤ n → ∀ a, n ≤ a → a ≤ 2*n → k*(tally x n a).natAbs ≤ n

theorem second : Problem2 ↔ Small center := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h (5*k) (by omega)
    refine ⟨N,fun n hn a l u => ?_⟩
    have v := hN (a+n) (by omega)
    have w := hN a (by omega)
    rw [← centerDiscDm_eq_prize,Nat.mul_assoc] at v w
    have e := Nat.mul_le_mul_left k (Int.natAbs_add_le (centerDiscDm (a+n)) (-centerDiscDm a))
    rw [Int.natAbs_neg,Nat.mul_add] at e
    unfold tally
    rw [Int.sub_eq_add_neg]
    unfold centerDiscDm at *
    omega
  · intro h
    apply (moving_dilation_and_rational_shell_equivalences.1 2 (by decide)).mpr
    intro k hk
    obtain ⟨N,hN⟩ := h k hk
    exact ⟨N,fun n hn => by rw [Nat.two_mul]; exact hN n hn n (by omega) (by omega)⟩

/-- Counts of black cells modulo two already distinguish a candidate trace.
The two windows have the same right endpoint. -/
theorem recover {y : Trace} {t : Nat}
    (l : parity x t t = parity y t t)
    (r : parity x (t-1) (t+1) = parity y (t-1) (t+1)) (ht : 1 ≤ t) :
    x t = y t := by
  unfold parity tally at *
  rw [show t+1+(t-1)=t+t by omega,traceDiscDm,traceDiscDm] at r
  cases e : x t <;> cases f : y t <;> simp [e,f,spinValDm] at r ⊢ <;> omega

def Miss (x : Trace) :=
  ∀ N, ∃ n a, N ≤ n ∧ (a=n ∨ a=n+2) ∧ parity x n a ≠ parity center n a

theorem third : Problem3 ↔ ∀ (M : Machine) (f : Trace), Computes M f (fun t => t+1) → Miss f := by
  constructor
  · intro h M f cf N
    apply Classical.byContradiction
    intro good
    have eq : ∀ n a, N ≤ n → (a=n ∨ a=n+2) → parity f n a = parity center n a :=
      fun n a l w => Classical.byContradiction fun e => good ⟨n,a,l,w,e⟩
    have ev : ∃ K, ∀ t, K ≤ t → f t = center t := by
      refine ⟨N+2,fun t ht => recover (eq t t (by omega) (Or.inl rfl)) ?_ (by omega)⟩
      exact eq _ _ (by omega) (Or.inr (by omega))
    exact ((hard_shift_and_eventually_eq_iff.2.2 f center ev).1.mpr h) ⟨M,1,by simpa using cf⟩
  · intro h
    rw [problem3_unit_slope_and_quantifier_equivalences.1]
    rintro ⟨M,hm⟩
    obtain ⟨_,_,_,_,bad⟩ := h M center hm 2
    exact bad rfl

#print axioms read
#print axioms witness
#print axioms first
#print axioms second
#print axioms third

/-- A length divisible by p on a p-periodic tail has either zero excess
or absolute excess at least the number of full periods. -/
theorem gap {p T : Nat} (per : ∀ j, T ≤ j → x (j+p) = x j)
    {a n : Nat} (ha : T ≤ a) (div : p ∣ n) (nz : tally x n a ≠ 0) :
    n ≤ p * (tally x n a).natAbs := by
  have shift : ∀ r j, T ≤ r → tally x j (r+p) = tally x j r := by
    intro r j hr
    induction j with
    | zero => simp [tally]
    | succ j ih =>
      unfold tally at *
      rw [← Nat.add_assoc, ← Nat.add_assoc r j 1,traceDiscDm,traceDiscDm,
          show r+p+j=r+j+p by omega,per _ (by omega)]
      rw [show r+p+j=r+j+p by omega] at ih
      omega
  obtain ⟨m,rfl⟩ := div
  have many : ∀ i : Nat, tally x (p*i) a = i * tally x p a := by
    intro i
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      have h := shift a (p*i) ha
      rw [Nat.mul_succ,Int.natCast_succ,Int.add_mul,Int.one_mul,← ih]
      unfold tally at *
      rw [show a+(p*i+p)=a+p+p*i by omega]
      omega
  rw [many] at nz ⊢
  have e : tally x p a ≠ 0 := by intro he; rw [he,Int.mul_zero] at nz; exact nz rfl
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left p (by simpa using Nat.mul_le_mul_left m (show 1 ≤ (tally x p a).natAbs by omega))

/-- A single count can eliminate a proposed period. Aperiodicity plus
balance is equivalent to small counts with recurring nonzero exceptions
on every divisibility class, even within the first 3p shifts. -/
def Nonzero (x : Trace) :=
  ∀ p, 0 < p → ∀ N, ∃ n a, N ≤ n ∧ p ∣ n ∧ n ≤ a ∧ a ≤ 2*n ∧ a ≤ n+3*p ∧ tally x n a ≠ 0

theorem together : Problem1 ∧ Problem2 ↔ Small center ∧ Nonzero center := by
  constructor
  · rintro ⟨h,b⟩
    refine ⟨second.mp b,fun p hp N => ?_⟩
    obtain ⟨n,a,u,d,l,r,v,ne⟩ := first.mp h p hp N
    by_cases w : tally center n a = 0
    · exact ⟨n,a+1,u,d,by omega,by omega,by omega,fun e => ne (by unfold parity; rw [w,e])⟩
    · exact ⟨n,a,u,d,l,by omega,by omega,w⟩
  · rintro ⟨b,h⟩
    refine ⟨?_,second.mpr b⟩
    rintro ⟨T,p,hp,per⟩
    obtain ⟨N,z⟩ := b (p+1) (by omega)
    obtain ⟨n,a,u,d,l,r,_,ne⟩ := h p hp (T+N)
    have w := z n (by omega) a l r
    rw [Nat.succ_mul] at w
    have g := gap per (a:=a) (by omega) d ne
    omega

/-- Two one-bit outputs, both parities of length-n black counts. -/
def leftBit (n : Nat) := xor (blackCountParity n) (blackCountParity (n+n))
def rightBit (n : Nat) := xor (blackCountParity (n+2)) (blackCountParity (n+2+n))

theorem bit_identity (n : Nat) : xor (leftBit (n+1)) (rightBit n) = center (n+1) := by
  unfold leftBit rightBit
  rw [show n+2+n=n+1+(n+1) by omega]
  have h : blackCount (n+2) = blackCount (n+1) + (if center (n+1) then 1 else 0) := by
    unfold blackCount
    rw [List.range_succ,List.filter_append,List.length_append]
    cases c : center (n+1) <;> simp [List.filter,c]
  cases blackCountParity (n+1+(n+1)) <;> unfold blackCountParity <;> rw [h] <;>
    cases center (n+1) <;> simp <;> omega

/-- If both isolated parities have linear-time machines then the centre does too. -/
theorem two_machines (h : Problem3) : HardLinear leftBit ∨ HardLinear rightBit := by
  have hard : HardLinear (fun n => xor (leftBit (n+1)) (rightBit n)) := by
    simp only [bit_identity]
    exact (hard_shift_and_eventually_eq_iff.1 center 1).1.mpr h
  apply Classical.byContradiction
  intro ne
  have f : ¬ HardLinear (fun n => leftBit (n+1)) :=
    fun a => ne (.inl ((hard_shift_and_eventually_eq_iff.1 leftBit 1).1.mp a))
  have g : ¬ HardLinear rightBit := fun a => ne (.inr a)
  obtain ⟨M,C,u⟩ := Classical.byContradiction fun z => f z
  obtain ⟨L,D,v⟩ := Classical.byContradiction fun z => g z
  refine hard ⟨pairOpMachine xor M L,6*C+D+6,(computes_pairOpMachine xor u v).mono fun n => ?_⟩
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

#print axioms together
#print axioms two_machines

/-- Odd black population. The trace discrepancy plus length is twice that population. -/
def OddWindow (x : Trace) (n a : Nat) : Prop := (tally x n a + n) % 4 ≠ 0

theorem odd_iff (x : Trace) (n a : Nat) : OddWindow x n a ↔
    ((onesUpToDm x (a+n) : Int) - onesUpToDm x a) % 2 = 1 := by
  unfold OddWindow tally
  rw [traceDiscDm_eq_two_ones_sub,traceDiscDm_eq_two_ones_sub]
  omega

def Found (x : Trace) (p N U : Nat) :=
  ∃ n a, N ≤ n ∧ n < U ∧ 2*p ∣ n ∧ n ≤ a ∧ a ≤ 2*n ∧ a ≤ n+6*p ∧ OddWindow x n a

theorem locate {p t N U : Nat} (hp : 0 < p) (ht : 10*p ≤ t) (lo : N+4*p ≤ t) (hi : t < U)
    (bad : x (t+2*p) ≠ x t) : Found x p N U := by
  obtain ⟨n,a,d,b,ub,l,u,v,ne⟩ := witness (p:=2*p) (by omega) (by omega) bad
  -- Both lengths in witness are no greater than t.
  by_cases w : OddWindow x n a
  · exact ⟨n,a,by omega,by omega,d,l,by omega,by omega,w⟩
  · refine ⟨n,a+1,by omega,by omega,d,by omega,by omega,by omega,?_⟩
    unfold OddWindow at *
    unfold parity at ne
    omega

theorem even_on_tail {p T n a : Nat} (h : ∀ j, T ≤ j → x (j+p) = x j)
    (ha : T ≤ a) (d : 2*p ∣ n) : ¬ OddWindow x n a := by
  have mult : ∀ i t, T ≤ t → x (t+p*i) = x t := by
    intro i t ht
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]
  obtain ⟨m,rfl⟩ := d
  let w := p*m
  have same : ∀ i, tally x i (a+w) = tally x i a := by
    intro i
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      unfold tally at *
      rw [← Nat.add_assoc, ← Nat.add_assoc a i 1,traceDiscDm,traceDiscDm,
        show a+w+i=a+i+p*m by dsimp [w]; omega,mult _ _ (by omega)]
      rw [show a+w+i=a+i+p*m by dsimp [w]; omega] at ih
      omega
  have s := same w
  have b : tally x w a = 2*((onesUpToDm x (a+w) : Int) - onesUpToDm x a) - w := by
    unfold tally
    rw [traceDiscDm_eq_two_ones_sub,traceDiscDm_eq_two_ones_sub]
    omega
  rw [Nat.mul_assoc, Nat.two_mul]
  change ¬ OddWindow x (w+w) a
  unfold OddWindow tally at *
  rw [← Nat.add_assoc]
  omega

theorem odd_first : Problem1 ↔ ∀ p, 0 < p → ∀ N, ∃ U, Found center p N U := by
  constructor
  · intro h p hp N
    apply Classical.byContradiction
    intro none
    apply h
    refine ⟨N+10*p,2*p,by omega,fun t ht => ?_⟩
    exact Classical.byContradiction fun bad =>
      none ⟨t+1,locate hp (by omega) (by omega) (by omega) bad⟩
  · rintro h ⟨T,p,hp,per⟩
    obtain ⟨U,n,a,lo,_,d,l,_,_,odd⟩ := h p hp T
    exact even_on_tail per (by omega) d odd

/-- One of the two columns must already meet the one-count test on each scale. -/
theorem odd_pair {p N : Nat} (hp : 0 < p) (big : 6*p ≤ N) :
    Found center p N (2*N+10*p) ∨ Found (fun t => cell t 1) p N (2*N+10*p) := by
  apply Classical.byContradiction
  intro no
  apply short (p:=2*p) (a:=N+4*p) (b:=2*N+12*p) (by omega) (by omega) (by omega)
  · intro t l u
    exact Classical.byContradiction fun bad =>
      no (.inl (locate hp (by omega) (by omega) (by omega) bad))
  · intro t l u
    exact Classical.byContradiction fun bad =>
      no (.inr (locate hp (by omega) (by omega) (by omega) bad))

#print axioms odd_iff
#print axioms odd_first
#print axioms odd_pair
