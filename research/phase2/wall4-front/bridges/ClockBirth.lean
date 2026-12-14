import Births
import Ruliology.CellularAutomata.Rule30Diagonals

/-!
First births when we restart the actual seed changes at age t. At a white
wheel the next wheel is an integrator. Its rises are precisely these births.
The old-period translate of a rise identifies a specific 010 in the doubled
interval. Here a is the *driver* index and a+1 is the white wheel.
-/
namespace FlipComposition.Sources.ClockBirth
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals

/-- The first correction from the flips changing seed row t into row t+1.
Left depth j is measured from the later row's edge, advanced one tick. -/
def fire (j t : Nat) : Bool :=
  adjacent (plus (cell (t+1)) (cell t)) ((j:Int)-t-2)

/-- Every individual initial pulse is a singleton and therefore contributes
zero to the internal adjacent-product sum at time zero. -/
theorem first_birth (j t : Nat) (p : History) (h : ∀ i, p 0 i = false) :
    born (cell t) (cell (t+1)) p 0 ((j:Int)-t-2) = fire j t := by
  simp only [born, output, total, past, fire, plus, h, Bool.xor_false]
  rfl

theorem first_singletons (j t : Nat) (ls : List Int) :
    born (cell t) (cell (t+1)) (fun n => sum (ls.map fun i => single (cell t) i n))
        0 ((j:Int)-t-2) = fire j t := by
  apply first_birth
  intro w
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    have zero : single (cell t) i 0 w = false := by
      by_cases h : w=i
      · have h' : w+1 ≠ i := by omega
        simp [single,adjacent,dmg,plus,Rule30Realization.evol,flip,h']
      · simp [single,adjacent,dmg,plus,Rule30Realization.evol,flip,h]
    simp only [List.map_cons, sum, plus, zero, Bool.false_xor]
    exact ih

theorem step (a t : Nat) (hw : D (a+1) t = false) :
    D (a+2) (t+1) = xor (D a t) (D (a+2) t) := by
  rw [D_step,hw,Bool.false_or]

/-- In the presence of white at t and t+1 the birth reads the rising edge. -/
theorem rise (a t : Nat) (hw : D (a+1) t = false) (hw' : D (a+1) (t+1) = false) :
    fire (a+2) t = ((!D (a+2) t) && D (a+2) (t+1)) := by
  have e : fire (a+2) t =
      (xor (D (a+1) (t+1)) (D a t) && xor (D (a+2) (t+1)) (D (a+1) t)) := by
    simp only [fire, adjacent, plus, D]
    rw [show ((a+2 : Nat) : Int)-t-2 = (a:Int)-t by omega,
      show ((a+1 : Nat) : Int)-((t+1:Nat):Int) = (a:Int)-t by omega,
      show ((a+2 : Nat) : Int)-((t+1:Nat):Int) = (a:Int)-t+1 by omega,
      show ((a+1 : Nat) : Int)-t = (a:Int)-t+1 by omega]
  rw [e,hw,hw',step a t hw]
  cases D a t <;> cases D (a+2) t <;> rfl

/-- Driver parity over P ticks starting at t. -/
def weight (a t : Nat) : Nat → Bool
  | 0 => false
  | p+1 => xor (weight a t p) (D a (t+p))

theorem integrate (a T t p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (ht : T ≤ t) :
    D (a+2) (t+p) = xor (D (a+2) t) (weight a t p) := by
  induction p with
  | zero => simp [weight]
  | succ p ih =>
    rw [← Nat.add_assoc,step a (t+p) (white _ (by omega)),ih,weight]
    cases D (a+2) t <;> cases weight a t p <;> cases D a (t+p) <;> rfl

/-- A full driver period has the same parity no matter where we start. -/
theorem translate (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) (t : Nat) (ht : T ≤ t) :
    D (a+2) (t+p) = xor (D (a+2) t) (weight a T p) := by
  induction ht with
  | refl => exact integrate a T T p white (by omega)
  | step ht ih =>
    rename_i t
    rw [show t+1+p=t+p+1 by omega, step a _ (white (t+p) (Nat.le_trans ht (Nat.le_add_right _ _))),
        step a t (white _ ht), old t ht, ih]
    cases D (a+2) t <;> cases D a t <;> cases weight a T p <;> rfl

/-- When the driver weight is odd, the two phase readings recover the
driver. When it is even, no first birth on this wheel breaks the old period. -/
theorem detect (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) (t : Nat) (ht : T ≤ t) :
    xor (fire (a+2) t) (fire (a+2) (t+p)) = (weight a T p && D a t) := by
  rw [rise _ t (white _ ht) (white _ (by omega)),
    rise _ (t+p) (white _ (by omega)) (white _ (by omega)),
    step a (t+p) (white _ (by omega)), step a t (white _ ht),
    old t ht, translate a T p white old t ht]
  cases weight a T p <;> cases D a t <;> cases D (a+2) t <;> rfl

theorem detects_doubling (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) :
    (∃ t, T ≤ t ∧ t < T+p ∧ fire (a+2) t ≠ fire (a+2) (t+p)) ↔ weight a T p = true := by
  constructor
  · rintro ⟨t,ht,_,ne⟩
    have e := detect a T p white old t ht
    revert ne e
    cases fire (a+2) t <;> cases fire (a+2) (t+p) <;>
      cases weight a T p <;> cases D a t <;> decide
  · intro oddWeight
    have active : ∀ n, weight a T n = true → ∃ t, T ≤ t ∧ t < T+n ∧ D a t = true := by
      intro n
      induction n with
      | zero => simp [weight]
      | succ n ih =>
        intro h
        by_cases bit : D a (T+n) = true
        · exact ⟨T+n, by omega, by omega, bit⟩
        · rw [weight,Bool.eq_false_iff.mpr bit,Bool.xor_false] at h
          obtain ⟨t,ht,lt,e⟩ := ih h
          exact ⟨t,ht,by omega,e⟩
    obtain ⟨t,ht,lt,e⟩ := active p oddWeight
    refine ⟨t,ht,lt,?_⟩
    have z := detect a T p white old t ht
    rw [oddWeight,e] at z
    revert z
    cases fire (a+2) t <;> cases fire (a+2) (t+p) <;> decide

theorem double_period (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) (t : Nat) (ht : T ≤ t) :
    fire (a+2) (t+2*p) = fire (a+2) t := by
  have h := detect a T p white old t ht
  have k := detect a T p white old (t+p) (by omega)
  rw [old t ht, show t+p+p=t+2*p by omega] at k
  rw [← h] at k
  revert k
  cases fire (a+2) t <;> cases fire (a+2) (t+p) <;> cases fire (a+2) (t+2*p) <;> decide

private theorem odd_multiple (e q : Nat) (hq : 0 < q) (lt : q < 2*2^e) :
    ∃ n k : Nat, q*n = 2^e + (2*2^e)*k := by
  induction e generalizing q with
  | zero =>
    have : q = 1 := by simp only [Nat.pow_zero, Nat.mul_one] at lt; omega
    exact ⟨1,0,by simp [this]⟩
  | succ e ih =>
    by_cases even : q % 2 = 0
    · obtain ⟨n,k,h⟩ := ih (q/2) (by omega) (by rw [Nat.pow_succ] at lt; omega)
      refine ⟨n,k,?_⟩
      rw [show q*n=2*(q/2)*n by rw [show 2*(q/2)=q by omega],
          Nat.mul_assoc, h, Nat.pow_succ, Nat.mul_add]
      rw [show 2*(2^e*(2:Nat))=2*(2*2^e) by omega, Nat.mul_assoc 2 (2*2^e)]
      omega
    · refine ⟨2^(e+1),q/2,?_⟩
      rw [show q*2^(e+1)=(1+2*(q/2))*2^(e+1) by rw [show 1+2*(q/2)=q by omega],
          Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*(q/2)) (2^(e+1)), ← Nat.mul_assoc,
          Nat.mul_comm (2^(e+1)) 2]

private theorem many (f : Nat → Bool) (T p : Nat) (hp : ∀ t, T ≤ t → f (t+p) = f t)
    (t : Nat) (ht : T ≤ t) (n : Nat) : f (t+p*n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,hp _ (by omega),ih]

/-- No shorter period can hold on the tail when the old period is dyadic
and the driver has odd weight. -/
theorem least_double (a T e : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+2^e) = D a s) (oddWeight : weight a T (2^e) = true)
    (q : Nat) (hq : 0 < q) (per : ∀ t, T ≤ t → fire (a+2) (t+q) = fire (a+2) t) :
    2*2^e ≤ q := by
  by_cases lt : q < 2*2^e
  · obtain ⟨n,k,h⟩ := odd_multiple e q hq lt
    obtain ⟨t,ht,_,ne⟩ := (detects_doubling a T _ white old).2 oddWeight
    have hq' := many _ _ _ per t ht n
    rw [h,← Nat.add_assoc,many _ _ _ (double_period a T _ white old) _ (by omega) k] at hq'
    exact False.elim (ne hq'.symm)
  · omega

/-- Once the next wheel has seen black it remains black. -/
private theorem stays (a T : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (u : Nat) (hu : T ≤ u) (black : D (a+2) u = true) (t : Nat) (ht : u+1 ≤ t) :
    D (a+3) t = true := by
  induction ht with
  | refl =>
    rw [D_step (a+1) u, white u hu, black]
    rfl
  | step ht ih =>
    rename_i t
    rw [D_step (a+1) t, white t (Nat.le_trans hu (Nat.le_trans (Nat.le_succ _) ht)), ih]
    simp

/-- The opposite phase's first birth reads the immediate 010 after the fall. -/
theorem paired_reset (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) (oddWeight : weight a T p = true)
    (t : Nat) (ht : T+p+1 ≤ t) :
    fire (a+2) (t+p) = true ↔
      D (a+2) (t+1) = false ∧ D (a+3) (t+1) = true ∧ D (a+4) (t+1) = false := by
  have hit : D (a+3) t = true := by
    cases h : D (a+2) T with
    | false =>
      apply stays a T white (T+p) (by omega) _ t ht
      rw [translate a T p white old T (by omega),h,oddWeight]
      rfl
    | true => exact stays a T white T (by omega) h t (by omega)
  rw [rise _ (t+p) (white _ (by omega)) (white _ (by omega)),
      show t+p+1=t+1+p by omega,
      translate a T p white old t (by omega), translate a T p white old (t+1) (by omega),
      D_step (a+2) t, D_step (a+1) t, white t (by omega), hit, oddWeight]
  cases D (a+2) t <;> cases D (a+2) (t+1) <;> simp

/-- The particular reset of length three immediately after a divider. -/
def reset (a t : Nat) : Bool :=
  (!D (a+2) (t+1)) && D (a+3) (t+1) && (!D (a+4) (t+1))

/-- On the chosen phase itself, a black source pays for exactly one
of a first birth or the short reset. No period hypothesis is needed. -/
theorem split_source (a t : Nat) (hw : D (a+1) t = false)
    (hw' : D (a+1) (t+1) = false) (black : D (a+3) t = true) :
    (fire (a+2) t).toNat + (reset a t).toNat = (D a t).toNat := by
  rw [rise a t hw hw', reset, D_step (a+2) t, D_step (a+1) t, hw, black, step a t hw]
  cases D a t <;> cases D (a+2) t <;> rfl

/-- If the first interval misses, its transfer bit beta and the two
first births test the short reset just inside the next interval.
The transfer identity and the first miss are hypotheses here. -/
theorem across_miss (a b t : Nat) (beta : Bool)
    (wa : D (a+1) t = false) (wa' : D (a+1) (t+1) = false) (ba : D (a+3) t = true)
    (wb : D (b+1) t = false) (wb' : D (b+1) (t+1) = false) (bb : D (b+3) t = true)
    (miss : reset a t = false) (transfer : D a t = xor (D b t) beta) :
    reset b t = xor (xor (fire (a+2) t) beta) (fire (b+2) t) := by
  have x := split_source a t wa wa' ba
  have y := split_source b t wb wb' bb
  rw [miss, transfer] at x
  revert x y
  cases fire (a+2) t <;> cases fire (b+2) t <;> cases reset b t <;>
    cases D b t <;> cases beta <;> decide

/-- The two opposite phases between them show this particular reset
exactly once if their driver is black, and never otherwise. -/
theorem paired_count (a T p : Nat) (white : ∀ s, T ≤ s → D (a+1) s = false)
    (old : ∀ s, T ≤ s → D a (s+p) = D a s) (oddWeight : weight a T p = true)
    (t : Nat) (ht : T+p+1 ≤ t) :
    (reset a t).toNat + (reset a (t+p)).toNat = (D a t).toNat := by
  have eq : ∀ s, T+p+1 ≤ s → reset a s = fire (a+2) (s+p) := by
    intro s hs
    apply Bool.eq_iff_iff.mpr
    rw [paired_reset a T p white old oddWeight s hs]
    simp [reset, and_assoc]
  rw [eq t ht, eq (t+p) (by omega), show t+p+p=t+2*p by omega,
      double_period a T p white old t (by omega),
      rise _ t (white _ (by omega)) (white _ (by omega)),
      rise _ (t+p) (white _ (by omega)) (white _ (by omega)),
      step a (t+p) (white _ (by omega)), step a t (white _ (by omega)),
      old t (by omega), translate a T p white old t (by omega), oddWeight]
  cases D a t <;> cases D (a+2) t <;> rfl

/- A physical transfer through the closed black runs of the selected row.
   At source index a the divider is wheel a+1. The next divider after
   m black cells has source index a+m+1. Endpoints may share a white. -/

private def carry (a t : Nat) := D a t || D (a+1) t
private def back (q : Bool × Bool) : Bool × Bool := (q.2, !(q.1 || q.2))
private def scan : Nat → Bool × Bool → Bool × Bool
  | 0, q => q
  | n+1, q => back (scan n q)
private def reg (a t : Nat) := (D (a+1) t, D a t)

private theorem run (a t m : Nat)
    (ones : ∀ j, j < m → D (a+2+j) (t+1) = true) :
    reg a t = scan m (reg (a+m) t) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have h := ones 0 (by omega)
    rw [Nat.add_zero, D_step] at h
    have eq : reg a t = back (reg (a+1) t) := by
      unfold reg back
      change (_,_) = (D (a+1) t, !(D (a+2) t || D (a+1) t))
      revert h
      cases D a t <;> cases D (a+1) t <;> cases D (a+2) t <;> decide
    rw [eq, ih (a+1) (by
      intro j hj
      rw [show a+1+2+j=a+2+(j+1) by omega]
      exact ones _ (by omega)), scan, show a+1+m=a+(m+1) by omega]

private def active (q : Bool × Bool) := q.2 || q.1
private theorem three (q : Bool × Bool) :
    active (back (back (back q))) = active q := by
  rcases q with ⟨u,v⟩
  cases u <;> cases v <;> rfl

private theorem transfer_run (m : Nat) (q : Bool × Bool) (h : q.2 = active q)
    (miss : m%3 ≠ 1) :
    active (scan m q) = xor q.2 (decide (m%3=2)) := by
  match m with
  | 0 => rw [scan, ← h]; simp
  | 1 => contradiction
  | 2 =>
    rcases q with ⟨u,v⟩
    revert h
    cases u <;> cases v <;> decide
  | m+3 =>
    rw [scan,scan,scan, three, show (m+3)%3 = m%3 by omega]
    exact transfer_run m q h (by omega)

/-- All runs between wheels a+1 and b+1 have length 0 or 2 modulo 3.
The Boolean parameter records the parity of the latter runs. -/
inductive Miss (t : Nat) : Nat → Nat → Bool → Prop
  | stop (a : Nat) (white : D (a+1) (t+1) = false) : Miss t a a false
  | more {a b m : Nat} {rest : Bool}
      (white : D (a+1) (t+1) = false)
      (ones : ∀ j, j < m → D (a+2+j) (t+1) = true)
      (miss : m%3 ≠ 1) (tail : Miss t (a+m+1) b rest) :
      Miss t a b (xor rest (decide (m%3=2)))

private theorem starts {a b t : Nat} {beta : Bool} (h : Miss t a b beta) :
    D (a+1) (t+1) = false := by cases h <;> assumption

private theorem ends {a b t : Nat} {beta : Bool} (h : Miss t a b beta) :
    D (b+1) (t+1) = false := by
  induction h <;> assumption

private theorem transport {a b t : Nat} {beta : Bool} (h : Miss t a b beta) :
    carry a t = xor (carry b t) beta := by
  induction h with
  | stop => simp
  | @more a b m rest white ones miss tail ih =>
    have sep := starts tail
    rw [show a+m+1+1=a+m+2 by omega,D_step] at sep
    have link : D (a+m) t = carry (a+m+1) t := by
      unfold carry
      revert sep
      cases D (a+m) t <;> cases D (a+m+1) t <;> cases D (a+m+2) t <;> decide
    have good : (reg (a+m) t).2 = active (reg (a+m) t) := by
      unfold active reg
      change D (a+m) t = (D (a+m) t || D (a+m+1) t)
      rw [link,carry]
      cases D (a+m+1) t <;> cases D (a+m+2) t <;> rfl
    change active (reg a t) = _
    rw [run _ _ _ ones,transfer_run _ _ good miss]
    change xor (D (a+m) t) _ = _
    rw [link,ih,Bool.xor_assoc]

theorem transfer {a b t : Nat} {beta : Bool} (h : Miss t a b beta)
    (wa : D (a+1) t = false) (wb : D (b+1) t = false) :
    D a t = xor (D b t) beta := by
  simpa [carry,wa,wb] using transport h

private theorem no_short {a b t : Nat} {beta : Bool} (h : Miss t a b beta)
    (room : a+3 ≤ b) : reset a t = false := by
  unfold reset
  cases h with
  | stop => omega
  | @more _ _ m rest white ones miss tail =>
    by_cases hm : 0 < m
    · rw [ones 0 hm]; rfl
    have : m=0 := by omega
    subst m
    cases tail with
    | stop => omega
    | @more _ _ n rest' white' ones' miss' tail' =>
      by_cases hn : n=0
      · subst n
        have h3 : D (a+3) (t+1) = false := starts tail'
        rw [h3]
        simp
      have h4 : D (a+4) (t+1) = true := ones' 1 (by omega)
      rw [h4]
      simp

/-- On the prescribed tick of a miss, test a particular catch in the
next interval from two first births and the parity of runs of length 2 mod 3. -/
theorem prescribed {a b t : Nat} {beta : Bool} (h : Miss t a b beta)
    (room : a+3 ≤ b) (wa : D (a+1) t = false) (ba : D (a+3) t = true)
    (wb : D (b+1) t = false) (bb : D (b+3) t = true) :
    reset b t = xor (xor (fire (a+2) t) beta) (fire (b+2) t) :=
  across_miss a b t beta wa (starts h) ba wb (ends h) bb (no_short h room) (transfer h wa wb)

end FlipComposition.Sources.ClockBirth
