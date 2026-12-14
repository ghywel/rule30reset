import Ruliology.CellularAutomata.Rule30UniformEntry

/-!
The +2 black samples and the +1 white samples each determine the other
on a late alternating tail. The inverse has a single exceptional five-cell
prefix. The kit's uniform entry theorem rules it out after 35 periods.
-/

namespace PhaseTwo.EastInverse
open Ruliology.CellularAutomata Rule30Jen Rule30Ether
  Rule30AlternatingArrivals Rule30AlternatingArrivalsTables

/-- Sample site +2 on the black tick immediately after white sample k. -/
def second (F : Nat → Nat → Bool) (T k : Nat) : Bool := F (T+2*k+2) 2

private theorem local_drop : ∀ a b c d : Bool,
    let x := rule true a b
    let y := rule a b c
    let z := rule b c d
    let v := rule x y z
    rule true (rule false x y) v = (b && !v) := by decide +kernel

theorem read {F : Nat → Nat → Bool} (hF : IsR30 F) {t : Nat}
    (b : F t 0 = true) (w : F (t+1) 0 = false) (b' : F (t+2) 0 = true) :
    F (t+3) 1 = (F t 2 && !F (t+2) 2) := by
  have h0 : F (t+1) 1 = rule true (F t 1) (F t 2) := by rw [← b]; exact hF t 0
  have h1 : F (t+2) 1 = rule false (F (t+1) 1) (F (t+1) 2) := by rw [← w]; exact hF (t+1) 0
  have h2 : F (t+3) 1 = rule true (F (t+2) 1) (F (t+2) 2) := by rw [← b']; exact hF (t+2) 0
  rw [h2,h1,hF (t+1) 1,h0,hF t 1,hF t 2]
  exact local_drop (F t 1) (F t 2) (F t 3) (F t 4)

/-- The three kick readings recover the +2 sample, with one explicit exception. -/
def recover (a b c : Bool) : Bool := !b && (!a || c)

def exception (a b c d e : Bool) : Bool := a && !(b || c || d || e)

private theorem local_inverse : ∀ a b c d e : Bool,
    let p := rule false a b
    let q := rule a b c
    let r := rule b c d
    let s := rule c d e
    let u := rule true p q
    let v := rule p q r
    let w := rule q r s
    q = (recover a u (q && !rule u v w) || exception a b c d e) := by
  decide +kernel

/-- The exact four-tick rule. Sites farther east than +5 are unused. -/
theorem inverse_or_exception {F : Nat → Nat → Bool} (hF : IsR30 F) {t : Nat}
    (w : F t 0 = false) (b : F (t+1) 0 = true)
    (w' : F (t+2) 0 = false) (b' : F (t+3) 0 = true) :
    F (t+1) 2 = (recover (F t 1) (F (t+2) 1) (F (t+4) 1) ||
      exception (F t 1) (F t 2) (F t 3) (F t 4) (F t 5)) := by
  have h0 : F (t+1) 1 = rule false (F t 1) (F t 2) := by rw [← w]; exact hF t 0
  have h1 : F (t+2) 1 = rule true (F (t+1) 1) (F (t+1) 2) := by rw [← b]; exact hF (t+1) 0
  rw [read hF b w' b',hF (t+2) 1,h1,hF (t+1) 1,hF (t+1) 2,h0,hF t 1,hF t 2,hF t 3]
  exact local_inverse (F t 1) (F t 2) (F t 3) (F t 4) (F t 5)

private def validPrefix (x : Nat) : Bool :=
  !exception (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3) (x.testBit 4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem certificate : closedSet.all validPrefix = true := by decide +kernel

theorem no_exception {F : Nat → Nat → Bool} {t : Nat} (h : InTrap closedSet F t) :
    exception (F t 1) (F t 2) (F t 3) (F t 4) (F t 5) = false := by
  have eq := List.all_eq_true.mp certificate (code F t 12) h
  unfold validPrefix at eq
  rw [code_bit,code_bit,code_bit,code_bit,code_bit] at eq
  rw [Bool.not_eq_true'] at eq
  exact eq

/-- From white sample 35 on, three consecutive kicks recover one +2 reading. -/
theorem inverse {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (n : Nat) (age : 35 ≤ n) :
    second F T n = recover (gate F T n) (gate F T (n+1)) (gate F T (n+2)) := by
  have inside := Rule30UniformEntry.uniform_entry hF h age
  have valid := no_exception inside
  have b := (h (n+1)).1
  have w := (h (n+1)).2
  have b' := (h (n+2)).1
  rw [show T+2*(n+1)=T+2*n+2 by omega] at b w
  rw [show T+2*(n+2)=T+2*n+4 by omega] at b'
  have eq := inverse_or_exception hF (h n).2 b w b'
  rw [valid,Bool.or_false] at eq
  unfold second gate
  rw [show T+2*(n+1)=T+2*n+2 by omega,show T+2*(n+2)=T+2*n+4 by omega]
  exact eq

theorem forward {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (n : Nat) : gate F T (n+2) = (second F T n && !second F T (n+1)) := by
  have b := (h (n+2)).1
  rw [show T+2*(n+2)=T+2*(n+1)+2 by omega] at b
  unfold gate second
  rw [show T+2*(n+2)=T+2*(n+1)+2 by omega, show T+2*n+2=T+2*(n+1) by omega]
  exact read hF (h (n+1)).1 (h (n+1)).2 b

/-- For each fixed lag the two sample streams have the same eventual periods. -/
theorem same_lag {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (p : Nat) :
    (∃ N, ∀ n, N ≤ n → second F T (n+p) = second F T n) ↔
    (∃ M, ∀ n, M ≤ n → gate F T (n+p) = gate F T n) := by
  constructor
  · rintro ⟨N,per⟩
    refine ⟨N+2, fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [show k+2+p=k+p+2 by omega,forward hF h,forward hF h,
      show k+p+1=k+1+p by omega,per k (by omega),per (k+1) (by omega)]
  · rintro ⟨N,per⟩
    refine ⟨N+35, fun n hn => ?_⟩
    rw [inverse hF h _ (by omega),inverse hF h _ (by omega),
      show n+p+1=n+1+p by omega,show n+p+2=n+2+p by omega,
      per n (by omega),per (n+1) (by omega),per (n+2) (by omega)]

/-- On the single seed, an alternating centre requires nonperiodicity even
of the single subsequence of site +2 sampled immediately after white ticks. -/
theorem necessary {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (second trueRight T) := by
  rintro ⟨N,p,hp,per⟩
  obtain ⟨M,q⟩ := (same_lag trueRight_isR30 h.alt p).mp ⟨N,per⟩
  exact gate_not_periodic h ⟨M,p,hp,q⟩

/-! The other two ways of sampling these same sites. -/

def whiteTwo (F : Nat → Nat → Bool) (T n : Nat) : Bool := F (T+2*n+1) 2
def blackOne (F : Nat → Nat → Bool) (T n : Nat) : Bool := F (T+2*n+2) 1

private theorem next_sensor : ∀ a b c d e : Bool,
    let i := rule true a b
    let j := rule a b c
    let k := rule b c d
    let l := rule c d e
    let p := rule false i j
    let q := rule i j k
    let r := rule j k l
    let u := rule true p q
    let v := rule p q r
    let p' := rule false u v
    let z := xor i j
    let o := i && !z
    p' = !z ∧ z = (!v && !xor u v) ∧ o = (j && v) ∧ o = (p && p') := by
  decide +kernel

/-- At either remaining observer, two successive black readings mark the
same event. The equations themselves require no settling time. -/
theorem sensors {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (n : Nat) :
    blackOne F T (n+1) = !net F T n ∧
    net F T n = (!whiteTwo F T (n+1) && !net F T (n+1)) ∧
    oddKick F T n = (whiteTwo F T n && whiteTwo F T (n+1)) ∧
    oddKick F T n = (blackOne F T n && blackOne F T (n+1)) := by
  have e : T+2*(n+1) = T+2*n+2 := by omega
  have b := (h n).1
  have w := (h n).2
  have b' := (h (n+1)).1
  have w' := (h (n+1)).2
  rw [e] at b' w'
  unfold blackOne whiteTwo oddKick
  unfold net gate
  rw [e]
  generalize T+2*n = t at *
  have m1 : F (t+1) 1 = rule true (F t 1) (F t 2) := by rw [← b]; exact hF t 0
  have m2 : F (t+2) 1 = rule false (F (t+1) 1) (F (t+1) 2) := by rw [← w]; exact hF (t+1) 0
  have m3 : F (t+3) 1 = rule true (F (t+2) 1) (F (t+2) 2) := by rw [← b']; exact hF (t+2) 0
  have m4 : F (t+4) 1 = rule false (F (t+3) 1) (F (t+3) 2) := by rw [← w']; exact hF (t+3) 0
  rw [m4,m3,hF (t+2) 1,m2,hF (t+1) 1,hF (t+1) 2,m1,hF t 1,hF t 2,hF t 3]
  exact next_sensor (F t 1) (F t 2) (F t 3) (F t 4) (F t 5)

/-- Nine black-phase readings of +1, numbered n+1 to n+9, recover
the kick at n+6 by the kit's nine-net decoder. -/
theorem from_black_one {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (n : Nat) (age : 35 ≤ n) :
    gate F T (n+6) = decode (fun i => !blackOne F T (n+i+1)) := by
  rw [Rule30UniformEntry.read_kick hF h age]
  apply decode_ext
  intro i _
  rw [(sensors hF h (n+i)).1,Bool.not_not]

/-- Run backwards from a future white-phase reading of +2. -/
def backwards (f : Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => false
  | d+1 => !f (n+1) && !backwards f (n+1) d

theorem from_white_two {F : Nat → Nat → Bool} (hF : IsR30 F) {T : Nat} (h : Alt F T)
    (n d : Nat) (pin : whiteTwo F T (n+d+1) = true) :
    gate F T n = xor (whiteTwo F T n) (backwards (whiteTwo F T) n d) := by
  have correct : net F T n = backwards (whiteTwo F T) n d := by
    induction d generalizing n with
    | zero =>
      rw [(sensors hF h n).2.1,pin]
      rfl
    | succ d ih =>
      rw [backwards,(sensors hF h n).2.1,ih (n+1) (by rwa [show n+1+d+1=n+d.succ+1 by omega])]
  rw [← correct]
  unfold gate net whiteTwo
  cases F (T+2*n+1) 1 <;> cases F (T+2*n+1) 2 <;> rfl

private theorem recurring_pair {f g : Nat → Bool} (eq : ∀ n, g n = (f n && f (n+1)))
    (p : EventuallyPeriodic f) : EventuallyPeriodic g := by
  obtain ⟨N,d,hd,per⟩ := p
  refine ⟨N,d,hd,fun n hn => ?_⟩
  rw [eq,eq,show n+d+1=n+1+d by omega,per n hn,per (n+1) (by omega)]

/-- Under centre alternation on the single seed all four individual
subsequences must be aperiodic, even though the phase is held fixed. -/
theorem four_necessary {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (gate trueRight T) ∧
    ¬ EventuallyPeriodic (whiteTwo trueRight T) ∧
    ¬ EventuallyPeriodic (blackOne trueRight T) ∧
    ¬ EventuallyPeriodic (second trueRight T) := by
  have s := sensors trueRight_isR30 h.alt
  exact ⟨gate_not_periodic h,
    fun p => odd_kicks_aperiodic h (recurring_pair (fun n => (s n).2.2.1) p),
    fun p => odd_kicks_aperiodic h (recurring_pair (fun n => (s n).2.2.2) p),
    necessary h⟩

/-- A four-tick discrepancy in the white-time kick needs a black sample
at +2 on one of the three white ticks involved. -/
theorem triple {T : Nat} (h : AltCenter T) (n : Nat)
    (different : gate trueRight T (n+2) ≠ gate trueRight T n) :
    ∃ j, n ≤ j ∧ j ≤ n+2 ∧ whiteTwo trueRight T j = true := by
  have s := sensors trueRight_isR30 h.alt
  have eq (k : Nat) (z : whiteTwo trueRight T k = false) :
      net trueRight T k = gate trueRight T k := by
    change xor (gate trueRight T k) (whiteTwo trueRight T k) = _
    rw [z]; simp
  cases e : whiteTwo trueRight T n
  · cases f : whiteTwo trueRight T (n+1)
    · cases g : whiteTwo trueRight T (n+2)
      · exfalso
        apply different
        rw [← eq n e, (s n).2.1,(s (n+1)).2.1,f,g,eq (n+2) g]
        simp
      · exact ⟨n+2,by omega,by omega,g⟩
    · exact ⟨n+1,by omega,by omega,f⟩
  · exact ⟨n,by omega,by omega,e⟩

/-- The white-phase sample at +2 has a guaranteed future black pin.
Number the first white tick zero. The endpoint depends only on the age. -/
theorem deadline {T : Nat} (h : AltCenter T) (n : Nat) :
    ∃ j, n+1 ≤ j ∧ j ≤ T/2+2*n+5 ∧ whiteTwo trueRight T j = true := by
  have period (t : Nat) (ht : T ≤ t) : cell (t+4) 0 = cell t 0 := by
    obtain ⟨k,rfl | rfl⟩ : ∃ k, t=T+2*k ∨ t=T+2*k+1 := ⟨(t-T)/2,by omega⟩
    · rw [show T+2*k+4=T+2*(k+2) by omega,(h _).1,(h _).1]
    · rw [show T+2*k+1+4=T+2*(k+2)+1 by omega,(h _).2,(h _).2]
  obtain ⟨t,lo,hi,white,diff⟩ :=
    Rule30MaskedJen.periodic_window (by decide) period (T+2*n+6) (by omega)
  obtain ⟨k,e⟩ : ∃ k, t = T+2*(k+2)+1 := by
    obtain ⟨k,e | e⟩ : ∃ k, t=T+2*(k+2) ∨ t=T+2*(k+2)+1 := ⟨(t-T-4)/2,by omega⟩
    · rw [e,(h _).1] at white
      contradiction
    · exact ⟨k,e⟩
  rw [show t-4=T+2*k+1 by omega,e] at diff
  obtain ⟨j,l,r,pin⟩ := triple h k diff
  exact ⟨j,by omega,by omega,pin⟩

/-- A finite window of the +2 white-phase stream always suffices. -/
theorem pin_exists {T : Nat} (h : AltCenter T) (n : Nat) :
    ∃ d, whiteTwo trueRight T (n+d+1) = true ∧
      gate trueRight T n = xor (whiteTwo trueRight T n) (backwards (whiteTwo trueRight T) n d) := by
  obtain ⟨j,lo,_,pin⟩ := deadline h n
  obtain ⟨d,rfl⟩ : ∃ d, j=n+d+1 := ⟨j-n-1,by omega⟩
  exact ⟨d,pin,from_white_two trueRight_isR30 h.alt n d pin⟩

end PhaseTwo.EastInverse
