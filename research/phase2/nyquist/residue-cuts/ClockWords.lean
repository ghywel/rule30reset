import WesternPairs

/-! At any chosen stride 2P, the single seed gives k cut bits forming a binary counter
up to a triangular relabelling. No periodicity of the centre is assumed. -/

namespace Ruliology.CellularAutomata.Rule30ClockWords

open Rule30Realization Rule30Prize Rule30Diagonals Rule30LeftUnbounded Rule30LeftReset
  Rule30LeftAntiPeriod Rule30RightPeriods Rule30WesternCut Rule30FiniteDiagonals
  Rule30WesternPairs Rule30AntitheticGreenAndTauberian

/-- Keep the white witness discarded in D_antiperiodic_unbounded. -/
theorem clock (p : Nat) (hp : 0 < p) :
    ∃ j s, j+1 ≤ 2^(2*p) ∧ Doubles seed 0 j s p := by
  obtain ⟨m, hm, fail⟩ := D_period_unbounded p hp
  obtain ⟨j, hj, h₀, h₁, h₂⟩ := exists_step_break (P := fun i => EvPer (D i) p)
    (D_zero_evper p) (D_one_evper p) fail
  obtain ⟨⟨a, white⟩, ⟨b, anti⟩⟩ := D_evAntiPer_of_not_evPer h₀ h₁ h₂
  have eq (i t : Nat) : Ld seed 0 i t = D i t := by
    unfold Ld D
    rw [evol_seed, show (0 : Int) - t + i = i - (t : Int) by omega]
  refine ⟨j+1, max a b, by omega, fun t ht => ?_, fun t ht => ?_⟩
  · rw [eq, white t (by omega)]
  · rw [eq, eq, show j+1+1=j+2 by omega, anti t (by omega)]

def depth (j t : Nat) := (t - (j+1))/2

/-- True when the two actual ray landings disagree. Here j is the white index. -/
def contact (j t : Nat) : Bool :=
  let m := depth j t
  xor (evol seed (t-m) (-(m : Int))) (evol seed (t+1-m) (-(m : Int)))

def change (t : Nat) := xor (center t) (center (t+1))

def marked (j t : Nat) := xor (change t) (contact j t)

theorem marked_iff (j t : Nat) :
    marked j t = true ↔ pairRayDefect seed t (t+1) 0 0 (depth j t) ≠ 0 := by
  have ht : depth j t ≤ t := by unfold depth; omega
  have h := pair_ray seed (depth j t) t (t+1) 0 0 ht (by omega)
  unfold spinPair at h
  simp only [Int.zero_sub, evol_seed, ← show ∀ i, center i = Rule30Jen.cell i 0 from fun _ => rfl] at h
  unfold marked change contact
  simp only [evol_seed]
  cases e : center t <;> cases f : center (t+1) <;>
    cases g : Rule30Jen.cell (t-depth j t) (-(depth j t : Int)) <;>
    cases k : Rule30Jen.cell (t+1-depth j t) (-(depth j t : Int)) <;>
    simp [e,f,g,k,spinValP2] at h ⊢ <;> omega

theorem contact_eq {j s p : Nat} (h : Doubles seed 0 j s p) (t : Nat)
    (ht : j+1+2*(s+p+1) ≤ t) :
    contact j t =
      if (t-(j+1)) % 2 = 0 then !Ld seed 0 (j+1) (t-depth j t)
      else Ld seed 0 (j+1) (t-depth j t) := by
  obtain ⟨black, comp⟩ := after_doubling h
  unfold contact depth
  let m := (t-(j+1))/2
  have hu : s+p+1 ≤ t-m := by unfold m; omega
  change xor (evol seed (t-m) (-(m : Int))) (evol seed (t+1-m) (-(m : Int))) = _
  rw [show t+1-m=t-m+1 by unfold m; omega]
  split
  · rw [show evol seed (t-m) (-(m : Int)) = Ld seed 0 (j+1) (t-m) by
          unfold Ld; congr 1; unfold m; omega,
        show evol seed (t-m+1) (-(m : Int)) = Ld seed 0 (j+2) (t-m+1) by
          unfold Ld; congr 1; unfold m; omega, black _ (by omega)]
    exact Bool.xor_true _
  · rw [show evol seed (t-m) (-(m : Int)) = Ld seed 0 (j+2) (t-m) by
          unfold Ld; congr 1; unfold m; omega,
        show evol seed (t-m+1) (-(m : Int)) = Ld seed 0 (j+3) (t-m+1) by
          unfold Ld; congr 1; unfold m; omega, black _ hu, comp _ hu]
    simp [m]

theorem contact_anti {j s p : Nat} (h : Doubles seed 0 j s p) (t : Nat)
    (ht : j+1+2*(s+p+1) ≤ t) : contact j (t+2*p) = !contact j t := by
  rw [contact_eq h _ (by omega), contact_eq h t ht]
  unfold depth
  rw [show (t+2*p-(j+1))%2=(t-(j+1))%2 by omega,
    show t+2*p-(t+2*p-(j+1))/2 = t-(t-(j+1))/2+p by omega, h.2 _ (by omega)]
  split <;> simp

/-- Reading a k-bit word exactly once in the first 2^k samples. -/
def Once (f : Nat → Nat → Bool) (k : Nat) (w : Nat → Bool) : Prop :=
  ∃ n, n < 2^k ∧ (∀ i, i < k → f i n = w i) ∧
    ∀ m, m < 2^k → (∀ i, i < k → f i m = w i) → m = n

/-- A triangular sequence of bit flips permutes all binary words. -/
theorem triangular (f : Nat → Nat → Bool) (k : Nat)
    (flip : ∀ i, i < k → ∀ n, f i (n+2^i) = !f i n) (w : Nat → Bool) : Once f k w := by
  induction k with
  | zero => exact ⟨0, by decide, by simp, fun m hm _ => by simp at hm; omega⟩
  | succ k ih =>
    have prior (i : Nat) (hi : i < k) (m : Nat) : f i (m+2^k) = f i m := by
      obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 2 (show i+1 ≤ k by omega)
      rw [hr]
      clear hr
      induction r with
      | zero => simp
      | succ r ir =>
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc,
          flip i (by omega), flip i (by omega), Bool.not_not]
        simpa only [Nat.pow_succ, Nat.mul_two] using ir
    obtain ⟨n, hn, fit, uniq⟩ := ih fun i hi => flip i (by omega)
    have either (m : Nat) (hm : m < 2^(k+1)) (ok : ∀ i, i < k+1 → f i m = w i) :
        m = n ∨ m = n + 2^k := by
      rw [Nat.pow_succ] at hm
      by_cases small : m < 2^k
      · exact .inl (uniq m small fun i hi => ok i (by omega))
      · have eq := uniq (m-2^k) (by omega) (fun i hi => by
          rw [← prior i hi, Nat.sub_add_cancel (by omega), ok i (by omega)])
        omega
    by_cases last : f k n = w k
    · refine ⟨n, by rw [Nat.pow_succ]; omega, fun i hi => ?_, fun m hm ok => ?_⟩
      · by_cases hi' : i = k
        · exact hi' ▸ last
        · exact fit i (by omega)
      · rcases either m hm ok with e | e
        · exact e
        · have bad := ok k (by omega)
          rw [e, flip k (by omega), last] at bad
          cases hw : w k <;> simp [hw] at bad
    · refine ⟨n+2^k, by rw [Nat.pow_succ]; omega, fun i hi => ?_, fun m hm ok => ?_⟩
      · by_cases hi' : i = k
        · subst i
          rw [flip k (by omega), Bool.not_eq]
          exact last
        · rw [prior i (by omega), fit i (by omega)]
      · rcases either m hm ok with e | e
        · exact absurd (e ▸ ok k (by omega)) last
        · exact e


def Sample (f : Nat → Nat → Bool) (J : Nat → Nat) (a P i n : Nat) : Bool :=
  f (J i) (a+2*P*n)

/-- One sequence of actual white indices works for all finite word lengths. -/
def Schedule (P : Nat) (J : Nat → Nat) : Prop :=
  (∀ i, J i + 1 ≤ 2^(2*(P*2^i)) ∧ ∃ s, Doubles seed 0 (J i) s (P*2^i)) ∧
  ∀ k, ∃ A, ∀ a ≥ A, ∀ i, i < k → ∀ n,
    Sample contact J a P i (n+2^i) = !Sample contact J a P i n

theorem schedule_exists (P : Nat) (hp : 0 < P) : ∃ J, Schedule P J := by
  have each (i : Nat) : ∃ j, j+1 ≤ 2^(2*(P*2^i)) ∧ ∃ s, Doubles seed 0 j s (P*2^i) := by
    obtain ⟨j,s,b,h⟩ := clock (P*2^i) (Nat.mul_pos hp (Nat.two_pow_pos i))
    exact ⟨j,b,s,h⟩
  obtain ⟨J,hJ⟩ := Classical.skolem.mp each
  refine ⟨J,hJ,?_⟩
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨A, early⟩ := ih
    obtain ⟨s,h⟩ := (hJ k).2
    refine ⟨max A (J k+1+2*(s+P*2^k+1)), fun a ha i hi n => ?_⟩
    by_cases e : i = k
    · subst i
      unfold Sample
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_assoc 2 P (2^k)]
      exact contact_anti h _ (by omega)
    · exact early a (by omega) i (by omega) n

theorem all_contacts {P : Nat} {J : Nat → Nat} (h : Schedule P J) (k : Nat) :
    ∃ A, ∀ a ≥ A, ∀ w, Once (Sample contact J a P) k w := by
  obtain ⟨A, flip⟩ := h.2 k
  exact ⟨A, fun a ha => triangular _ k (flip a ha)⟩

/-- Membership in the pair consisting of a word and its bitwise complement. -/
def ClassAt (f : Nat → Nat → Bool) (k : Nat) (w : Nat → Bool) (n : Nat) : Prop :=
  ∃ b : Bool, ∀ i, i < k → f i n = xor b (w i)

theorem same_class (P : Nat) (J : Nat → Nat) (a k : Nat) (w : Nat → Bool) (n : Nat) :
    ClassAt (Sample marked J a P) k w n ↔ ClassAt (Sample contact J a P) k w n := by
  constructor <;> rintro ⟨b,h⟩ <;> refine ⟨xor (change (a+2*P*n)) b, fun i hi => ?_⟩
  · have eq := h i hi
    unfold Sample marked at eq
    unfold Sample
    rw [Bool.xor_assoc, ← eq]
    cases change (a+2*P*n) <;> simp
  · unfold Sample marked
    rw [show contact (J i) (a+2*P*n) = xor b (w i) from h i hi]
    cases change (a+2*P*n) <;> cases b <;> simp

/-- No period hypothesis. In each late block of 2^k samples at step 2P, each complementary
class of the actual nonzero-charge flags occurs exactly twice. -/
theorem two_in_each_class {P : Nat} {J : Nat → Nat} (h : Schedule P J) (k : Nat) (hk : 0 < k) :
    ∃ A, ∀ a ≥ A, ∀ w, ∃ n m, n < 2^k ∧ m < 2^k ∧ n ≠ m ∧
      ∀ r, r < 2^k → (ClassAt (Sample marked J a P) k w r ↔ r = n ∨ r = m) := by
  obtain ⟨A, visit⟩ := all_contacts h k
  refine ⟨A, fun a ha w => ?_⟩
  obtain ⟨n,hn,yes,one⟩ := visit a ha w
  obtain ⟨m,hm,no,two⟩ := visit a ha (fun i => !w i)
  refine ⟨n,m,hn,hm,?_,?_⟩
  · intro eq
    have bad := yes 0 hk
    rw [eq, no 0 hk] at bad
    cases z : w 0 <;> simp [z] at bad
  · intro r hr
    rw [same_class]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact .inl (one r hr fun i hi => by simpa using hb i hi)
      · exact .inr (two r hr fun i hi => by simpa using hb i hi)
    · rintro (rfl | rfl)
      · exact ⟨false, fun i hi => by simpa using yes i hi⟩
      · exact ⟨true, fun i hi => by simpa using no i hi⟩

/-- Conditional strengthening. Every single mask occurs exactly once. -/
theorem once_of_period {P : Nat} {J : Nat → Nat} (h : Schedule P J) {T : Nat}
    (per : ∀ t ≥ T, center (t+P) = center t) (k : Nat) :
    ∃ A, ∀ a ≥ A, ∀ w, Once (Sample marked J a P) k w := by
  obtain ⟨A, flip⟩ := h.2 k
  have fixed (a n : Nat) (ha : T ≤ a) : center (a+2*P*n) = center a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, show a+2*P*n+2*P = a+2*P*n+P+P by omega,
        per _ (by omega), per _ (by omega), ih]
  have holds (a n : Nat) (ha : T ≤ a) : change (a+2*P*n) = change a := by
    unfold change
    rw [fixed a n ha, show a+2*P*n+1=a+1+2*P*n by omega, fixed _ _ (by omega)]
  refine ⟨max A T, fun a ha => triangular _ k (fun i hi n => ?_)⟩
  have comp := flip a (by omega) i hi n
  unfold Sample at comp
  unfold Sample marked
  rw [comp, holds a _ (by omega), holds a n (by omega)]
  cases change a <;> simp


/-- Consecutive complete blocks have identical dropped and added words. -/
theorem sliding {f : Nat → Nat → Bool} {J : Nat → Nat} {a P k : Nat}
    (old : ∀ w, Once (Sample f J a P) k w)
    (new : ∀ w, Once (Sample f J (a+2*P) P) k w) :
    ∀ i, i < k → f (J i) (a+2*P*2^k) = f (J i) a := by
  let w := fun i => f (J i) (a+2*P*2^k)
  obtain ⟨n,hn,fit,_⟩ := old w
  suffices n = 0 by
    subst n
    intro i hi
    simpa [w, Sample] using (fit i hi).symm
  obtain ⟨m,_,_,only⟩ := new w
  have last (r : Nat) (hr : 0 < r) (hr' : r ≤ 2^k) (ok : ∀ i, i < k → Sample f J a P i r = w i) :
      r - 1 = m := by
    refine only (r-1) (by omega) (fun i hi => ?_)
    unfold Sample
    rw [show a+2*P+2*P*(r-1) = a+2*P*r by
      rw [Nat.add_assoc, Nat.add_comm (2*P), ← Nat.mul_succ, show (r-1).succ = r by omega]]
    exact ok i hi
  have back := last (2^k) (Nat.two_pow_pos _) (by omega) fun _ _ => rfl
  by_cases zero : n = 0
  · exact zero
  · have := last n (by omega) (by omega) fit
    omega

theorem period_of_change {T L : Nat} (hl : 0 < L)
    (same : ∀ t ≥ T, change (t+L) = change t) : Rule30Jen.EventuallyPeriodic center := by
  have diff (n : Nat) : xor (center (T+n+L)) (center (T+n)) = xor (center (T+L)) (center T) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have q := same (T+n) (by omega)
      unfold change at q
      rw [← Nat.add_assoc, show T+n+1+L=T+n+L+1 by omega, ← ih]
      revert q
      cases center (T+n) <;> cases center (T+n+1) <;>
        cases center (T+n+L) <;> cases center (T+n+L+1) <;> decide
  refine ⟨T,L+L,by omega,fun t ht => ?_⟩
  have q := (diff (t+L-T)).trans (diff (t-T)).symm
  rw [show T+(t+L-T)=t+L by omega, show T+(t-T)=t by omega] at q
  rw [← Nat.add_assoc]
  revert q
  cases center t <;> cases center (t+L) <;> cases center (t+L+L) <;> decide

/-- A run of complete masks continuing forever implies a centre period, possibly larger than P. -/
theorem period_of_complete {P k : Nat} {J : Nat → Nat} (h : Schedule P J)
    (hp : 0 < P) (hk : 0 < k) {T : Nat}
    (full : ∀ a ≥ T, ∀ w, Once (Sample marked J a P) k w) :
    Rule30Jen.EventuallyPeriodic center := by
  obtain ⟨A, contacts⟩ := all_contacts h k
  refine period_of_change (T := max A T) (L := 2*P*2^k)
    (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (fun a ha => ?_)
  have eq := sliding (full a (by omega)) (full (a+2*P) (by omega)) 0 hk
  unfold marked at eq
  rw [sliding (contacts a (by omega)) (contacts (a+2*P) (by omega)) 0 hk] at eq
  revert eq
  cases change (a+2*P*2^k) <;> cases change a <;> cases contact (J 0) a <;> decide

/-- Any positive number of clocks can be prescribed separately at each candidate period. -/
theorem problem1_iff (width : Nat → Nat) (pos : ∀ p, 0 < p → 0 < width p) :
    Problem1 ↔ ∀ P, 0 < P → ∀ J, Schedule P J → ∀ T, ∃ a ≥ T,
      ∃ w, ¬Once (Sample marked J a P) (width P) w := by
  constructor
  · intro ap P hp J h T
    apply Classical.byContradiction
    intro none
    apply ap
    exact period_of_complete h hp (pos P hp) (T := T) fun a ha w =>
      Classical.byContradiction fun bad => none ⟨a, ha, w, bad⟩
  · rintro bad ⟨T,P,hp,per⟩
    obtain ⟨J,h⟩ := schedule_exists P hp
    obtain ⟨A,full⟩ := once_of_period h per (width P)
    obtain ⟨a,ha,w,no⟩ := bad P hp J h A
    exact no (full a ha w)


/-- The orientation predicted by extending the periodic part back one tick. -/
def continued (J : Nat → Nat) (a P i n : Nat) :=
  xor (change (a+P)) (Sample contact J a P i n)

/-- At the last mismatch the perfect list loses just its first word, which is complemented. -/
theorem last_mismatch {P k a : Nat} {J : Nat → Nat} (hp : 0 < P)
    (contacts : ∀ w, Once (Sample contact J a P) k w)
    (tail : ∀ t ≥ a+1, center (t+P) = center t)
    (bad : center (a+P) ≠ center a) :
    (∀ w, Once (continued J a P) k w) ∧
    (∀ i, Sample marked J a P i 0 = !continued J a P i 0) ∧
    (∀ i n, 0 < n → Sample marked J a P i n = continued J a P i n) := by
  have step (t : Nat) (ht : a+1 ≤ t) : change (t+P) = change t := by
    unfold change
    rw [tail t ht, show t+P+1=t+1+P by omega, tail _ (by omega)]
  have fixed (n : Nat) : change (a+2*P*(n+1)) = change (a+P) := by
    induction n with
    | zero => rw [Nat.mul_one, show a+2*P = a+P+P by omega, step _ (by omega)]
    | succ n ih =>
      have hh : a+1 ≤ a+2*P*(n+1) := by rw [Nat.mul_succ]; omega
      rw [Nat.mul_succ, ← Nat.add_assoc,
        show a+2*P*(n+1)+2*P = a+2*P*(n+1)+P+P by omega, step _ (by omega), step _ hh, ih]
  refine ⟨?_,?_,?_⟩
  · intro w
    have toggle (b u v : Bool) : (xor b u = v) ↔ (u = xor b v) := by
      cases b <;> cases u <;> cases v <;> decide
    simpa only [Once, continued, toggle] using contacts (fun i => xor (change (a+P)) (w i))
  · intro i
    unfold Sample marked continued
    simp only [Nat.mul_zero, Nat.add_zero, Sample, change, show a+P+1=a+1+P by omega,
      tail (a+1) (by omega)]
    revert bad
    cases center (a+P) <;> cases center a <;> cases center (a+1) <;> cases contact (J i) a <;> decide
  · intro i n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    unfold continued Sample marked
    rw [fixed]


/-- Compare adjacent clocks. The common centre bit cancels, leaving the intervening strip. -/
def strip (J : Nat → Nat) (a P i n : Nat) : Bool :=
  xor (Sample marked J a P i (2*n)) (Sample marked J a P (i+1) (2*n))

theorem strip_contact (J : Nat → Nat) (a P i n : Nat) :
    strip J a P i n =
      xor (Sample contact J a P i (2*n)) (Sample contact J a P (i+1) (2*n)) := by
  unfold strip Sample marked
  cases change (a+2*P*(2*n)) <;> simp

/-- At stride 4P, every word of k strip parities occurs once in 2^k samples. -/
theorem every_strip_word {P : Nat} {J : Nat → Nat} (h : Schedule P J) (k : Nat) :
    ∃ A, ∀ a ≥ A, ∀ w, Once (strip J a P) k w := by
  obtain ⟨A, flip⟩ := h.2 (k+1)
  refine ⟨A, fun a ha => triangular _ k (fun i hi n => ?_)⟩
  rw [strip_contact, strip_contact, Nat.mul_add, ← Nat.pow_succ',
    flip a ha (i+1) (by omega), Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc,
    flip a ha i (by omega), flip a ha i (by omega), Bool.not_not]
  cases Sample contact J a P i (2*n) <;> simp

end Ruliology.CellularAutomata.Rule30ClockWords
