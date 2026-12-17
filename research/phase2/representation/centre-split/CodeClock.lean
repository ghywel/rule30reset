import Rhythm
import Ruliology.CellularAutomata.Rule30GateClocks

/-!
# Exact periods of the western code

F(K,h) maps the h western digits after the length-K stripe to the h
centre readings after tick K. For h positive in the shielded range we
characterise F(K,h) = F(K+p,h), including the converse, at any single K.
This uses the OR specialisation of the kit's Rule30GateClocks and its
record-charge bound. The odd-edge initial exponents are the elementary
identity in Rule30OddEdgePeriods.initial_exponents.

Compare Söderman's moving tower in Rule30ThirdDeparture and
Rule30DepartureClock, read in double steps beyond a first odd defect.
Here a virtual pair embeds the entire suffix, even when it continues
the stripe, in the ordinary single-step right-edge clock.
-/
namespace SplitForecast.CodeClock
open Stripe
open Ruliology.CellularAutomata
open Rule30GateClocks (orbit col PrefixPer prefixExp prefix_period_iff)

def gates (_ : Nat) (b c : Bool) := b || c

def suffix (x : Film) (K : Nat) : Row := fun j => x 0 (-1-↑(K+j))

/-- Two stripe lengths induce the same h-digit permutation. -/
def Repeats (K h p : Nat) : Prop :=
  ∀ (x y : Film), Rule x → Rule y → Prefix x K → Prefix y (K+p) →
    (∀ j < h, suffix x K j = suffix y (K+p) j) →
    ∀ j < h, x (K+j+1) 0 = y (K+p+j+1) 0

private def phase (K : Nat) := decide (K%2 = 1)

/-- Bit zero is permanently black and bit one alternates. -/
def edge (x : Film) (K : Nat) : Row
  | 0 => true
  | 1 => phase K
  | j+2 => suffix x K j

variable {x y : Film} {z : Row} {K h m p : Nat}

private theorem tip (a : z 0 = true) (t : Nat) : orbit gates z t 0 = true := by
  induction t with
  | zero => exact a
  | succ t ih => simp [orbit,Rule30GateClocks.step,gates,ih]

private theorem toggles (a : z 0 = true) (t : Nat) :
    orbit gates z t 1 = (z 1 ^^ phase t) ∧ orbit gates z t 2 = (z 2 ^^ phase t) := by
  induction t with
  | zero => simp [orbit,phase]
  | succ t ih =>
    have f : phase (t+1) = !phase t := by unfold phase; grind
    simp [orbit,Rule30GateClocks.step,gates,tip a,ih.1,ih.2,f]

private theorem near (hx : Rule x) (a : Prefix x K) (t : Nat) (ht : t < K) :
    x t (-1-↑(K-t-1)) = orbit gates (edge x K) t 1 := by
  rw [stripe_at hx a _ _ (by omega),(toggles (z:=edge x K) rfl t).1]
  unfold stripe
  change _ = (phase K ^^ phase t)
  unfold phase
  grind

private theorem shielded (hx : Rule x) (a : Prefix x K) (t : Nat) (ht : t < K) :
    (x t (-1-↑(K-t-1)) || x t (-1-↑(K-t-1)+1)) = true := by
  rw [stripe_at hx a _ _ (by omega)]
  by_cases e : K-t = 1
  · simp [e,stripe]
  rw [show -1-↑(K-t-1)+(1:Int) = -1-↑(K-t-2) by omega, stripe_at hx a _ _ (by omega)]
  unfold stripe
  grind

/-- The suffix in a frame moving east at unit speed. -/
theorem moving (hx : Rule x) (a : Prefix x K) :
    ∀ t ≤ K, ∀ j : Nat, x t (-1-↑(K-t+j)) = orbit gates (edge x K) t (j+2) := by
  intro t
  induction t with
  | zero => intro _ j; rfl
  | succ t ih =>
    intro ht j
    have prev := ih (by omega)
    rw [hx,show -1-↑(K-(t+1)+j)-(1:Int) = -1-↑(K-t+j) by omega,prev,
      orbit,Rule30GateClocks.step,gates]
    match j with
    | 0 =>
      rw [show K-(t+1)+0 = K-t-1 by omega,shielded hx a t ht,tip (z:=edge x K) rfl]
      simp
    | 1 =>
      rw [show -1-(↑(K-(t+1)+1):Int)+1 = -1-↑(K-t-1) by omega,
        show K-(t+1)+1=K-t+0 by omega,prev,near hx a t ht]
    | j+2 =>
      rw [show -1-(↑(K-(t+1)+(j+2)):Int)+1 = -1-↑(K-t+j) by omega,
        show K-(t+1)+(j+2)=K-t+(j+1) by omega,prev,prev]

/-- In the shielded range, equality of outputs is exactly equality of inputs. -/
private theorem compare (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K) (short : h < 4*m) :
    (∀ j < h, x (K+j+1) 0 = y (K+j+1) 0) ↔
      ∀ j < h, suffix x K j = suffix y K j := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step (q : ∀ j < h, suffix x K j = suffix y K j) :
        x (K+h+1) 0 = y (K+h+1) 0 ↔ suffix x K h = suffix y K h := by
      apply (read_next hx hy a b wide short _).2
      intro j hj
      by_cases l : j < K
      · exact (a j l).trans (b j l).symm
      have eq := q (j-K) (by omega)
      unfold suffix at eq
      rwa [show K+(j-K)=j by omega] at eq
    rw [Nat.forall_lt_succ_right,Nat.forall_lt_succ_right,ih (by omega)]
    exact and_congr_right step

private theorem realise (K : Nat) (z : Row) :
    ∃ x, Rule x ∧ Prefix x K ∧ ∀ j : Nat, suffix x K j = z (j+2) := by
  let r (i : Int) := if -↑K ≤ i then stripe (-i-1).toNat else z ((-i-1).toNat-K+2)
  refine ⟨grow r,fun _ _ => rfl,?_,?_⟩
  · intro j hj
    simp only [grow,r,ite_eq_left (show -↑K ≤ -1-(j:Int) by omega),
      show (-(-1-(j:Int))-1).toNat = j by omega]
  · intro j
    simp only [suffix,grow,r,ite_eq_right (show ¬ -↑K ≤ -1-(↑(K+j):Int) by omega),
      show (-(-1-(↑(K+j):Int))-1).toNat-K=j by omega]

/-- After p ticks of the longer stripe, read the same length-K code
with the transported suffix. -/
private theorem shift_iff (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y (K+p))
    (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (same : ∀ j < h, suffix x K j = suffix y (K+p) j) :
    (∀ j < h, x (K+j+1) 0 = y (K+p+j+1) 0) ↔
    ∀ j < h, orbit gates (edge y (K+p)) p (j+2) = edge y (K+p) (j+2) := by
  let u : Film := fun t i => y (p+t) i
  have hu : Rule u := fun t i => hy (p+t) i
  have c : Prefix u K := fun i hi => stripe_at hy b p i (by omega)
  have eq (j : Nat) : u (K+j+1) 0 = y (K+p+j+1) 0 := by
    unfold u
    rw [show p+(K+j+1) = K+p+j+1 by omega]
  simp only [← eq]
  rw [compare hx hu a c wide short]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have q := moving hy b p (by omega) j
  rw [show K+p-p=K by omega] at q
  change suffix u K j = _ at q
  rw [same j hj,q,edge]
  exact eq_comm

private def PhaseReturn (b : Bool) (h p : Nat) :=
  ∀ z : Row, z 0 = true → z 1 = b → ∀ j < h, orbit gates z p (j+2) = z (j+2)

private theorem at_phase (wide : 7*m+2 ≤ K) (short : h < 4*m) :
    Repeats K h p ↔ PhaseReturn (phase (K+p)) h p := by
  constructor
  · intro rep z hz hb
    obtain ⟨x,hx,a,xs⟩ := realise K z
    obtain ⟨y,hy,b,ys⟩ := realise (K+p) z
    have eq : edge y (K+p) = z := by
      funext j
      match j with
      | 0 => exact hz.symm
      | 1 => exact hb.symm
      | j+2 => exact ys j
    have s (j : Nat) (_ : j < h) := (xs j).trans (ys j).symm
    have ret := (shift_iff hx hy a b wide short s).mp (rep x y hx hy a b s)
    rwa [eq] at ret
  · intro ret x y hx hy a b s
    exact (shift_iff hx hy a b wide short s).mpr (ret (edge y (K+p)) rfl rfl)

private theorem add (z : Row) (s t : Nat) :
    orbit gates z (s+t) = orbit gates (orbit gates z s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,orbit,ih]; rfl

private theorem cancel {u v : Row} (a : u 0 = v 0) (b : u 1 = v 1)
    (eq : ∀ j < h, orbit gates u 1 (j+2) = orbit gates v 1 (j+2)) :
    ∀ i < h+2, u i = v i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact a
    | 1 => exact b
    | j+2 =>
      have p := eq j (by omega)
      change (u (j+2) ^^ (u (j+1) || u j)) = (v (j+2) ^^ (v (j+1) || v j)) at p
      rw [ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)] at p
      exact Bool.xor_left_inj.mp p

private theorem all_phases {b : Bool} (hh : 0 < h) (r : PhaseReturn b h p) (hz : z 0 = true) :
    ∀ i < h+2, orbit gates z p i = z i := by
  let u : Row := fun i => if i=0 then true else b
  have even : phase p = false := by
    have f := r u rfl rfl 0 hh
    rw [(toggles (z:=u) rfl p).2] at f
    cases c : u 2 <;> simpa [c] using f
  have a : orbit gates z p 0 = z 0 := (tip hz _).trans hz.symm
  have d : orbit gates z p 1 = z 1 := by rw [(toggles hz p).1,even,Bool.xor_false]
  by_cases q : z 1 = b
  · intro i hi
    match i with
    | 0 => exact a
    | 1 => exact d
    | j+2 => exact r z hz q j (by omega)
  have w : orbit gates z 1 1 = b := by
    change (z 1 ^^ (z 0 || false)) = b
    rw [hz]
    exact (by decide : ∀ u v : Bool, u ≠ v → (u ^^ (true || false)) = v) _ _ q
  apply cancel a d
  intro j hj
  rw [← add,Nat.add_comm p 1,add]
  exact r _ (tip hz _) w _ hj

/-- Even at just one shield length K the code repeats exactly at the
common return times of all odd (h+2)-digit OR edge words. -/
theorem repeats_iff (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h p ↔ ∀ z : Row, z 0 = true → PrefixPer gates z (h+2) p := by
  rw [at_phase wide short]
  constructor
  · intro r z hz i hi t
    cases i with
    | zero => rfl
    | succ j =>
      change orbit gates z (t+p) j = orbit gates z t j
      rw [add]
      exact all_phases hh r (tip hz _) j (by omega)
  · intro all z hz _ j hj
    have e := all z hz (j+3) (by omega) 0
    rw [Nat.zero_add] at e
    exact e

theorem divides_iff (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h p ↔ ∀ z : Row, z 0 = true → 2 ^ prefixExp gates z (h+2) ∣ p := by
  simp only [repeats_iff wide short hh,prefix_period_iff]

private theorem initial (z : Row) (hz : z 0 = true) :
    prefixExp gates z 2 = 1 ∧ prefixExp gates z 3 = 1 := by
  cases u : z 1 <;>
    simp [prefixExp,Rule30GateClocks.force,Rule30GateClocks.xsum,col,orbit,
      Rule30GateClocks.step,gates,hz,u]

/-- The first two or three bits cost one exponent. Apply the gate-clock
window bound to the remaining even number of bits. -/
theorem upper (z : Row) (hz : z 0 = true) (h : Nat) :
    prefixExp gates z (h+2) ≤ 1 + h/2 + Rule30RecordCharge.Q 1 (h/2) := by
  have f : prefixExp gates z (2+h%2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one h with p|p
    · rw [p]; exact (initial z hz).1
    · rw [p]; exact (initial z hz).2
  have u := (Rule30GateClocks.prefix_window_bound gates z (2+h%2) (h/2)).1
  rw [f, show 2+h%2+2*(h/2)=h+2 by omega] at u
  omega

theorem half_rate (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h (2 ^ (1 + h/2 + Rule30RecordCharge.Q 1 (h/2))) := by
  exact (divides_iff wide short hh).mpr fun z hz => Nat.pow_dvd_pow 2 (upper z hz h)

private def unit : Row := fun i => decide (i=0)

/-- The unit input has outermost one at position 2t in these coordinates. -/
private theorem reach (t : Nat) :
    orbit gates unit t (2*t) = true ∧ ∀ i > 2*t, orbit gates unit t i = false := by
  induction t with
  | zero =>
    refine ⟨rfl,fun i hi => ?_⟩
    exact decide_eq_false (by omega : ¬ i=0)
  | succ t ih =>
    constructor
    · rw [show 2*(t+1)=2*t+2 by omega,orbit,Rule30GateClocks.step,gates,ih.1,
          ih.2 _ (by omega)]
      simp
    · intro i hi
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
      rw [orbit,Rule30GateClocks.step,gates,ih.2 _ (by omega),ih.2 _ (by omega),
          ih.2 _ (by omega)]
      rfl

/-- Code periods grow without bound. This uses the same two outermost
black cells as the edge period lower bound in Rule30RightPeriods. -/
theorem lower (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h)
    (hp : 0 < p) (r : Repeats K h p) : h+2 < 2*p := by
  have f := (repeats_iff wide short hh).mp r unit rfl
  apply Classical.byContradiction
  intro n
  obtain ⟨k,rfl⟩ : ∃ k, p = k+1 := ⟨p-1,by omega⟩
  have last : orbit gates unit (k+1) (2*k+1) = true := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,orbit,Rule30GateClocks.step,gates,
        (reach (k+1)).2 _ (by omega),show 2*k+1+1=2*(k+1) by omega,(reach _).1]
      rfl
  have e := f (2*k+1+1) (by omega) 0
  rw [Nat.zero_add] at e
  change orbit gates unit (k+1) (2*k+1) = unit (2*k+1) at e
  rw [last] at e
  simp [unit] at e

private theorem maximiser (h n : Nat)
    (bound : ∀ z : Row, z 0 = true → prefixExp gates z (h+2) ≤ n) :
    ∃ z : Row, z 0 = true ∧
      ∀ u : Row, u 0 = true → prefixExp gates u (h+2) ≤ prefixExp gates z (h+2) := by
  induction n with
  | zero =>
    exact ⟨unit,rfl,fun u hu => Nat.le_trans (bound u hu) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hit : ∃ z : Row, z 0 = true ∧ prefixExp gates z (h+2) = n+1
    · obtain ⟨z,hz,eq⟩ := hit
      exact ⟨z,hz,by rw [eq]; exact bound⟩
    apply ih
    intro u hu
    have ne : prefixExp gates u (h+2) ≠ n+1 := fun e => hit ⟨u,hu,e⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (bound _ hu) ne)

/-- One odd edge input attains the least period of the whole h-letter
code. Its choice is independent of the admissible starting length K. -/
theorem least_period (h : Nat) (hh : 0 < h) :
    ∃ z : Row, z 0 = true ∧
      (∀ u : Row, u 0 = true → prefixExp gates u (h+2) ≤ prefixExp gates z (h+2)) ∧
      ∀ K m : Nat, 7*m+2 ≤ K → h < 4*m →
        ∀ p, Repeats K h p ↔ 2 ^ prefixExp gates z (h+2) ∣ p := by
  obtain ⟨z,hz,b⟩ := maximiser h _ (fun u hu => upper u hu h)
  refine ⟨z,hz,b,fun K m wide short p => ?_⟩
  rw [divides_iff wide short hh]
  exact ⟨fun all => all z hz,fun d u hu => Nat.dvd_trans (Nat.pow_dvd_pow 2 (b u hu)) d⟩

end SplitForecast.CodeClock
