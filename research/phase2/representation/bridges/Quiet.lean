import Windows
import DamageReadout

/-! A single flip, counted on disjoint pairs of ticks. -/
namespace PhaseTwo.Quiet
open PhaseTwo.Windows
open Ruliology.CellularAutomata Rule30Prize Rule30Jen Rule30DilationAndHigherMoments

/-- Each disagreement contributes zero. In an agreement, the singleton
colour specifies the sign. The two copies start at 11 and 111. -/
def charge (a : Nat) : Nat → Int
  | 0 => 0
  | i+1 => charge a i + (if DamageReadout.west (a+2*i) 0 then 0 else spinValDm (center (a+2*i)))

theorem exact_charge (a k : Nat) : tally center (2*k) a = 2 * charge a k := by
  induction k with
  | zero => simp [charge,tally]
  | succ i ih =>
    unfold tally at *
    rw [Nat.mul_succ,← Nat.add_assoc,traceDiscDm,traceDiscDm,charge,DamageReadout.named_flip _ (by decide)]
    change traceDiscDm center (a+2*i) + spinValDm (center (a+2*i)) + spinValDm (center (a+2*i+1))
      - traceDiscDm center a =
        2 * (charge a i + if xor (center (a+2*i)) (center (a+2*i+1)) then 0 else spinValDm (center (a+2*i)))
    cases center (a+2*i) <;> cases center (a+2*i+1) <;> simp [spinValDm] <;> omega

theorem odd_charge {a k : Nat} (he : 2 ∣ k) :
    OddWindow center (2*k) a ↔ charge a k % 2 = 1 := by
  unfold OddWindow
  rw [exact_charge]
  omega

/-- Aperiodicity asks whether the signed quiet count can still be odd
arbitrarily late, testing every divisibility class of even lengths. -/
def OddQuiet :=
  ∀ p, 0 < p → ∀ N, ∃ k a, N ≤ k ∧ 2*p ∣ k ∧ 2*k ≤ a ∧ a ≤ 4*k ∧
    a ≤ 2*k+12*p ∧ charge a k % 2 = 1

theorem first_quiet : Problem1 ↔ OddQuiet := by
  constructor
  · intro h p hp N
    obtain ⟨_,n,a,l,_,⟨m,rfl⟩,b,u,v,odd⟩ := odd_first.mp h (2*p) (by omega) (2*N)
    simp only [Nat.mul_assoc 2 (2*p)] at l b u v odd
    exact ⟨2*p*m,a,by omega,⟨m,rfl⟩,b,by omega,by omega,
      (odd_charge (by rw [Nat.mul_assoc]; omega)).mp odd⟩
  · rintro h ⟨T,p,hp,per⟩
    obtain ⟨k,a,l,⟨m,rfl⟩,b,_,_,odd⟩ := h p hp T
    have d : 2 ∣ 2*p*m := by rw [Nat.mul_assoc]; omega
    have e : 2*p ∣ 2*(2*p*m) := by
      refine ⟨2*m,?_⟩
      rw [←Nat.mul_assoc, Nat.mul_comm 2 (2*p), Nat.mul_assoc]
    exact even_on_tail per (by omega) e ((odd_charge d).mpr odd)

/-- Balance only needs even prefixes. -/
def Cancels :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (charge 0 n).natAbs ≤ n

private theorem zero_at (n : Nat) : centerDiscDm (2*n) = 2 * charge 0 n := by
  simpa [tally,centerDiscDm,traceDiscDm] using exact_charge 0 n

theorem second_quiet : Problem2 ↔ Cancels := by
  unfold Problem2
  simp only [← centerDiscDm_eq_prize]
  constructor
  · intro h k hk
    obtain ⟨N,b⟩ := h k hk
    refine ⟨N,fun n l => ?_⟩
    specialize b (2*n) (by omega)
    rw [zero_at,Int.natAbs_mul,show (2:Int).natAbs=2 by rfl,←Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc] at b
    omega
  · intro h k hk
    obtain ⟨N,b⟩ := h (2*k) (by omega)
    refine ⟨2*(N+k),fun n l => ?_⟩
    let m := n/2
    have step : (centerDiscDm n).natAbs ≤ 2*(charge 0 m).natAbs + 1 := by
      have tri := Int.natAbs_add_le (centerDiscDm n - centerDiscDm (2*m)) (centerDiscDm (2*m))
      rw [Int.sub_add_cancel,zero_at,Int.natAbs_mul,show (2:Int).natAbs=2 by rfl] at tri
      have lip := traceDiscDm_lip_add center (2*m) (n-2*m)
      rw [show 2*m+(n-2*m)=n by dsimp [m]; omega] at lip
      change (centerDiscDm n-centerDiscDm (2*m)).natAbs ≤ _ at lip
      rw [zero_at] at lip
      dsimp [m] at *
      omega
    have w := Nat.mul_le_mul_left k step
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm k 2] at w
    specialize b m (by dsimp [m]; omega)
    dsimp [m] at *
    omega

theorem joint : Problem1 ∧ Problem2 ↔ OddQuiet ∧ Cancels := and_congr first_quiet second_quiet

#print axioms exact_charge
#print axioms joint
