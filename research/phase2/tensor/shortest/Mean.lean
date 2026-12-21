module

public import Join
public import Ruliology.CellularAutomata.Rule30BinaryLimits

/-!
# A single eastern word attaining the limiting mean from below at every length

A rational p/q is a lower bound for the limiting mean exactly when
p*k ≤ q*H(k) for every k. One fixed history witnesses all these inequalities
at once. No real numbers or assumptions about periodic orbits are needed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30PulseRelay.EchoGeometry (WBAt)

def LowerRate (p q : Nat) : Prop := 0 < q ∧ ∀ k, p*k ≤ q*H k

/-- A loss of even one numerator unit on every short block would
accumulate into an improvement over the supposed lower bound. -/
theorem slow_block {p q : Nat} (h : LowerRate p q) (L : Nat) :
    ∃ x, Driven x ∧ ∀ k ≤ L, ∀ t, WBAt x t 0 k → p*k ≤ q*t := by
  classical
  by_cases good : ∃ x, Driven x ∧ ∀ k ≤ L, ∀ t, WBAt x t 0 k → p*k ≤ q*t
  · exact good
  simp only [not_exists,not_and,Classical.not_forall,Nat.not_le] at good
  let C := L*(q*(9*L))+L
  have save (n : Nat) : L*(q*H n)+n ≤ L*(p*n)+C := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n ≤ L
      · have a : H n ≤ 9*L := Nat.le_trans ((H_le_iff n _).mpr (nine n)) (by omega)
        have b := Nat.mul_le_mul_left L (Nat.mul_le_mul_left q a)
        unfold C
        omega
      obtain ⟨x,drive,worst⟩ := H_witness n
      obtain ⟨k,le,t,wall,early⟩ := good x drive
      have kp : 0 < k := by
        by_cases a : k = 0
        · simp [a] at early
        omega
      have saved := ih (n-k) (by omega)
      have w := append_H drive wall (n-k)
      rw [Nat.add_sub_of_le (by omega : k ≤ n)] at w
      have b := Nat.mul_le_mul_left L (Nat.mul_le_mul_left q (worst _ w))
      rw [Nat.mul_add,Nat.mul_add] at b
      have z := Nat.mul_le_mul_left L (show q*t+1 ≤ p*k by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      have e : L*(p*n) = L*(p*k)+L*(p*(n-k)) := by
        rw [← Nat.mul_add,← Nat.mul_add,Nat.add_sub_of_le (by omega : k ≤ n)]
      omega
  have a := Nat.mul_le_mul_left L (h.2 (C+1))
  have b := save (C+1)
  omega

private def denom : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*denom n

private theorem den (n : Nat) : 0 < denom n ∧ ∀ q : Nat, 0 < q → q ≤ n → q ∣ denom n := by
  induction n with
  | zero => exact ⟨by decide,fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [denom]
    refine ⟨Nat.mul_pos (by omega) ih.1, fun q a b => ?_⟩
    by_cases e : q = n+1
    · exact e ▸ Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih.2 q a (by omega)) (Nat.dvd_mul_left _ _)

private theorem best (q : Nat) (pos : 0 < q) :
    ∃ p, LowerRate p q ∧ ∀ r, LowerRate r q → r ≤ p := by
  have upper (b : Nat) : ∃ p, LowerRate p q ∧ ∀ r ≤ b, LowerRate r q → r ≤ p := by
    induction b with
    | zero => exact ⟨0,⟨pos,fun _ => by simp⟩,fun _ le _ => le⟩
    | succ n ih =>
      by_cases yes : LowerRate (n+1) q
      · exact ⟨n+1,yes,fun _ le _ => le⟩
      obtain ⟨p,hp,h⟩ := ih
      refine ⟨p,hp,fun r le ok => h _ ?_ ok⟩
      have ne : r ≠ n+1 := fun a => yes (a ▸ ok)
      omega
  obtain ⟨p,hp,h⟩ := upper (q*H 1)
  exact ⟨p,hp,fun r ok => h r (by simpa using ok.2 1) ok⟩

private theorem finite_mean (n : Nat) : ∃ x, Driven x ∧ ∀ k ≤ n, ∀ t, WBAt x t 0 k →
    ∀ p q, LowerRate p q → q ≤ n → p*k ≤ q*t := by
  obtain ⟨a,b⟩ := den n
  obtain ⟨r,hr,top⟩ := best _ a
  obtain ⟨x,drive,slow⟩ := slow_block hr n
  refine ⟨x,drive,fun k le t wall p q h l => ?_⟩
  obtain ⟨d,hd⟩ := b _ h.1 l
  have dp : 0 < d := by
    by_cases z : d = 0
    · simp [z] at hd; omega
    omega
  have eq : denom n = d*q := hd.trans (Nat.mul_comm _ _)
  have hit : LowerRate (d*p) (denom n) := by
    refine ⟨a,fun i => ?_⟩
    rw [eq,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h.2 i)
  have z := Nat.le_trans (Nat.mul_le_mul_right k (top _ hit)) (slow _ le _ wall)
  rw [eq,Nat.mul_assoc,Nat.mul_assoc] at z
  exact Nat.le_of_mul_le_mul_left z dp

private theorem local_wall {x y : Row} {k t : Nat} (a : Driven x) (b : Driven y)
    (agree : ∀ p : Int, 1 ≤ p → p ≤ 2*(k:Int)+t → x p = y p)
    (h : WBAt x t 0 k) : WBAt y t 0 k := by
  have e (s : Nat) (p : Int) (l : 0 ≤ p) (r : p+s ≤ 2*(k:Int)+t) :
      evol x s p = evol y s p := by
    induction s generalizing p with
    | zero =>
      by_cases z : p=0
      · subst p; exact (a _).trans (b _).symm
      exact agree _ (by omega) (by omega)
    | succ s ih =>
      by_cases z : p=0
      · subst p; exact (a _).trans (b _).symm
      rw [evol,evol,ih (p-1) (by omega) (by omega),ih p l (by omega),
        ih (p+1) (by omega) (by omega)]
  intro i lo hi
  rw [← e t _ (by omega) (by omega),← e t _ (by omega) (by omega)]
  exact h _ lo hi

/-- One initial east attains every rational lower bound on the optimal
mean, at every positive number of pairs. -/
theorem maximal_mean : ∃ x, Driven x ∧ ∀ k t, WBAt x t 0 k →
    ∀ p q, LowerRate p q → p*k ≤ q*t := by
  let x := fun n => (finite_mean n).choose
  obtain ⟨y,lim⟩ := Rule30BinaryLimits.limit_prefix (fun i j => x i (j+1))
  let east := fun p : Int => y (p-1).toNat
  let z := conf east (fun _ => true)
  have drive : Driven z := (realize _ _).2
  refine ⟨z,drive,fun k t wall p q h => ?_⟩
  obtain ⟨i,le,eq⟩ := lim (2*k+t) (k+q)
  have spec := (finite_mean i).choose_spec
  apply spec.2 _ (by omega : k ≤ i) t _ _ _ h (by omega)
  apply local_wall drive spec.1 _ wall
  intro u lo hi
  rw [show z u = y (u-1).toNat from (realize east (fun _ => true)).1 _ lo]
  have a := eq (u-1).toNat (by omega)
  rw [show ((u-1).toNat:Int)+1=u by omega] at a
  exact a.symm

end Ruliology.CellularAutomata.Rule30SharpPrefix
