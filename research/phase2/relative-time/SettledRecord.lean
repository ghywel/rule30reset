import Ruliology.CellularAutomata.Rule30ErrorEdge

/-! One ordinary full-line row realizes the final phases of all the singleton's
    western wheels from tick zero. Its first discrepancy with the seed reads
    the permanently settled prefix without choosing a common lag. -/
namespace SettledRecord

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30Realization
open Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30ErrorEdge

private noncomputable def onset (j : Nat) := Classical.choose (D_periodic j)

private theorem repeats (j t : Nat) (ht : onset j ≤ t) :
    D j (t+2^j) = D j t := Classical.choose_spec (D_periodic j) t ht

/-- Move forward by a whole number of periods into the final phase. -/
noncomputable def finalWheel (j t : Nat) : Bool := D j (t+onset j*2^j)

theorem final_period (j t : Nat) : finalWheel j (t+2^j) = finalWheel j t := by
  unfold finalWheel
  rw [show t+2^j+onset j*2^j = (t+onset j*2^j)+2^j by omega]
  have h := Nat.le_mul_of_pos_right (onset j) (Nat.two_pow_pos j)
  exact repeats j _ (by omega)

theorem final_agrees (j t : Nat) (ht : onset j ≤ t) : finalWheel j t = D j t :=
  periodic_mul (repeats j) (onset j) t ht

private theorem read_late (j k t n : Nat) (hj : j ≤ k) (hn : onset j ≤ n) :
    finalWheel j t = D j (t+n*2^k) := by
  have hp : 2^k = 2^(k-j)*2^j := by rw [← Nat.pow_add, show k-j+j=k by omega]
  have h := periodic_mul (T:=0) (f:=finalWheel j) (fun u _ => final_period j u)
    (n*2^(k-j)) t (by omega)
  rw [Nat.mul_assoc,← hp] at h
  have large := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  exact h.symm.trans (final_agrees j _ (by omega))

theorem final_recurrence : Recurrence finalWheel := by
  refine ⟨fun t => by simp [finalWheel,D_zero],?_,?_⟩
  · intro t
    simp only [finalWheel, D_zero,Bool.true_or]
    rw [show t+1+onset 1*2^1 = t+onset 1*2^1+1 by omega, D_one]
  · intro j t
    let n := max (onset j) (max (onset (j+1)) (onset (j+2)))
    have h₀ : onset j ≤ n := Nat.le_max_left _ _
    have h₁ : onset (j+1) ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h₂ : onset (j+2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    rw [read_late _ (j+2) (t+1) _ (by omega) h₂,
      read_late j (j+2) t _ (by omega) h₀,read_late (j+1) (j+2) t _ (by omega) h₁,
      read_late (j+2) (j+2) t _ (by omega) h₂,
      show t+1+n*2^(j+2) = t+n*2^(j+2)+1 by omega,D_step]

noncomputable def referenceRow (p : Int) : Bool :=
  if p < 0 then false else finalWheel p.toNat 0

/-- Every reference wheel is an ordinary full-line Rule 30 observation. -/
theorem physical_reference (j t : Nat) :
    Ld referenceRow 0 j t = finalWheel j t := by
  have h := Ld_recurrence (x:=referenceRow) (anchor:=0) (fun p hp => by simp [referenceRow,hp])
  have initial : Agree (Ld referenceRow 0) finalWheel (j+1) 0 := by
    intro i _
    simp [Ld,evol,referenceRow]
  simpa using agree_after h final_recurrence initial t j (by omega)

private theorem seed_recurrence : Recurrence D :=
  ⟨fun t => by rw [D_zero,D_zero],fun t => by rw [D_one,D_zero]; rfl,D_step⟩

/-- Equality of the two physical prefixes today iff every singleton
    wheel in that prefix repeats forever from today with its own clock. -/
theorem settled_prefix_iff (m t : Nat) :
    Agree D (Ld referenceRow 0) m t ↔
    ∀ j, j < m → ∀ u, t ≤ u → D j (u+2^j) = D j u := by
  constructor
  · intro eq
    have h : Agree D finalWheel m t := fun j hj => (eq j hj).trans (physical_reference j t)
    have later (j u : Nat) (hj : j < m) (hu : t ≤ u) : D j u = finalWheel j u := by
      have e := agree_after seed_recurrence final_recurrence h (u-t) j hj
      rwa [show t+(u-t)=u by omega] at e
    intro j hj u hu
    rw [later j (u+2^j) hj (Nat.le_trans hu (Nat.le_add_right _ _)),later j u hj hu,final_period]
  · intro per j hj
    rw [physical_reference]
    exact (periodic_mul (per j hj) (onset j) t (Nat.le_refl t)).symm

end SettledRecord
