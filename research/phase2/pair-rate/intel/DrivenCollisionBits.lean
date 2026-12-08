import DrivenCollision
import CollisionBits
import CubeCollision
import CubeFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.SetTheory.Cardinal.Finite

/-! Count the experiment with three *independent* fair length-L words.
The first word drives both right halves. The second and third are their
initial eastern words. The event is agreement of their masked outputs. -/
namespace DrivenCollisionBits
noncomputable section
open DrivenCollision
open CollisionBits (squares maskCollision excess)
open ShannonRecord (physicalMass)

def recode (L : Nat) : Pairs L ≃ ((Bool × Bool) × Triples L) :=
  ⟨pack,unpack,unpack_pack,pack_unpack⟩

theorem factor_four (L : Nat) : Nat.card (Pairs L) = 4 * Nat.card (Triples L) := by
  simpa [Nat.card_prod] using Nat.card_congr (recode L)

private theorem indicator (L : Nat) (u v : Seed L) :
    (decide (PhysicalEntropy.label L (CubeFin.extend u)=PhysicalEntropy.label L (CubeFin.extend v))).toNat =
      if FlipRecord.pairWord (background u) L=FlipRecord.pairWord (background v) L then 1 else 0 := by
  classical
  have e : PhysicalEntropy.label L (CubeFin.extend u)=PhysicalEntropy.label L (CubeFin.extend v) ↔
      FlipRecord.pairWord (background u) L=FlipRecord.pairWord (background v) L :=
    PhysicalEntropy.label_eq L _ _
  by_cases h : PhysicalEntropy.label L (CubeFin.extend u)=PhysicalEntropy.label L (CubeFin.extend v)
  · simp [h,e.mp h]
  · have ne : FlipRecord.pairWord (background u) L ≠ FlipRecord.pairWord (background v) L :=
      fun a => h (e.mpr a)
    simp [h,ne]

theorem square_count (L : Nat) : squares (4^(L+1)) (physicalMass L) = Nat.card (Pairs L) := by
  classical
  let P (z : Seed L × Seed L) := FlipRecord.pairWord (background z.1) L = FlipRecord.pairWord (background z.2) L
  have pairs : Nat.card (Pairs L) = ∑ x : Seed L, ∑ y : Seed L, if P (x,y) then 1 else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [pairs]
  unfold squares physicalMass
  have cover (u : CubeBoundary.Row) : PhysicalEntropy.label L u < 4^(L+1) :=
    PhysicalEntropy.encode_lt ..
  rw [CubeCollision.squared_mass_collision (2*L+2) (4^(L+1))
    (fun _ => false) (PhysicalEntropy.label L) cover,CubeFin.sumx_fin]
  apply Finset.sum_congr rfl
  intro u _
  rw [CubeFin.sumx_fin]
  apply Finset.sum_congr rfl
  intro v _
  exact indicator L u v

/-- Probability in the independent temporal/eastern/eastern experiment. -/
def agreementProbability (L : Nat) : ℝ := (Nat.card (Triples L) : ℝ) / (2:ℝ)^(3*L)

/-- Count the unrestricted triples before imposing agreement. -/
theorem sample_space (L : Nat) : Nat.card (Word L × Word L × Word L) = 2^(3*L) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [show 3*L = L+(L+L) by omega,pow_add,pow_add]

theorem mask_probability (L : Nat) : maskCollision L = agreementProbability L := by
  unfold maskCollision agreementProbability
  rw [square_count,factor_four,pow_add]
  push_cast
  ring

theorem driven_entropy_record (L : Nat) :
    -Real.log (agreementProbability L) / Real.log 2 ≤ excess L ∧
    excess L ≤ (CubeBoundary.sumx (2*L+2) (fun _ => false) (OriginMean.record L):ℝ)
      / (2:ℝ)^(2*L+2) := by
  rw [←mask_probability]
  exact CollisionBits.collision_entropy_record L

end
end DrivenCollisionBits
