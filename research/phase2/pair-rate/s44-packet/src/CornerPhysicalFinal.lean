import CornerPhysicalCount
import CornerBits

/-! Strict finite-horizon one-flip entropy bound with an explicit
positive gap at every L ≥ 2. -/
namespace CornerPhysicalFinal
noncomputable section
open CubeBoundary (factors total tab)
open CornerPhysical (N W zero observe)

theorem physical_product (L : Nat) (hL : 2≤L) :
    2^(EastDependence.inside L) * 27^(2^L) ≤
      factors (4^(L+1)) (fun i => ShannonRecord.physicalMass L i ^ ShannonRecord.physicalMass L i) *
        16^(2^L) :=
  CornerPhysicalCount.physical_product L hL

/-- The observed dependence gap is at least
log₂(27/16)/2^(L+2), in bits, for every L ≥ 2. -/
theorem physical_dependence_floor (L : Nat) (hL : 2≤L) :
    (2:ℝ)^L * CornerBits.faceLog / ((2:ℝ)^(2*L+2)*Real.log 2) ≤ EastDependence.posteriorDependence L :=
  CornerBits.physical_of_product L (physical_product L hL)

/-- The gap is strictly positive, for the ordinary historical record
and the actual adjacent-word entropy, starting at horizon two. -/
theorem strict_ceiling (L : Nat) (hL : 2≤L) :
    CollisionBits.excess L < EastDependence.meanRecord L := by
  have h := physical_dependence_floor L hL
  have positive := CornerBits.faceLog_pos
  have gap : 0<(2:ℝ)^L * CornerBits.faceLog / ((2:ℝ)^(2*L+2)*Real.log 2) := by positivity
  rw [EastDependence.mean_record_decomposition]
  exact lt_add_of_pos_right _ (lt_of_lt_of_le gap h)

end
end CornerPhysicalFinal
