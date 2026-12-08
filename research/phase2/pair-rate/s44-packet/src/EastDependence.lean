import CollisionBits

/-! The exact information deficit in the single-flip bound. Given a word,
the uniform law on its seed fibre has entropy log₂ m. The number of directed
internal bit edges divided by m is the sum of the remaining one-coordinate
entropies when every other coordinate is known. Their difference is the
conditional dual total correlation, averaged here over actual pair words. -/
namespace EastDependence
noncomputable section
open CubeBoundary (tab sumx total)
open PhysicalEntropy (label)
open ShannonRecord (physicalMass weightedLog wordBits)

def inside (L : Nat) : Nat :=
  total (4^(L+1)) (fun i => ((tab (2*L+2) (fun _ => false) (label L)).fibre i).edges)

/-- Every directed flip internal to a physical word fibre is an eastern bit.
The complement among eastern bits counts the single-flip mean west record. -/
theorem inside_record (L : Nat) :
    inside L + sumx (2*L+2) (fun _ => false) (OriginMean.record L) =
      L * 2^(2*L+2) := by
  let n := 2*L+2
  let x : PhysicalEntropy.Bits := fun _ => false
  have partition := CubeBoundary.Table.edge_partition (4^(L+1)) (tab n x (label L))
    (CubeBoundary.tab_covered n x (label L) _ (fun _ => PhysicalEntropy.encode_lt ..))
  rw [CubeBoundary.changes_tab, CubeBoundary.sumx_congr n x (fun u => PhysicalEntropy.pivotal_total L u),
      CubeBoundary.sumx_add n x (fun _ => L+2) (fun u => total L (PhysicalEntropy.hit L u)),
      CubeBoundary.sumx_const, OriginMean.recenter_mean] at partition
  change inside L + (2^n*(L+2) + sumx n x (OriginMean.record L)) = n*2^n at partition
  rw [show n = (L+2)+L by dsimp [n]; omega, Nat.add_mul] at partition
  dsimp [n,x] at partition ⊢
  rw [Nat.mul_comm (2^((L+2)+L)) (L+2)] at partition
  rw [show (L+2)+L=2*L+2 by omega] at partition
  omega

def posteriorDependence (L : Nat) : ℝ :=
  weightedLog (4^(L+1)) (physicalMass L) / ((2:ℝ)^(2*L+2) * Real.log 2)
    - (inside L:ℝ)/(2:ℝ)^(2*L+2)

def meanRecord (L : Nat) : ℝ :=
  (sumx (2*L+2) (fun _ => false) (OriginMean.record L):ℝ)/(2:ℝ)^(2*L+2)

/-- Mean single-flip reach equals the information actually observed from the
east plus the dependence left among seed bits after conditioning on the word. -/
theorem mean_record_decomposition (L : Nat) :
    meanRecord L = CollisionBits.excess L + posteriorDependence L := by
  have h : (inside L:ℝ) + (sumx (2*L+2) (fun _ => false) (OriginMean.record L):ℝ)
       = (L:ℝ) * (2:ℝ)^(2*L+2) := by exact_mod_cast inside_record L
  have pos : 0 < (2:ℝ)^(2*L+2) := by positivity
  have quotient := congrArg (fun z : ℝ => z/(2:ℝ)^(2*L+2)) h
  rw [add_div,mul_div_cancel_right₀ _ pos.ne'] at quotient
  unfold meanRecord CollisionBits.excess wordBits posteriorDependence
  push_cast
  linarith only [quotient]

theorem posterior_nonneg (L : Nat) : 0 ≤ posteriorDependence L := by
  have h := (CollisionBits.collision_entropy_record L).2
  change CollisionBits.excess L ≤ meanRecord L at h
  linarith [mean_record_decomposition L]

end
end EastDependence
