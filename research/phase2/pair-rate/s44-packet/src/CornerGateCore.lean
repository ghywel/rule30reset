import CornerPhysical
import CubeRotation

/-! Count the corner faces by exposing the actual physical bits from east
to west. The gate at its leftmost input retains exactly one of that bit's
two branches; each intervening free input doubles the count. -/
namespace CornerGateCore
open CubeBoundary (Row write sumx points points_spec points_sum)
open PhysicalEntropy (row coordinate)
open CornerGates (Event)

private noncomputable def weight (P : Prop) : Nat := by classical exact if P then 1 else 0

private theorem local_sum (k : Nat) (x : Row) (f g : Row → Nat)
    (same : ∀ u, (∀ i, k≤i → u i=x i) → f u=g u) : sumx k x f=sumx k x g := by
  rw [←points_sum,←points_sum,List.map_congr_left (fun u hu => same u ((points_spec _ _ _).1 hu))]

private theorem read_stable (L k : Nat) (r : TracePairs.Read) (piv : r.pivot=coordinate L k)
    (x y : Row) (same : ∀ i, k≤i → x i=y i) : r.bit (row L x)=r.bit (row L y) := by
  apply r.congr
  intro q h
  by_cases inside : -(L:Int)-1≤q ∧ q≤L
  · simp only [row,ite_eq_left inside]
    apply same
    rw [piv] at h
    unfold coordinate at h
    omega
  · simp only [row,ite_eq_right inside]

private theorem different (L k : Nat) (hk : k<2*L+2) (x : Row) (r : TracePairs.Read)
    (piv : r.pivot=coordinate L k) :
    r.bit (row L (write x k false)) ≠ r.bit (row L (write x k true)) := by
  intro eq
  have atP := (r.sense _ _ (by
    intro q hq
    rw [piv] at hq
    have miss : (q+(L:Int)+1).toNat≠k ∨ q < -(L:Int)-1 := by unfold coordinate at hq; omega
    by_cases inside : -(L:Int)-1≤q ∧ q≤L
    · simp [row,inside,write,show (q+(L:Int)+1).toNat≠k by omega]
    · simp only [row,ite_eq_right inside])).1 eq
  have lo : -(L:Int)-1≤coordinate L k := by unfold coordinate; omega
  have hi : coordinate L k≤L := by unfold coordinate; omega
  have idx : (coordinate L k+L+1).toNat=k := by unfold coordinate; omega
  simp [piv,row,lo,hi,idx,write] at atP

/-- Corner read contributes one surviving branch at its pivot, irrespective
of which eastern values were already assigned. -/
private theorem one_branch (L k : Nat) (hk : k<2*L+2) (r : TracePairs.Read)
    (piv : r.pivot=coordinate L k) (x : Row) (target : Bool) (rest : Row → Prop) (M : Nat)
    (mass : ∀ b, sumx k (write x k b) (fun u => weight (rest u))=M) :
    sumx (k+1) x (fun u => weight (r.bit (row L u)=target ∧ rest u))=M := by
  classical
  have branch (b : Bool) :
      sumx k (write x k b) (fun u => weight (r.bit (row L u)=target ∧ rest u)) =
        if r.bit (row L (write x k b))=target then M else 0 := by
    by_cases matchBit : r.bit (row L (write x k b))=target
    · rw [ite_eq_left matchBit,←mass b]
      apply local_sum
      intro u hu
      rw [read_stable L k r piv u _ hu,matchBit]
      simp [weight]
    · rw [ite_eq_right matchBit]
      calc
        _ = sumx k (write x k b) (fun _ => 0) := by
          apply local_sum
          intro u hu
          rw [read_stable L k r piv u _ hu]
          simp [weight,matchBit]
        _ = 0 := by simp [CubeBoundary.sumx_const]
  rw [sumx,branch,branch]
  have diff := different L k hk x r piv
  cases h : r.bit (row L (write x k false)) <;>
    cases g : r.bit (row L (write x k true)) <;> cases target <;> simp_all

private def gates (L s : Nat) (u : Row) := ∀ i, s≤i → i<L →
  (CornerGates.read L i).bit (row L u)=false

private theorem gates_next (L s : Nat) (hs : s<L) (u : Row) :
    gates L s u ↔ (CornerGates.read L s).bit (row L u)=false ∧ gates L (s+1) u := by
  constructor
  · intro h; exact ⟨h s (by omega) hs,fun i lo hi => h i (by omega) hi⟩
  · rintro ⟨now,next⟩ i lo hi
    by_cases eq : i=s
    · exact eq ▸ now
    · exact next i (by omega) hi

private theorem lower_gates (L s m : Nat) (pos : 0<s) (ends : s+m=L) (x : Row) :
    sumx (2*m+1) x (fun u => weight (gates L s u))=2^(m+1) := by
  induction m generalizing s x with
  | zero =>
    have vac (u : Row) : gates L s u := by intro i lo hi; omega
    simp [weight,vac,CubeBoundary.sumx_const]
  | succ m ih =>
    let k := 2*(m+1)
    have kp : (CornerGates.read L s).pivot=coordinate L k := by
      simp [CornerGates.read,TracePairs.cell,coordinate,k,show s≠0 by omega]
      omega
    have shape : (fun u => weight (gates L s u)) =
       (fun u => weight ((CornerGates.read L s).bit (row L u)=false ∧ gates L (s+1) u)) := by
      funext u; rw [propext (gates_next L s (by omega) u)]
    rw [shape]
    apply one_branch L k (by dsimp [k]; omega) _ kp
    intro b
    have lower (y : Row) := ih (s+1) (by omega) (by omega) y
    change sumx (2*m+2) (write x k b) _ = _
    rw [sumx,lower,lower,Nat.pow_succ 2 (m+1),Nat.mul_two]

theorem winner_mass (L : Nat) (hL : 2≤L) : sumx (2*L) CornerPhysical.zero (CornerPhysical.won L)=2^L := by
  classical
  let k := 2*L-1
  have kp : (CornerGates.read L 0).pivot=coordinate L k := by
    simp [CornerGates.read,TracePairs.cell,coordinate,k]; omega
  have shape : CornerPhysical.won L =
      (fun u => weight ((CornerGates.read L 0).bit (row L u)=true ∧ gates L 1 u)) := by
    funext u
    have eq : Event L (row L u) ↔ (CornerGates.read L 0).bit (row L u)=true ∧ gates L 1 u := by
      constructor
      · intro h; refine ⟨h.1,?_⟩; intro i hi hmax
        simpa [CornerGates.read,TracePairs.cell,show i≠0 by omega] using h.2 i (by omega) hmax
      · rintro ⟨first,tail⟩; refine ⟨first,?_⟩; intro i hi hmax
        simpa [CornerGates.read,TracePairs.cell,show i≠0 by omega] using tail i (by omega) hmax
    simp [CornerPhysical.won,weight,eq]
  rw [shape,show 2*L=k+1 by dsimp [k]; omega]
  apply one_branch L k (by dsimp [k]; omega) _ kp
  intro b
  have rem := lower_gates L 1 (L-1) (by omega) (by omega) (write CornerPhysical.zero k b)
  rwa [show 2*(L-1)+1=k by dsimp [k]; omega,show L-1+1=L by omega] at rem

end CornerGateCore
