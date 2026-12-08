import CornerPhysical
import CornerGateCore

/-! A quantitative deficit comparison on the true fair physical cube:
at least 2^L of the two-eastern-input faces split three to one. -/
namespace CornerPhysicalCount
noncomputable section
open CornerPhysical (N W won zero observe)
open CubeBoundary (sumx total tab)
open CornerDeficit (triples)

theorem winner_mass (L : Nat) (hL : 2≤L) :
    sumx (2*L) zero (won L)=2^L := CornerGateCore.winner_mass L hL

/-- At least 2^L winning faces in the physical adjacent-column table.
Each has size three in exactly one actual word fibre. -/
theorem physical_triples (L : Nat) (hL : 2≤L) :
    2^L ≤ total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i)) := by
  rw [←winner_mass L hL]
  exact CornerPhysical.events_le_triples L hL

/-- Combine the sharp phase-space face count with the integer table
deficit. Both multiplicities and directed pivot counts below are the
ordinary unrotated physical values. -/
theorem physical_deficit (L : Nat) :
    let C := tab (N L) zero (PhysicalEntropy.label L)
    let q := total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i))
    2^((N L)*2^(N L)-C.changes) * 27^q ≤
      CubeBoundary.factors (W L) (fun i => (C.fibre i).mass^(C.fibre i).mass)*16^q := by
  dsimp only
  let n := N L
  let A := tab n zero (observe L)
  let C := tab n zero (PhysicalEntropy.label L)
  have cover : A.covered (W L) := CubeBoundary.tab_covered _ _ _ _ (fun _ => PhysicalEntropy.encode_lt ..)
  have edges := CubeBoundary.Table.edge_partition (W L) A cover
  have changes : A.changes=C.changes := CornerOrder.changes_order (2*L) zero (PhysicalEntropy.label L)
  have mass (i : Nat) : (A.fibre i).mass=(C.fibre i).mass :=
    CornerOrder.mass_order (2*L) zero (PhysicalEntropy.label L) i
  have exp : (N L)*2^(N L)-C.changes = total (W L) (fun i => (A.fibre i).edges) := by
    change total (W L) (fun i => (A.fibre i).edges) + A.changes = (N L)*2^(N L) at edges
    rw [changes] at edges
    omega
  have raw := CornerDeficit.word_deficit A (W L)
  simp only [mass] at raw
  rw [exp]
  exact raw


private theorem reduce_exponent (a m k q : Nat) (hk : k≤q)
    (full : a*27^q ≤ m*16^q) : a*27^k ≤ m*16^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at full
  have extra : 16^j ≤ 27^j := Nat.pow_le_pow_left (by decide : 16≤27) j
  have bound := Nat.le_trans (Nat.mul_le_mul_left (a*27^k) extra) full
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide : 0<16))

/-- Quantitative strict deficit, entirely in natural numbers, for every
physical adjacent pair of length L+1 with L ≥ 2. -/
theorem physical_product (L : Nat) (hL : 2≤L) :
    let T := tab (N L) zero (PhysicalEntropy.label L)
    2^(total (W L) (fun i => (T.fibre i).edges)) * 27^(2^L) ≤
      CubeBoundary.factors (W L) (fun i => (T.fibre i).mass^(T.fibre i).mass) * 16^(2^L) := by
  dsimp only
  let T := tab (N L) zero (PhysicalEntropy.label L)
  have covered : T.covered (W L) := CubeBoundary.tab_covered _ _ _ _ (fun _ => PhysicalEntropy.encode_lt ..)
  have partition := CubeBoundary.Table.edge_partition (W L) T covered
  have exp : total (W L) (fun i => (T.fibre i).edges)=(N L)*2^(N L)-T.changes := by
    change total (W L) (fun i => (T.fibre i).edges) + T.changes = (N L)*2^(N L) at partition
    omega
  rw [exp]
  exact reduce_exponent _ _ _ _ (physical_triples L hL) (physical_deficit L)

end
end CornerPhysicalCount
