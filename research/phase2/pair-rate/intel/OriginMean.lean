import PhysicalEntropy
import CubeRotation

/-! Transfer each shifted pivotal event to the same origin of a finite
uniform ring. Only the background is periodized; the damage flips one site. -/
namespace OriginMean

open PhysicalEntropy (row hit label Bits)
open FlipRecord (pairWord shifted reached)
open CubeBoundary (sumx total tab factors rot)

def ring (L : Nat) (u : Bits) (q : Int) :=
  u (((q+L+1) % ((2*L+2:Nat):Int)).toNat)

theorem ring_inside (L : Nat) (u : Bits) (q : Int)
    (lo : -(L:Int)-1 ≤ q) (hi : q ≤ (L:Int)) : row L u q = ring L u q := by
  have inside : -(L:Int)-1 ≤ q ∧ q ≤ (L:Int) := ⟨lo,hi⟩
  simp only [row,ite_eq_left inside,ring,
    Int.emod_eq_of_lt (show 0 ≤ q+L+1 by omega) (show q+L+1 < ((2*L+2:Nat):Int) by omega)]

private theorem mod_shift (a : Int) (j n : Nat) (positive : 0<n) :
    ((a % (n:Int)).toNat + j) % n = ((a+(j:Int)) % (n:Int)).toNat := by
  have lo := Int.emod_nonneg a (by omega : (n:Int) ≠ 0)
  have lo' := Int.emod_nonneg (a+(j:Int)) (by omega : (n:Int) ≠ 0)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg lo']
  change ((((a % (n:Int)).toNat+j:Nat):Int) % n) = _
  rw [Int.natCast_add,Int.toNat_of_nonneg lo,Int.emod_add_emod]

theorem ring_rotate (L j : Nat) (u : Bits) :
    shifted (ring L u) (j:Int) = ring L (rot (2*L+2) j u) := by
  funext q
  let n := 2*L+2
  let a := q+(L:Int)+1
  have pos : 0<n := by dsimp [n]; omega
  have lo := Int.emod_nonneg a (by omega : (n:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos a (by omega : (0:Int) < n)
  have small : (a % (n:Int)).toNat < n := by omega
  change u (((q+(j:Int)+L+1) % (n:Int)).toNat) =
    rot n j u ((a % (n:Int)).toNat)
  rw [rot, ite_eq_left small,mod_shift a j n pos]
  have eq : q+(j:Int)+L+1 = a+(j:Int) := by dsimp [a]; omega
  rw [eq]

noncomputable def originHit (L : Nat) (u : Bits) (j : Nat) : Nat := by
  classical
  exact (decide (reached (ring L u) L (j+1))).toNat

theorem hit_rotate (L : Nat) (u : Bits) (j : Nat) :
    hit L u j = originHit L (rot (2*L+2) (j+1) u) j := by
  classical
  have base := FlipRecord.pair_local (row L u) (ring L u) L (ring_inside L u)
  have flipped : pairWord (FlipRecord.flip (row L u) (j+1:Nat)) L =
      pairWord (FlipRecord.flip (ring L u) (j+1:Nat)) L := by
    apply FlipRecord.pair_local
    intro q lo hi
    simp only [FlipRecord.flip,ring_inside L u q lo hi]
  have relate : reached (shifted (row L u) (j+1:Nat)) L (j+1) ↔
      reached (ring L (rot (2*L+2) (j+1) u)) L (j+1) := by
    rw [←ring_rotate]
    rw [←FlipRecord.eastern_pivotal_iff _ _ _ (by omega),
        ←FlipRecord.eastern_pivotal_iff _ _ _ (by omega),base,flipped]
  unfold hit originHit
  apply congrArg Bool.toNat
  by_cases yes : reached (shifted (row L u) (j+1:Nat)) L (j+1)
  · exact (decide_eq_true yes).trans (decide_eq_true (relate.mp yes)).symm
  · exact (decide_eq_false yes).trans (decide_eq_false (fun h => yes (relate.mpr h))).symm

/-- Tail-sum formula for one physical origin flip. Its summands are nested
historical reach events; each grid distance reached contributes one. -/
noncomputable def record (L : Nat) (u : Bits) := total L (originHit L u)

private theorem sum_total (n k : Nat) (x : Bits) (f : Bits → Nat → Nat) :
    sumx n x (fun u => total k (f u)) = total k (fun j => sumx n x (fun u => f u j)) := by
  induction k with
  | zero => simp only [total,CubeBoundary.sumx_const,Nat.mul_zero]
  | succ k ih =>
    change sumx n x (fun u => total k (f u) + f u k) =
      total k (fun j => sumx n x (fun u => f u j)) + sumx n x (fun u => f u k)
    rw [CubeBoundary.sumx_add,ih]

private theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ j<k, f j = g j) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,h k (by omega),ih (fun j hj => h j (by omega))]

private theorem reached_down (r : FlipRecord.Row) (L j k : Nat) (le : j ≤ k)
    (hk : reached r L k) : reached r L j := by
  obtain ⟨t,ht,p,hp,diff⟩ := hk
  exact ⟨t,ht,p,by omega,diff⟩

/-- Positive threshold d depends on an interval of exactly 2L+2 seed
sites. Thus its fair full-line probability is also its fair ring frequency
at circumference 2L+2, even when the interval crosses the ring seam. -/
theorem threshold_window (L d : Nat) (pos : 0<d) (r s : FlipRecord.Row)
    (same : ∀ p : Int, -(L:Int)-1-d ≤ p → p ≤ (L:Int)-d → r p=s p) :
    reached r L d ↔ reached s L d := by
  let a := shifted r (-(d:Int))
  let b := shifted s (-(d:Int))
  have localEq (p : Int) (lo : -(L:Int)-1 ≤ p) (hi : p ≤ L) : a p=b p := by
    exact same _ (by omega) (by omega)
  have canon (v : FlipRecord.Row) : shifted (shifted v (-(d:Int))) (d:Int) = v := by
    funext p
    exact congrArg v (by omega : p+(d:Int)+(-d:Int)=p)
  have unshiftA : shifted a d = r := canon r
  have unshiftB : shifted b d = s := canon s
  have tr := FlipRecord.pair_local a b L localEq
  have fl : pairWord (FlipRecord.flip a d) L = pairWord (FlipRecord.flip b d) L := by
    apply FlipRecord.pair_local
    intro p lo hi
    simp only [FlipRecord.flip,localEq p lo hi]
  rw [←unshiftA,←unshiftB,←FlipRecord.eastern_pivotal_iff _ _ _ pos,
      ←FlipRecord.eastern_pivotal_iff _ _ _ pos,tr,fl]

theorem outside_reach (L d : Nat) (far : L<d) (r : FlipRecord.Row) : ¬reached r L d := by
  rintro ⟨t,ht,p,hp,diff⟩
  apply diff
  apply Ruliology.CellularAutomata.Rule30LightCone.evol_window
  intro q hlow hhigh
  simp [FlipRecord.flip,show q ≠ 0 by omega]

private theorem total_one_prefix (k s : Nat) :
    total k (fun j => (decide (j<s)).toNat) = min k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,ih]
    by_cases lt : k<s
    · simp only [decide_eq_true lt,Bool.toNat_true]
      omega
    · simp only [decide_eq_false lt,Bool.toNat_false]
      omega

/-- The numerical record is the largest positive displacement reached,
with 0 when none was reached. This identifies it without expected values. -/
theorem record_tail (L : Nat) (u : Bits) (d : Nat) (pos : 0<d) (small : d≤L) :
    d ≤ record L u ↔ reached (ring L u) L d := by
  classical
  have initialSegment (k : Nat) :
      ∃ s ≤ k, (∀ j < k, (j<s ↔ reached (ring L u) L (j+1))) := by
    induction k with
    | zero => exact ⟨0,by omega,fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨s,sk,prior⟩ := ih
      by_cases last : reached (ring L u) L (k+1)
      · exact ⟨k+1,by omega,fun j hj => ⟨fun _ => reached_down _ _ _ _ (by omega) last,fun _ => hj⟩⟩
      · refine ⟨s,by omega,fun j hj => ?_⟩
        by_cases endAt : j=k
        · subst j; exact ⟨fun h => by omega,fun h => (last h).elim⟩
        · exact prior j (by omega)
  obtain ⟨s,smallS,hs⟩ := initialSegment L
  have value : record L u = s := by
    unfold record
    rw [total_congr L (originHit L u) (fun j => (decide (j<s)).toNat) (fun j hj => ?_),
      total_one_prefix, Nat.min_eq_right smallS]
    unfold originHit
    by_cases lt : j<s
    · exact congrArg Bool.toNat ((decide_eq_true ((hs j hj).mp lt)).trans (decide_eq_true lt).symm)
    · exact congrArg Bool.toNat ((decide_eq_false (fun h => lt ((hs j hj).mpr h))).trans (decide_eq_false lt).symm)
  rw [value, ← show d-1<s ↔ reached (ring L u) L d by simpa [show d-1+1=d by omega] using hs (d-1) (by omega)]
  omega


/-- Exact re-rooting: summing all translated physical pivot events over the
fair seed cube gives the sum of the numerical records of one origin flip. -/
theorem recenter_mean (L : Nat) (x : Bits) :
    sumx (2*L+2) x (fun u => total L (hit L u)) =
      sumx (2*L+2) x (record L) := by
  unfold record
  rw [sum_total,sum_total]
  apply total_congr
  intro j _
  rw [CubeBoundary.sumx_congr _ _ (fun u => hit_rotate L u j)]
  exact CubeBoundary.sumx_rotate (2*L+2) (j+1) x (fun u => originHit L u j) (by omega)

/-- The finite entropy of the physical two-column trace, bounded by its
compulsory western information and the mean maximum leftward reach of
one single-site perturbation, in an exact product of natural numbers. -/
theorem entropy_origin_record (L : Nat) :
    let n := 2*L+2
    let x : Bits := fun _ => false
    let T := tab n x (label L)
    2^(n*2^n) ≤
      2^(2^n*(L+2) + sumx n x (record L)) *
      factors (4^(L+1)) (fun i => (T.fibre i).mass ^ (T.fibre i).mass) := by
  dsimp only
  have bound := PhysicalEntropy.entropy_reach L
  dsimp only at bound
  rwa [recenter_mean] at bound

end OriginMean
