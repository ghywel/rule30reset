import FirstHitLower
import OriginMean

/-! A first-arrival lower bound for the same one-origin finite fair cone
as the entropy upper bound. Recentring takes place after averaging over
the backgrounds; the flipped perturbation itself is never periodized. -/
namespace FirstHitMean
open FirstHitLower (arrival past misses occurred crossed firstCrossing)
open PhysicalEntropy (row coordinate)
open OriginMean (ring)
open FlipRecord (shifted reached)
open CubeBoundary (sumx total)
abbrev Bits := CubeBoundary.Row

private theorem source_errors (t j : Nat) (x : Bits) (hj : 0<j) (small : j≤t+1)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => occurred (row L u) t j) ≤
      2*sumx (2*L+2) x (fun u => misses (row L u) t F) := by
  dsimp only
  let L := t+1
  let k := L+1+j
  let E := fun u => misses (row L u) t F
  have hk : k<2*L+2 := by dsimp [k,L]; omega
  have site : coordinate L k=(j:Int) := by dsimp [coordinate,k]; omega
  have bound (u : Bits) : occurred (row L u) t j ≤ E u + E (CubeBoundary.flipBit u k) := by
    classical
    dsimp only [E]
    rw [PhysicalEntropy.row_switch _ _ hk,site]
    by_cases hit : arrival (shifted (row L u) j) t j
    · rw [FirstHitLower.paired_errors hj F hit]; simp [occurred,hit]
    · simp [occurred,hit]
  have h := CubeBoundary.sumx_le (2*L+2) x bound
  rw [CubeBoundary.sumx_add,FirstHitLower.sum_flip _ k hk x E] at h
  change sumx (2*L+2) x (fun u => occurred (row L u) t j) ≤ 2*sumx (2*L+2) x E
  omega

private theorem recenter_one (t j : Nat) (x : Bits) (hj : 0<j) :
    let L := t+1
    sumx (2*L+2) x (fun u => occurred (row L u) t j) =
      sumx (2*L+2) x (fun u => firstCrossing (ring L u) t j) := by
  dsimp only
  let L := t+1
  let n := 2*L+2
  have connect (u : Bits) (s : Nat) (hs : s≤L) :
      reached (shifted (row L u) j) s j ↔ reached (shifted (ring L u) j) s j := by
    apply OriginMean.threshold_window s j hj
    intro p pl ph
    apply OriginMean.ring_inside L u (p+j) <;> omega
  have eq (u : Bits) : occurred (row L u) t j =
      firstCrossing (ring L (CubeBoundary.rot n j u)) t j := by
    classical
    have reach := connect u (t+1) (Nat.le_refl L)
    have prior := connect u t (by dsimp [L]; omega)
    rw [OriginMean.ring_rotate] at reach prior
    unfold occurred firstCrossing arrival
    simp only [reach,prior]
    congr 1
  exact (CubeBoundary.sumx_congr n x eq).trans
    (CubeBoundary.sumx_rotate n j x (fun u => firstCrossing (ring L u) t j) (by dsimp [n]; omega))

/-- Count first arrivals of one origin flip in a candidate band and compare
with the total number of mistakes on the physical finite fair input cube. -/
theorem origin_band_forecast (t k : Nat) (x : Bits) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i≤t+1)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => total k (fun i => firstCrossing (ring L u) t (source i))) ≤
      k*(2*sumx (2*L+2) x (fun u => misses (row L u) t F)) := by
  dsimp only
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    have last := valid k (by omega)
    have endBit := source_errors t (source k) x last.1 last.2 F
    dsimp only at endBit
    rw [recenter_one t (source k) x last.1] at endBit
    rw [Nat.succ_mul k (2*sumx (2*(t+1)+2) x (fun u => misses (row (t+1) u) t F))]
    simp only [total,CubeBoundary.sumx_add]
    exact Nat.add_le_add (ih (fun i hi => valid i (by omega))) endBit

/-- Historical record at the previous tick, on the same uniform ring as
the current-tick record. Each marginal uses its ordinary fair-cone law. -/
noncomputable def previous (t : Nat) (u : Bits) :=
  total (t+1) (fun i => crossed (ring (t+1) u) t (i+1))

private theorem totals_eq (k : Nat) (f g : Nat → Nat) (eq : ∀ i, f i=g i) :
    total k f = total k g := by rw [show f=g from funext eq]

/-- The aggregate gain of the ordinary origin flip, as a natural-number
inequality on the same fair cube counting the physical forecast errors.
Here L=t+1 is the number of past ticks. -/
theorem origin_record_forecast (t : Nat) (x : Bits)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    let L := t+1
    sumx (2*L+2) x (OriginMean.record L) ≤
      sumx (2*L+2) x (previous t) +
      L*(2*sumx (2*L+2) x (fun u => misses (row L u) t F)) := by
  dsimp only
  let L := t+1
  have partition (u : Bits) : OriginMean.record L u =
      previous t u + total L (fun i => firstCrossing (ring L u) t (i+1)) := by
    classical
    have h : OriginMean.record L u = total L (fun i => crossed (ring L u) L (i+1)) := by
      apply totals_eq
      intro i
      by_cases hit : reached (ring L u) L (i+1) <;> simp [OriginMean.originHit,crossed,hit]
    exact h.trans (FirstHitLower.count_gains (ring L u) t L (fun i => i+1))
  rw [CubeBoundary.sumx_congr (2*L+2) x partition,CubeBoundary.sumx_add]
  apply Nat.add_le_add_left
  apply origin_band_forecast t L x (fun i => i+1) _ F
  intro i hi
  exact ⟨by omega,by dsimp [L] at hi; omega⟩

end FirstHitMean
