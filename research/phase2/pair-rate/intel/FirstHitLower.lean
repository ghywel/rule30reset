import FlipRecord
import CubeTable

/-! Every first arrival pairs two otherwise identical western observation
pasts with opposite next target colours. Thus any prediction costs at
least half the mass of each single-site first-arrival event. -/
namespace FirstHitLower
open FlipRecord (Row flip shifted reached confined_left flip_shift shift_evol)
open Ruliology.CellularAutomata.Rule30Realization (evol)

/-- First time the historical record of a flip at zero reaches depth j. -/
def arrival (x : Row) (t j : Nat) : Prop := reached x (t+1) j ∧ ¬reached x t j

/-- The predictor can see the whole closed western half-line. -/
def past (x : Row) (t : Nat) (s : Fin (t+1)) (p : {p : Int // p≤0}) :=
  evol x s.val p.val

def misses (x : Row) (t : Nat) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :=
  (decide (F (past x t) ≠ evol x (t+1) 0)).toNat

/-- On a physical first arrival from j>0, both orientations have the
same western history through t and opposite target colours at t+1. -/
theorem first_contact {x : Row} {t j : Nat} (pos : 0<j) (a : arrival (shifted x j) t j) :
    past (flip x j) t = past x t ∧ evol (flip x j) (t+1) 0 ≠ evol x (t+1) 0 := by
  have start : ∀ q : Int, q≤0 → flip x j q = x q := by
    intro q hq; simp [FlipRecord.flip,show q≠(j:Int) by omega]
  have prev : ∀ s ≤ t, ∀ p : Int, p≤0 → evol (flip x j) s p = evol x s p := by
    intro s hs p hp
    apply Classical.byContradiction
    intro diff
    apply a.2
    refine ⟨s,hs,p-(j:Int),by omega,?_⟩
    simpa only [flip_shift,shift_evol,Int.sub_add_cancel] using diff
  refine ⟨?_,?_⟩
  · funext s p; exact prev s.val (by omega) p.val p.property
  · intro latest
    have centre : ∀ s ≤ t+1, evol (flip x j) s 0 = evol x s 0 := by
      intro s hs
      by_cases earlier : s≤t
      · exact prev s earlier 0 (by omega)
      · rwa [show s=t+1 by omega]
    obtain ⟨s,hs,p,hp,ne⟩ := a.1
    apply ne
    rw [flip_shift,shift_evol,shift_evol]
    exact confined_left start centre s hs (p+j) (by omega)

/-- One forecast error, exactly, on the two equiprobable completions of a
coordinate when a first arrival occurs. This holds for every past-only rule. -/
theorem paired_errors {x : Row} {t j : Nat} (pos : 0<j)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool)
    (h : arrival (shifted x j) t j) :
    misses x t F + misses (flip x j) t F = 1 := by
  obtain ⟨old,diff⟩ := first_contact pos h
  unfold misses
  rw [old]
  cases a : F (past x t) <;> cases b : evol x (t+1) 0 <;>
    cases c : evol (flip x j) (t+1) 0 <;> simp_all

/-- The arrival event has both orientations together. -/
theorem arrival_involution (x : Row) (t j : Nat) (pos : 0<j) :
    arrival (shifted (flip x j) j) t j ↔ arrival (shifted x j) t j := by
  have flip_twice : flip (flip x j) j = x := by
    funext p; by_cases h : p=(j:Int) <;> simp [FlipRecord.flip,h]
  simp only [arrival,←FlipRecord.eastern_pivotal_iff _ _ _ pos,flip_twice]
  simp only [ne_comm]

/-- A record reaching depth j+1 by tick t+1 already reached depth j
by tick t. Radius one prevents skipping an intermediate depth. -/
theorem previous_depth {x : Row} {t j : Nat} (h : reached x (t+1) (j+1)) :
    reached x t j := by
  obtain ⟨s,hs,p,hp,diff⟩ := h
  cases s with
  | zero =>
    change flip x 0 p ≠ x p at diff
    have hp0 : p≠0 := by omega
    simp [FlipRecord.flip,hp0] at diff
  | succ s =>
    apply Classical.byContradiction
    intro no
    have same (q : Int) (hq : q≤-(j:Int)) : evol (flip x 0) s q=evol x s q := by
      apply Classical.byContradiction
      exact fun ne => no ⟨s,by omega,q,hq,ne⟩
    exact diff (by simp only [evol,same (p-1) (by omega),same p (by omega),same (p+1) (by omega)])

/-- Distinct westward thresholds cannot have the same first tick. -/
theorem one_gain {x : Row} {t j k : Nat} (hj : arrival x t j) (hk : arrival x t k) : j=k := by
  have ordered {a b : Nat} (small : a<b) (ha : arrival x t a) (hb : arrival x t b) : False := by
    have bump : reached x (t+1) (a+1) := by
      obtain ⟨s,hs,p,hp,ne⟩ := hb.1
      exact ⟨s,hs,p,by omega,ne⟩
    exact ha.2 (previous_depth bump)
  by_cases eq : j=k
  · exact eq
  · by_cases lt : j<k
    · exact (ordered lt hj hk).elim
    · exact (ordered (by omega : k<j) hk hj).elim


private theorem flip_comm (u : CubeBoundary.Row) (k j : Nat) (b : Bool) (h : k≠j) :
    CubeBoundary.write (CubeBoundary.flipBit u j) k b =
      CubeBoundary.flipBit (CubeBoundary.write u k b) j := by
  funext q
  by_cases a : q=k
  · subst q; simp [CubeBoundary.write,CubeBoundary.flipBit,h]
  · by_cases d : q=j
    · subst q; simp [CubeBoundary.write,CubeBoundary.flipBit,Ne.symm h]
    · simp [CubeBoundary.write,CubeBoundary.flipBit,a,d]

private theorem exterior_flip (n j : Nat) (hj : n≤j) (u : CubeBoundary.Row)
    (f : CubeBoundary.Row → Nat) :
    CubeBoundary.sumx n u (fun v => f (CubeBoundary.flipBit v j)) =
      CubeBoundary.sumx n (CubeBoundary.flipBit u j) f := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [CubeBoundary.sumx,ih (by omega),flip_comm _ n j _ (by omega)]

theorem sum_flip (n j : Nat) (hj : j<n) (u : CubeBoundary.Row)
    (f : CubeBoundary.Row → Nat) :
    CubeBoundary.sumx n u (fun v => f (CubeBoundary.flipBit v j)) = CubeBoundary.sumx n u f := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases low : j<n
    · simp only [CubeBoundary.sumx,ih low]
    · have eq : j=n := by omega
      subst j
      simp only [CubeBoundary.sumx,exterior_flip _ _ (Nat.le_refl n),CubeBoundary.flip_write_same,Bool.not_false,Bool.not_true]
      omega

/-- Assign sites 0,…,m−1 freely, holding the full exterior at base. -/
def window (base : Row) (m : Nat) (v : CubeBoundary.Row) (p : Int) : Bool :=
  if 0≤p ∧ p<(m:Int) then v p.toNat else base p

private theorem flip_window (base : Row) {m j : Nat} (hj : j<m) (u : CubeBoundary.Row) :
    window base m (CubeBoundary.flipBit u j) = FlipRecord.flip (window base m u) j := by
  funext p
  by_cases pos : 0≤p ∧ p<(m:Int)
  · by_cases target : p=(j:Int)
    · subst p; simp [window,CubeBoundary.flipBit,CubeBoundary.write,FlipRecord.flip,hj]
    · simp [window,CubeBoundary.flipBit,CubeBoundary.write,FlipRecord.flip,pos,target,
        show p.toNat≠j by omega]
  · have h : p ≠ (j:Int) := by omega
    simp [window,FlipRecord.flip,pos,h]

noncomputable def occurred (x : Row) (t j : Nat) : Nat := by
  classical
  exact if arrival (shifted x j) t j then 1 else 0

/-- Exact integer comparison on each finite box, at arbitrary fixed exterior.
The target's entire western past is available. Use m=n+1 to include every
positive site from which a first hit can reach the target by tick n. -/
theorem finite_forecast_bound (base : Row) (m t j : Nat) (pos : 0<j) (hj : j<m)
    (x : CubeBoundary.Row) (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    CubeBoundary.sumx m x (fun u => occurred (window base m u) t j) ≤
      2*CubeBoundary.sumx m x (fun u => misses (window base m u) t F) := by
  classical
  let e := fun u => misses (window base m u) t F
  have h (u : CubeBoundary.Row) : occurred (window base m u) t j ≤ e u + e (CubeBoundary.flipBit u j) := by
    dsimp only [e]
    rw [flip_window base hj]
    by_cases hit : arrival (shifted (window base m u) j) t j
    · rw [paired_errors pos F hit]
      simp [occurred,hit]
    · simp [occurred,hit]
  have total := CubeBoundary.sumx_le m x h
  rw [CubeBoundary.sumx_add,sum_flip m j hj x e] at total
  change CubeBoundary.sumx m x _ ≤ 2*CubeBoundary.sumx m x e
  omega

/-- A finite list of candidate sources costs at most one copy of the error
bound per source. Choosing a narrow band is legitimate without assuming
independence between the different first arrivals. -/
theorem band_forecast_bound (base : Row) (m t k : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) (source : Nat → Nat)
    (valid : ∀ i<k, 0<source i ∧ source i<m) :
    CubeBoundary.total k (fun i => CubeBoundary.sumx m x
        (fun u => occurred (window base m u) t (source i))) ≤
      k*(2*CubeBoundary.sumx m x (fun u => misses (window base m u) t F)) := by
  induction k with
  | zero => simp [CubeBoundary.total]
  | succ k ih =>
    rw [CubeBoundary.total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => valid i (by omega)))
      (finite_forecast_bound base m t (source k) (valid k (by omega)).1 (valid k (by omega)).2 x F)

/-- Sum over every positive source in causal range at tick t+1. -/
theorem all_sources_forecast_bound (base : Row) (t : Nat) (x : CubeBoundary.Row)
    (F : (Fin (t+1) → {p : Int // p≤0} → Bool) → Bool) :
    CubeBoundary.total (t+1) (fun i => CubeBoundary.sumx (t+2) x
        (fun u => occurred (window base (t+2) u) t (i+1))) ≤
      (t+1)*(2*CubeBoundary.sumx (t+2) x (fun u => misses (window base (t+2) u) t F)) :=
  band_forecast_bound base (t+2) t (t+1) x F (fun i => i+1) (fun _ _ => ⟨by omega,by omega⟩)

noncomputable def crossed (x : Row) (t j : Nat) : Nat := by
  classical
  exact if reached x t j then 1 else 0

noncomputable def firstCrossing (x : Row) (t j : Nat) : Nat := by
  classical
  exact if arrival x t j then 1 else 0

/-- Pathwise tail sums: an increase of the record counts exactly the new
thresholds. Choose all causally accessible depths or any nominated band. -/
theorem count_gains (x : Row) (t k : Nat) (depth : Nat → Nat) :
    CubeBoundary.total k (fun i => crossed x (t+1) (depth i)) =
      CubeBoundary.total k (fun i => crossed x t (depth i)) +
      CubeBoundary.total k (fun i => firstCrossing x t (depth i)) := by
  classical
  have monotone {j : Nat} (h : reached x t j) : reached x (t+1) j := by
    obtain ⟨s,hs,p,hp,ne⟩ := h
    exact ⟨s,by omega,p,hp,ne⟩
  have split (j : Nat) : crossed x (t+1) j = crossed x t j + firstCrossing x t j := by
    by_cases old : reached x t j
    · simp [crossed,firstCrossing,arrival,old,monotone old]
    · by_cases new : reached x (t+1) j <;> simp [crossed,firstCrossing,arrival,old,new]
  induction k with
  | zero => rfl
  | succ k ih => simp only [CubeBoundary.total,ih,split (depth k)]; omega

end FirstHitLower
