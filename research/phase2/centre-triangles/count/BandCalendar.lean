import PhaseCounts

/-! Uniform disagreement of the three two-white bond calendars. -/
namespace PhaseTwo.TriangleCount
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

def footprints (x : Int → Bool) (j : Int) (t : Nat) : Bool × Bool × Bool :=
  (pair x (j-1) t, pair x j t, pair x (j+1) t)

private theorem label_eq_of_footprints (x : Int → Bool) (j : Int) (a b : Nat)
    (h : footprints x j a=footprints x j b) (next : footprints x j (a+1)=footprints x j (b+1)) :
    label x j a=label x j b := by
  have l := congrArg Prod.fst h
  have c := congrArg (fun w => w.2.1) h
  have r := congrArg (fun w => w.2.2) h
  have n := congrArg (fun w => w.2.1) next
  dsimp [footprints] at l c r n
  simp only [label,l,c,r,n]

/-- A bounded comparison of labels already decides agreement of the two cells.
A mismatch would force both colours to stay fixed and different until the two times meet. -/
theorem finite_label_agreement (x : Int → Bool) (j : Int) (t P : Nat)
    (same : ∀ k, k<P → label x j (t+k)=label x j (t+P+k)) :
    evol x t j=evol x (t+P) j := by
  apply Classical.byContradiction
  intro bad
  have hold (k : Nat) (hk : k≤P) : evol x (t+k) j=evol x t j ∧
      evol x (t+P+k) j=evol x (t+P) j := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      have L := label_read x j (t+k)
      have R := label_read x j (t+P+k)
      rw [←same k (by omega)] at R
      cases obs : label x j (t+k) with
      | some b =>
        rw [obs] at L R
        exact False.elim (bad (l.symm.trans (L.trans (R.symm.trans r))))
      | none =>
        rw [obs] at L R
        exact ⟨L.symm.trans l,R.symm.trans r⟩
  exact bad (hold P (by omega)).1.symm

private theorem cells_eq_of_bonds (x : Int → Bool) (j : Int) (t P : Nat)
    (h : ∀ k, k≤P → footprints x j (t+k)=footprints x j (t+P+k)) :
    evol x t j=evol x (t+P) j := by
  apply finite_label_agreement
  intro k hk
  exact label_eq_of_footprints _ _ _ _ (h k (by omega)) (h (k+1) (by omega))

/-- At one of the three nearby bonds a disagreement at separation P is forced
within an explicit window. m is the distance from site j to the later left edge. -/
theorem footprint_disagreement {x : Int → Bool} {lo : Int} (black : x lo=true)
    (west : ∀ i, i<lo → x i=false) (j : Int) (a P m : Nat) (pos : 0<P)
    (dist : j-(m:Int)=lo-(a+P:Nat)) :
    ∃ t, a≤t ∧ t≤a+m+P ∧ footprints x j t ≠ footprints x j (t+P) := by
  apply Classical.byContradiction
  intro no
  have same (t : Nat) (l : a≤t) (r : t≤a+m+P) :
      footprints x j t=footprints x j (t+P) := by
    exact Classical.byContradiction (fun ne => no ⟨t,l,r,ne⟩)
  apply Rule30FiniteMaskedJen.window_jen_col black west (t₁:=a) (t₂:=a+P) m (by omega) dist
  · intro s hs
    rw [show a+P+s=(a+s)+P by omega]
    apply cells_eq_of_bonds
    intro k hk
    simpa only [show a+s+P+k=a+s+k+P by omega] using same (a+s+k) (by omega) (by omega)
  · intro s hs
    have e := congrArg (fun w => w.2.1) (same (a+s) (by omega) (by omega))
    have n := congrArg Bool.not e
    simpa [footprints,pair,Rule30FiniteMaskedJen.orCol,show a+s+P=a+P+s by omega] using n

/-- In the prize-centre strip [-1,2], for every a and P>0, one of the three
white-domino records differs at t and t+P for a ≤ t ≤ 2a+2P. -/
theorem seed_footprint_disagreement (a P : Nat) (pos : 0<P) :
    ∃ t, a≤t ∧ t≤2*a+2*P ∧ footprints seed 0 t ≠ footprints seed 0 (t+P) := by
  obtain ⟨t,l,r,h⟩ := footprint_disagreement (x:=seed) (lo:=0) (by decide)
    (fun i hi => by simp [seed,show i≠0 by omega]) 0 a P (a+P) pos (by omega)
  exact ⟨t,l,by omega,h⟩

/-- The first m of these disjoint intervals each contain a different disagreement. -/
theorem seed_geometric_mismatches (P k : Nat) (pos : 0<P) :
    ∃ t, (2^k-1)*(2*P+1)≤t ∧ t<(2^(k+1)-1)*(2*P+1) ∧
      footprints seed 0 t ≠ footprints seed 0 (t+P) := by
  obtain ⟨t,l,h,neq⟩ := seed_footprint_disagreement ((2^k-1)*(2*P+1)) P pos
  have powpos : 0<2^k := Nat.two_pow_pos _
  have next : 2^(k+1)-1=(2^k-1)+(2^k-1)+1 := by rw [Nat.pow_succ]; omega
  rw [next,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact ⟨t,l,by omega,neq⟩

/-- Every four consecutive sites on a leftmost-black evolution include one fixed
white-domino bond whose occurrence sequence is not eventually periodic. -/
theorem aperiodic_bond_in_four {x : Int → Bool} {lo : Int} (black : x lo=true)
    (west : ∀ i, i<lo → x i=false) (j : Int) :
    ¬EventuallyPeriodic (pair x (j-1)) ∨ ¬EventuallyPeriodic (pair x j) ∨
      ¬EventuallyPeriodic (pair x (j+1)) := by
  classical
  by_cases l : EventuallyPeriodic (pair x (j-1))
  · by_cases m : EventuallyPeriodic (pair x j)
    · right; right
      rintro ⟨T',Q,qp,right⟩
      obtain ⟨T,P,pp,left,mid⟩ := common_period l m
      let a := max (max T T') (lo-j).toNat
      let m0 := (j-lo+(a+P*Q:Nat)).toNat
      have castOffset : (0:Int)≤((P*Q:Nat):Int) := Int.natCast_nonneg _
      have far : j-(m0:Int)=lo-(a+P*Q:Nat) := by
        have ok : 0≤j-lo+(a+P*Q:Nat) := by dsimp [a]; omega
        unfold m0; rw [Int.toNat_of_nonneg ok]; omega
      obtain ⟨t,ta,_,miss⟩ := footprint_disagreement black west j a (P*Q) m0 (Nat.mul_pos pp qp) far
      dsimp [a] at ta
      have L := periodic_mul left Q t (by omega)
      have M := periodic_mul mid Q t (by omega)
      have R := periodic_mul right P t (by omega)
      apply miss
      simp only [footprints,show P*Q=Q*P by exact Nat.mul_comm ..] at *
      simp_all
    · exact Or.inr (Or.inl m)
  · exact Or.inl l

end PhaseTwo.TriangleCount
