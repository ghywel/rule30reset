module

public import PhysicalBands
public import WesternPeriodTwo
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30Jen Rule30FallResidues Rule30WesternPeriodTwo Rule30PeriodTwo Rule30Prize Rule30Realization

private theorem a_late_fall (i : Int) (T : Nat) : ∃ t, T≤t ∧ Fall i t := by
  have nonconstant : ¬ ∃ S b, ∀ t, S≤t → cell t i=b := by
    simpa only [evol_seed] using Rule30FiniteConfigs.no_column_eventually_constant (x:=seed) (lo:=0)
      rfl (fun p hp => by simp [seed]; omega) i
  apply Classical.byContradiction
  intro no
  have black : ∃ t, T≤t ∧ cell t i=true := by
    apply Classical.byContradiction
    intro absent
    exact nonconstant ⟨T,false,fun t ht => by
      cases c : cell t i with
      | true => exact (absent ⟨t,ht,c⟩).elim
      | false => rfl⟩
  obtain ⟨t,ht,black⟩ := black
  have stays (n : Nat) : cell (t+n) i=true := by
    induction n with
    | zero => exact black
    | succ n ih =>
      cases c : cell (t+n+1) i with
      | false => exact (no ⟨_,by omega,ih,c⟩).elim
      | true => rfl
  exact nonconstant ⟨t,true,fun u hu => by simpa [Nat.add_sub_of_le hu] using stays (u-t)⟩

private theorem fall_phase {T : Nat} (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (d t : Nat) (hd : d≤8) (ht : T≤t) (hit : Fall (-(d:Int)) t) :
    t%2=(T+(if d=2 then 1 else 0))%2 := by
  by_cases zero : d=0
  · subst d
    have on : cell t 0=true := by simpa using hit.1
    have f := (alt ((t-T)/2)).2
    by_cases b : (t-T)%2=0
    · simp; omega
    · rw [show T+2*((t-T)/2)+1=t by omega,on] at f
      contradiction
  · have h := no_western_fall alt d ((t-T)/2) (by omega) hd
    by_cases eq : d=2
    · simp only [forbidden,eq,ite_true] at h ⊢
      by_cases b : (t-T)%2=0
      · exact (h (by simpa [eq,show T+2*((t-T)/2)=t by omega] using hit)).elim
      · omega
    · simp only [forbidden,ite_eq_right eq] at h ⊢
      by_cases b : (t-T)%2=1
      · exact (h (by simpa [show T+2*((t-T)/2)+1=t by omega] using hit)).elim
      · omega

/-- If the prize column eventually has period two, some site at depth
9 through 17 west must fall on both parities arbitrarily late. The eight
nearer west sites each have only one late falling parity. -/
theorem period_two_requires_western_band
    (per : ∃ T, ∀ t, T≤t → center (t+2)=center t) :
    ∃ d : Fin 9, BothFalls (-((9+d.val : Nat) : Int)) := by
  obtain ⟨T0,hper⟩ := per
  obtain ⟨T,alt⟩ := normalize hper
  apply Classical.byContradiction
  intro no
  have none (j : Fin 18) : ¬ BothFalls (-17+j.val) := by
    intro mixed
    by_cases western : j.val<9
    · apply no ⟨⟨8-j.val,by omega⟩,?_⟩
      change BothFalls (-((9+(8-j.val) : Nat) : Int))
      rw [show -((9+(8-j.val) : Nat) : Int)=-17+j.val by omega]
      exact mixed
    · let d := 17-j.val
      have limit := j.isLt
      have dlim : d≤8 := by dsimp [d]; omega
      have pos : -(d:Int)=-17+j.val := by dsimp [d]; omega
      let other := (T+(if d=2 then 0 else 1))%2
      have pick : ∃ t, T≤t ∧ t%2=other ∧ Fall (-17+j.val) t := by
        rcases Nat.mod_two_eq_zero_or_one (T+(if d=2 then 0 else 1)) with e|e
        · simpa [other,e] using mixed.1 T
        · simpa [other,e] using mixed.2 T
      obtain ⟨t,ht,phase,hit⟩ := pick
      have obs := fall_phase alt d t dlim ht (pos ▸ hit)
      dsimp [other] at phase
      split at phase <;> split at obs <;> omega
  obtain ⟨l,hl,p,len,S,history⟩ := flank_tail (w:=18) (by decide) (by decide) (-17) none
  let q : Fin 2 := ⟨T%2,by omega⟩
  have absent : ∀ a ∈ flankMenu 18, ∀ p q : Fin 2, ∃ j : Fin 9,
      let v := (spinWord p a).getD (17-j.val) 0
      v ≠ 2 ∧ v ≠ (q.val+(if j.val=2 then 1 else 0))%2 := by decide +kernel
  obtain ⟨d,free,mismatch⟩ := absent _ hl p q
  let j := 17-d.val
  have dl := d.isLt
  have loc : -(d.val:Int)=-17+(j:Int) := by dsimp [j]; omega
  obtain ⟨t,ht,hit⟩ := a_late_fall (-(d.val:Int)) (S+T)
  have observed := fall_phase alt d.val t (by omega) (by omega) hit
  have permit := history j (by simp [spinWord,spinNat,len,j]; omega) t (by omega) (loc ▸ hit)
  rcases permit with f|e
  · exact free f
  · apply mismatch
    change (spinWord p l).getD j 0=(T%2+(if d.val=2 then 1 else 0))%2
    omega

end Ruliology.CellularAutomata.Rule30FallParities
