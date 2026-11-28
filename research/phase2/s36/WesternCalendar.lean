module

public import WesternPeriodTwo
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30Realization

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo

open Rule30Jen Rule30FallResidues Rule30PeriodTwo Rule30Prize Rule30Realization

/-- Every column of the singleton falls arbitrarily late: no column is eventually constant. -/
theorem late_fall (i : Int) (T : Nat) : ∃ t, T≤t ∧ Fall i t := by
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

/-- Relative to the black-first clock, the one parity on which a fall can start at depth `d ≤ 8`. -/
def allowed (d : Nat) : Nat := if d=2 then 1 else 0

private theorem fall_phase {T : Nat} (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (d t : Nat) (hd : d≤8) (ht : T≤t) (hit : Fall (-(d:Int)) t) :
    t%2=(T+allowed d)%2 := by
  unfold allowed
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

/-- **The forced western calendar.** If the prize centre eventually has period two, there is a
parity `a` such that the centre and each of its first eight western sites fall arbitrarily late on
parity `a`, and from some time on on no other parity, except depth two, where both statements hold
with the other parity. -/
theorem forced_western_calendar (per : ∃ T0, ∀ t, T0≤t → center (t+2)=center t) :
    ∃ a : Fin 2, ∀ d : Nat, d≤8 →
      Cofinal (-(d:Int)) (⟨(a.val+allowed d)%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ∧
      ¬ Cofinal (-(d:Int)) (⟨(a.val+allowed d+1)%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
  obtain ⟨T0,hper⟩ := per
  obtain ⟨T,alt⟩ := normalize hper
  refine ⟨⟨T%2,Nat.mod_lt _ (by decide)⟩,fun d hd => ⟨fun B => ?_,fun c => ?_⟩⟩
  · obtain ⟨t,ht,hit⟩ := late_fall (-(d:Int)) (B+T)
    have phase := fall_phase alt d t hd (by omega) hit
    exact ⟨t,by omega,by simp only; omega,hit⟩
  · obtain ⟨t,ht,ph,hit⟩ := c T
    have phase := fall_phase alt d t hd ht hit
    simp only at ph
    omega

/-- **A two-site test.** Let sites `-d` and `-e`, with `d, e ≤ 8`, fall arbitrarily late on
parities `p` and `q`. If these parities break the forced calendar, the prize centre is not eventually
of period two. With `d = e` and `p ≠ q` this is the one-site test. -/
theorem no_period_two_of_calendar (d e : Nat) (hd : d≤8) (he : e≤8) (p q : Fin 2)
    (cd : Cofinal (-(d:Int)) p) (ce : Cofinal (-(e:Int)) q)
    (mismatch : (p.val+allowed e)%2 ≠ (q.val+allowed d)%2) :
    ¬ ∃ T0, ∀ t, T0≤t → center (t+2)=center t := by
  rintro ⟨T0,hper⟩
  obtain ⟨T,alt⟩ := normalize hper
  obtain ⟨t,ht,pt,hit⟩ := cd T
  obtain ⟨u,hu,qu,hiu⟩ := ce T
  have a := fall_phase alt d t hd ht hit
  have b := fall_phase alt e u he hu hiu
  omega

end Ruliology.CellularAutomata.Rule30WesternPeriodTwo
