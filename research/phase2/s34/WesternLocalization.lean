module

public import WesternPeriodTwo
public import PhysicalCertificateGolden

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo

open Rule30Jen Rule30Prize Rule30PeriodTwo Rule30FallResidues

def Mixed (i : Int) : Prop := Cofinal i (0 : Fin 2) ∧ Cofinal i (1 : Fin 2)

private theorem missing_phase (i : Int) (h : ¬ Mixed i) :
    ∃ (p : Fin 2) (B : Nat), ∀ t, B≤t → t%2=p.val → ¬Fall i t := by
  classical
  have miss (p : Fin 2) (absent : ¬Cofinal i p) :
      ∃ B, ∀ t, B≤t → t%2=p.val → ¬Fall i t := by
    apply Classical.byContradiction
    intro no
    apply absent
    intro B
    apply Classical.byContradiction
    exact fun none => no ⟨B,fun t ht par fall => none ⟨t,ht,par,fall⟩⟩
  by_cases ev : Cofinal i (0 : Fin 2)
  · exact ⟨1,miss 1 (fun od => h ⟨ev,od⟩)⟩
  · exact ⟨0,miss 0 ev⟩

private theorem stream_not_periodic {T : Nat}
    (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (cp : EventuallyPeriodic center) :
    ¬ EventuallyPeriodic (fun k => cell (T+2*k+1) (-1)) := by
  rintro ⟨N,L,positive,perS⟩
  have left : EventuallyPeriodic fun t => cell t (-1) := by
    refine ⟨T+2*N,2*L,by omega,?_⟩
    intro t ht
    change cell (t+2*L) (-1) = cell t (-1)
    let k := (t-T)/2
    have late : N≤k := by dsimp [k]; omega
    rcases (show t=T+2*k ∨ t=T+2*k+1 by dsimp [k]; omega) with e|o
    · rw [e,show T+2*k+2*L=T+2*(k+L) by omega,m1_even alt (k+L),m1_even alt k]
    · rw [o,show T+2*k+1+2*L=T+2*(k+L)+1 by omega]
      exact perS k late
  exact not_adjacent (-1) left cp

private theorem avoid_stream {T depth B : Nat}
    (alt : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (p : Fin 2) (late : B≤T)
    (absent : ∀ t, B≤t → t%2=p.val → ¬Fall (-(depth : Int)) t) (k : Nat) :
    let s := fun j => cell (T+2*j+1) (-1)
    let u := 2*k+(T+p.val)%2
    ¬ (west s depth u=true ∧ west s depth (u+1)=false) := by
  dsimp only
  let u := 2*k+(T+p.val)%2
  have source (v : Nat) : cell (T+v) (-(depth:Int)) =
      west (fun j => cell (T+2*j+1) (-1)) depth v := by
    simpa using reconstruct alt 0 depth v
  intro ⟨on,off⟩
  apply absent (T+u) (by omega) (by dsimp [u]; have := p.isLt; omega)
  refine ⟨(source u).trans on,?_⟩
  rw [show T+u+1=T+(u+1) by omega,source]
  exact off

/-- What the symbolic graph must check: if one falling phase is absent
    at both selected sites, a golden white-tick stream is eventually periodic. -/
def WesternPairCriterion : Prop := ∀ {s : Nat → Bool}, (∀ k, (s k || s (k+1))=true) →
    ∀ (d pd ps : Nat), 9≤d → d≤16 → pd<2 → ps<2 →
      (∀ k, ¬ (west s d (2*k+pd)=true ∧ west s d (2*k+pd+1)=false)) →
      (∀ k, ¬ (west s 17 (2*k+ps)=true ∧ west s 17 (2*k+ps+1)=false)) →
      ∃ N L, 0<L ∧ ∀ k, N≤k → s (k+L)=s k

/-- The physical transfer from the golden graph to the singleton. The
    two omitted parities and their start times may differ. -/
theorem localization_of_symbolic (symbolic : WesternPairCriterion)
    {T0 : Nat} (per : ∀ t, T0≤t → center (t+2)=center t) :
    Mixed (-17) ∨ ∀ d : Nat, 9≤d → d≤16 → Mixed (-(d:Int)) := by
  classical
  by_cases deep : Mixed (-17)
  · exact Or.inl deep
  right
  intro d lo hi
  apply Classical.byContradiction
  intro shallow
  obtain ⟨pd,Bd,missD⟩ := missing_phase (-(d:Int)) shallow
  obtain ⟨ps,Bs,missS⟩ := missing_phase (-17) deep
  obtain ⟨T,initial⟩ := normalize per
  let base := T+2*(Bd+Bs)
  have alt (k : Nat) : cell (base+2*k) 0=true ∧ cell (base+2*k+1) 0=false := by
    have eq : base+2*k=T+2*(Bd+Bs+k) := by dsimp [base]; omega
    rw [eq]; exact initial _
  let s := fun j => cell (base+2*j+1) (-1)
  have gold (k : Nat) : (s k || s (k+1))=true := by
    cases eq : s k
    · have step := golden alt k eq
      simpa [s,show base+2*(k+1)+1=base+2*k+3 by omega] using step
    · rfl
  have periodic := symbolic gold d ((base+pd.val)%2) ((base+ps.val)%2) lo hi (by omega) (by omega)
    (avoid_stream (T:=base) (depth:=d) alt pd (by dsimp [base]; omega) missD)
    (avoid_stream (T:=base) (depth:=17) alt ps (by dsimp [base]; omega) missS)
  exact stream_not_periodic alt ⟨T0,2,by decide,per⟩ periodic

/-- Under every eventual centre period two, either the seventeenth western
    column has cofinal falls on both parities or each of the eight columns
    at depths nine through sixteen does. The qualifying sites are fixed. -/
theorem western_localization_of_period_two {T0 : Nat}
    (per : ∀ t, T0≤t → center (t+2)=center t) :
    Mixed (-17) ∨ ∀ d : Nat, 9≤d → d≤16 → Mixed (-(d:Int)) :=
  localization_of_symbolic western_pair_periodic per

/-- It suffices to rule out the two alternatives at just two fixed sites. -/
theorem no_period_two_of_western_omissions (d : Nat) (lo : 9≤d) (hi : d≤16)
    (a : ¬Mixed (-17)) (b : ¬Mixed (-(d:Int))) :
    ¬ ∃ T0, ∀ t, T0≤t → center (t+2)=center t := by
  rintro ⟨T0,per⟩
  rcases western_localization_of_period_two per with deep|band
  · exact a deep
  · exact b (band d lo hi)

end Ruliology.CellularAutomata.Rule30WesternPeriodTwo
