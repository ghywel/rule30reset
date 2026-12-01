import TriangleCount

/-! A periodicity test using only which of three finite observations recur on each phase. -/
namespace PhaseTwo.TriangleCount
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- Every cutoff is followed by an observation of kind v on phase r. -/
def recurring (f : Nat → Option Bool) (P r : Nat) (v : Option Bool) : Prop :=
  ∀ a, ∃ t, a≤t ∧ t%P=r ∧ f t=v

/-- A recurrent blank joins a phase to its successor because the colour is carried forward. -/
inductive joined (f : Nat → Option Bool) (P : Nat) : Nat → Nat → Prop
  | refl (r) : joined f P r r
  | blank {r} : recurring f P r none → joined f P r ((r+1)%P)
  | symm {r s} : joined f P r s → joined f P s r
  | trans {r s u} : joined f P r s → joined f P s u → joined f P r u

def conflict (f : Nat → Option Bool) (P : Nat) : Prop :=
  ∃ r s, recurring f P r (some false) ∧ recurring f P s (some true) ∧ joined f P r s

private def fits (w : Nat → Bool) (P r : Nat) (v : Option Bool) : Prop :=
  match v with
  | some b => w r=b
  | none => w r=w ((r+1)%P)

private theorem all_late_recur (f : Nat → Option Bool) (P : Nat) (pos : 0<P) :
    ∃ T, ∀ t, T≤t → recurring f P (t%P) (f t) := by
  classical
  have one (r : Nat) (v : Option Bool) :
      ∃ T, ∀ t, T≤t → t%P=r → f t=v → recurring f P r v := by
    by_cases h : recurring f P r v
    · exact ⟨0,fun _ _ _ _ => h⟩
    · simp only [recurring,Classical.not_forall,not_exists] at h
      obtain ⟨T,h⟩ := h
      exact ⟨T,fun t ht e1 e2 => False.elim (h t ⟨ht,e1,e2⟩)⟩
  have upto (k : Nat) : ∃ T, ∀ t, T≤t → t%P<k → recurring f P (t%P) (f t) := by
    induction k with
    | zero => exact ⟨0, fun t ht hk => by omega⟩
    | succ k ih =>
      obtain ⟨T,hT⟩ := ih
      obtain ⟨N,hN⟩ := one k none
      obtain ⟨W,hW⟩ := one k (some false)
      obtain ⟨B,hB⟩ := one k (some true)
      refine ⟨max (max T N) (max W B),fun t ht hk => ?_⟩
      by_cases small : t%P<k
      · exact hT t (by omega) small
      have eq : t%P=k := by omega
      rw [eq]
      cases h : f t with
      | none => exact hN t (by omega) eq h
      | some b => cases b with
        | false => exact hW t (by omega) eq h
        | true => exact hB t (by omega) eq h
  obtain ⟨N,h⟩ := upto P
  exact ⟨N,fun t ht => h t ht (Nat.mod_lt _ pos)⟩

private theorem consistent_iff (f : Nat → Option Bool) (P : Nat) :
    (∃ w : Nat → Bool, ∀ r v, recurring f P r v → fits w P r v) ↔ ¬conflict f P := by
  classical
  constructor
  · rintro ⟨w,fit⟩ ⟨r,s,wht,blk,path⟩
    have equal {a b} (p : joined f P a b) : w a=w b := by
      induction p with
      | refl => rfl
      | blank h => exact fit _ none h
      | symm _ ih => exact ih.symm
      | trans _ _ ih ij => exact ih.trans ij
    have ww : w r=false := fit _ _ wht
    have bb : w s=true := fit _ _ blk
    exact Bool.noConfusion (ww.symm.trans ((equal path).trans bb))
  · intro clean
    let black (r : Nat) := ∃ s, recurring f P s (some true) ∧ joined f P r s
    refine ⟨fun r => decide (black r),fun r v rec => ?_⟩
    cases v with
    | some b =>
      cases b with
      | false =>
        apply decide_eq_false
        rintro ⟨s,hs,path⟩
        exact clean ⟨r,s,rec,hs,path⟩
      | true => exact decide_eq_true (show black r from ⟨r,rec,.refl _⟩)
    | none =>
      have e := joined.blank rec
      have iff : black r ↔ black ((r+1)%P) := by
        constructor <;> rintro ⟨s,seen,path⟩
        · exact ⟨s,seen,.trans (.symm e) path⟩
        · exact ⟨s,seen,.trans e path⟩
      change decide (black r)=decide (black _)
      rw [propext iff]

private theorem succ_residue (t P : Nat) : (t+1)%P=(t%P+1)%P := by
  rw [Nat.mod_add_mod]

private theorem phase_word {C : Nat → Bool} {T P : Nat} (pos : 0<P)
    (law : ∀ t, T≤t → C (t+P)=C t) :
    ∃ w : Nat → Bool, ∀ t, T≤t → C t=w (t%P) := by
  refine ⟨fun r => C (P*T+r),fun t ht => ?_⟩
  have mul : T≤P*T := Nat.le_mul_of_pos_left _ pos
  have jumps (s : Nat) (hs : T≤s) (n : Nat) : C (s+P*n)=C s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,law _ (by omega),ih]
  have meet : t+P*T=(P*T+t%P)+P*(t/P) := by
    have fact := Nat.mod_add_div t P
    omega
  rw [←jumps t ht T,meet,jumps _ (by omega)]

/-- Exact P-test: among the phase components linked by recurring blank labels,
none may contain recurring observations of both colours. -/
theorem period_iff_no_conflict (x : Int → Bool) (j : Int) (P : Nat) (pos : 0<P) :
    (∃ T, ∀ t, T≤t → evol x (t+P) j=evol x t j) ↔ ¬conflict (label x j) P := by
  rw [←consistent_iff]
  constructor
  · rintro ⟨T,law⟩
    obtain ⟨w,atw⟩ := phase_word (C:=fun t => evol x t j) pos law
    refine ⟨w,fun r v rec => ?_⟩
    obtain ⟨t,ht,phase,kind⟩ := rec T
    have obs := label_read x j t
    rw [kind] at obs
    cases v with
    | some b =>
      change w r=b
      rw [←phase,←atw t ht]
      exact obs
    | none =>
      change w r=w ((r+1)%P)
      rw [←phase,←succ_residue,←atw _ ht,←atw (t+1) (by omega)]
      exact obs
  · rintro ⟨w,fit⟩
    obtain ⟨N,all⟩ := all_late_recur (label x j) P pos
    by_cases silent : ∃ S, ∀ t, S≤t → label x j t=none
    · obtain ⟨S,silent⟩ := silent
      have fixed (k : Nat) : evol x (S+k) j=evol x S j := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have obs := label_read x j (S+k)
          rw [silent (S+k) (by omega)] at obs
          exact obs.symm.trans ih
      refine ⟨S,fun t ht => ?_⟩
      have first := fixed (t-S)
      have next := fixed (t+P-S)
      simpa only [Nat.add_sub_of_le ht,Nat.add_sub_of_le (show S≤t+P by omega)] using next.trans first.symm
    · have matchAll (t : Nat) (ht : N≤t) : evol x t j=w (t%P) := by
        apply Classical.byContradiction
        intro bad
        have spread (k : Nat) : evol x (t+k) j≠w ((t+k)%P) := by
          induction k with
          | zero => exact bad
          | succ k ih =>
            have dec := fit _ _ (all (t+k) (by omega))
            have obs := label_read x j (t+k)
            cases H : label x j (t+k) with
            | some b =>
              rw [H] at dec obs
              exact False.elim (ih (obs.trans dec.symm))
            | none =>
              rw [H] at dec obs
              rw [show t+(k+1)=t+k+1 by omega,succ_residue]
              exact fun eq => ih (obs.trans (eq.trans dec.symm))
        apply silent
        refine ⟨t,fun u hu => ?_⟩
        have wrong : evol x u j ≠ w (u%P) := by
          simpa only [Nat.add_sub_of_le hu] using spread (u-t)
        have dec := fit _ _ (all u (by omega))
        have obs := label_read x j u
        cases H : label x j u with
        | none => rfl
        | some b =>
          rw [H] at obs dec
          exact False.elim (wrong (obs.trans dec.symm))
      exact ⟨N,fun t ht => by rw [matchAll _ (by omega),matchAll t ht,Nat.add_mod_right]⟩

theorem aperiodic_iff_all_conflict (x : Int → Bool) (j : Int) :
    ¬ EventuallyPeriodic (fun t => evol x t j) ↔ ∀ P, 0<P → conflict (label x j) P := by
  classical
  constructor
  · intro nope P pos
    exact Classical.byContradiction fun no => nope (by
      obtain ⟨T,h⟩ := (period_iff_no_conflict x j P pos).mpr no
      exact ⟨T,P,pos,h⟩)
  · rintro all ⟨T,P,pos,law⟩
    exact (period_iff_no_conflict x j P pos).mp ⟨T,law⟩ (all P pos)

end PhaseTwo.TriangleCount
