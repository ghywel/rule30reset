module
public import Entry
/-!
# Entering a nonperiodic sample of the west neighbour

The phase argument follows Nersissian's Rule30WhitePhaseComplexity.
We need the opposite end of an irregular run and the freedom to freeze
an arbitrary auxiliary phase. We use the public definitions and low_iff
from that file and Jen's uniqueness theorem and periodic_mul.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30Prize Rule30WhitePhaseComplexity Rule30BerlekampMassey

abbrev Clock (T p : Nat) := ∀ t ≥ T, cell (t+p) 0 = cell t 0
abbrev Live (t p : Nat) := ¬ EventuallyPeriodic (west t p)

theorem fix {T p : Nat} (h : Clock T p) {s : Nat} (hs : T ≤ s) (k j : Nat) :
    cell (s+p*k+j) 0 = cell (s+j) 0 := by
  rw [Nat.mul_comm p k, show s+k*p+j = s+j+k*p by omega]
  exact periodic_mul (f := fun t => cell t 0) h k _ (by omega)

theorem liveWhite {T p s : Nat} (h : Clock T p) (hs : T ≤ s)
    (a : Live s p) : cell s 0 = false := by
  cases c : cell s 0 with
  | false => rfl
  | true =>
    have v (k : Nat) : west s p k = (cell (s+1) 0 ^^ true) := by
      change cell (s+p*k) (0-1) = _
      have u : cell (s+p*k) 0 = true := (fix h hs k 0).trans c
      rw [cell_left _ 0, u, Bool.true_or, fix h hs k 1]
    exact (a ⟨0,1,by decide,fun _ _ => (v _).trans (v _).symm⟩).elim

/-- Find a progression past any onset whose restriction is still irregular.
The finite interleaving argument is the split_phase argument of the kit. -/
private theorem choosePhase (f : Nat → Bool) (K q : Nat) (pos : 0 < q)
    (irreg : ¬ EventuallyPeriodic f) :
    ∃ a ≥ K, ¬ EventuallyPeriodic (sampleAt a q f) := by
  apply Classical.byContradiction
  intro none
  have unify (m : Nat) : ∃ U d, d > 0 ∧ ∀ i < m, ∀ k ≥ U,
      f (K+i+q*(k+d)) = f (K+i+q*k) := by
    induction m with
    | zero => exact ⟨0,1,by decide,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨U,d,hd,j⟩ := ih
      have ep : EventuallyPeriodic (sampleAt (K+m) q f) :=
        Classical.byContradiction (fun g => none ⟨_,Nat.le_add_right K m,g⟩)
      obtain ⟨V,e,he,g⟩ := ep
      refine ⟨U+V,e*d,Nat.mul_pos he hd,fun i hi k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u|rfl
      · exact periodic_mul (f := sampleAt (K+i) q f) (j i u) e k (by omega)
      · rw [Nat.mul_comm e d]
        exact periodic_mul g d k (by omega)
  obtain ⟨U,d,hd,j⟩ := unify q
  apply irreg
  refine ⟨K+q*U,q*d,Nat.mul_pos pos hd,fun t ht => ?_⟩
  have big : U ≤ (t-K)/q := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  have eq := j _ (Nat.mod_lt (t-K) pos) _ big
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_assoc K, Nat.mod_add_div,
      Nat.add_sub_of_le (show K ≤ t by omega)] at eq
  exact eq

/-- Freeze a periodic auxiliary reading without freezing the chosen bit. -/
theorem refineLive {a p : Nat} (h : Live a p) {g : Nat → Bool} (z : EventuallyPeriodic g) :
    ∃ u q, 0 < q ∧ Live (a+p*u) (p*q) ∧ ∀ k, g (u+q*k) = g u := by
  obtain ⟨K,q,pos,per⟩ := z
  obtain ⟨u,hu,hv⟩ := choosePhase _ K q pos h
  refine ⟨u,q,pos,?_,fun k => ?_⟩
  · have eq : sampleAt u q (west a p) = west (a+p*u) (p*q) := by
      funext k
      simp only [west, sampleAt, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rwa [eq] at hv
  · rw [Nat.mul_comm q k]
    exact periodic_mul per k _ hu

/-- The run of live phases ending at b, measured from an earlier regular date. -/
theorem enter {a b p : Nat} (lt : a ≤ b)
    (reg : EventuallyPeriodic (west a p)) (live : Live b p) :
    ∃ t ≥ a, t+1 ≤ b ∧ EventuallyPeriodic (west t p) ∧ ∀ j, t < j → j ≤ b → Live j p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction n with
  | zero => exact (live reg).elim
  | succ n ih =>
    by_cases v : EventuallyPeriodic (west (a+n) p)
    · exact ⟨a+n,by omega,by omega,v,fun j hj he => by rwa [show j = a+n.succ by omega]⟩
    obtain ⟨t,ht,hi,z,all⟩ := ih v
    refine ⟨t,ht,by omega,z,fun j hj he => ?_⟩
    by_cases e : j ≤ a+n
    · exact all j hj e
    rwa [show j = a+n.succ by omega]

theorem firstRun {T p : Nat} (h : Clock T p) (hp : 0 < p) (M : Nat) :
    ∃ t ≥ M, EventuallyPeriodic (west t p) ∧ Live (t+1) p := by
  obtain ⟨a,ha,black⟩ : ∃ a ≥ T+M, cell a 0 = true := by
    apply Classical.byContradiction
    intro no
    apply no_column_eventually_constant 0
    refine ⟨T+M,false,fun t ht => ?_⟩
    cases e : cell t 0 with
    | true => exact (no ⟨_,ht,e⟩).elim
    | false => rfl
  have reg : EventuallyPeriodic (west a p) := by
    apply Classical.byContradiction
    intro g
    have e := liveWhite h (s:=a) (by omega) g
    simp [black] at e
  have irreg : ¬ EventuallyPeriodic (fun t => cell t (-1)) := by
    intro w
    have bad := periodic_column_unique (-1) 0 w ⟨T,p,hp,h⟩
    exact (by decide : (-1 : Int) ≠ 0) bad
  obtain ⟨b,hb,l⟩ := choosePhase _ a p hp irreg
  obtain ⟨t,ht,hi,z,all⟩ := enter hb reg l
  exact ⟨t,by omega,z,all _ (by omega) hi⟩

end Ruliology.CellularAutomata.Rule30Entry
