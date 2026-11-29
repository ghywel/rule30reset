import DrivenRightHalf

/-! Borel feedback and the exact overlap of two driven ranges.
The imported module is the unchanged source in S28's equivalents directory. -/
namespace Rule30Equivalents.DrivenRightHalf.Overlap

open MeasureTheory Ruliology.CellularAutomata Rule30Realization
open Rule30Equivalents Genericity RandomConfigurations DrivenRightHalf Feedback
open scoped ENNReal

abbrev Half := ℕ → Bool
abbrev Full := ℤ → Bool
private def out (T : ℕ) (x : Full) := rightHalf (evol x T)

private theorem law (T : ℕ) : MeasurePreserving (out T) (coins ℤ) (coins ℕ) :=
  measurePreserving_rightHalf.comp (Mixing.measurePreserving_evol T)

private theorem cont (T : ℕ) : Continuous (out T) :=
  continuous_rightHalf.comp (continuous_pi (continuous_evol T))

private def possible (T : ℕ) (g : Full → Bool) (b : Bool) : Set Half :=
  out T '' (g ⁻¹' {b})

private theorem closed_possible {g : Full → Bool} (hg : Continuous g) (T : ℕ) (b : Bool) :
    IsClosed (possible T g b) :=
  (((isClosed_singleton.preimage hg).isCompact).image (cont T)).isClosed

private noncomputable def readBit (T : ℕ) (g : Full → Bool) (y : Half) : Bool :=
  @decide (y ∈ possible T g true) (Classical.propDecidable _)

private theorem measurable_read {g : Full → Bool} (hg : Continuous g) (T : ℕ) :
    Measurable (readBit T g) := by
  classical
  have eq : readBit T g = (possible T g true).piecewise (fun _ => true) (fun _ => false) := by
    funext y; by_cases h : y ∈ possible T g true <;> simp [readBit,Set.piecewise,h]
  rw [eq]
  exact measurable_const.piecewise (closed_possible hg T true).measurableSet measurable_const

private theorem read_correct {T : ℕ} {g : Full → Bool} (hg : Continuous g)
    (unique : ∀ᵐ x ∂coins ℤ, ∀ z, out T z = out T x → g z = g x) :
    ∀ᵐ y ∂coins ℕ, ∀ x, out T x = y → readBit T g y = g x := by
  let bad := possible T g false ∩ possible T g true
  have null : coins ℕ bad = 0 := by
    rw [← (law T).measure_preimage ((closed_possible hg T false).inter
      (closed_possible hg T true)).measurableSet.nullMeasurableSet]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [unique] with x hx
    rintro ⟨⟨u,hu,eu⟩,v,hv,ev⟩
    have u0 : g u = false := hu
    have v1 : g v = true := hv
    have equal := (hx u eu).trans (hx v ev).symm
    simp_all
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with y hy
  intro x eq
  cases h : g x with
  | true =>
    have p : y ∈ possible T g true := ⟨x,h,eq⟩
    simp [readBit,p]
  | false =>
    have n : y ∉ possible T g true := fun p => hy ⟨⟨x,h,eq⟩,p⟩
    simp [readBit,n]

private noncomputable def east (T : ℕ) (y : Half) (n : ℕ) := readBit T (fun x => rightHalf x n) y
private noncomputable def past (T : ℕ) (y : Half) (j : ℕ) := readBit T (fun x => trace x j) y

private theorem decode (T : ℕ) : ∀ᵐ y ∂coins ℕ, ∀ x, out T x=y →
    east T y = rightHalf x ∧ ∀ j<T, past T y j = trace x j := by
  have e (n : ℕ) : ∀ᵐ y ∂coins ℕ, ∀ x, out T x=y → east T y n=rightHalf x n := by
    apply read_correct ((continuous_apply n).comp continuous_rightHalf)
    filter_upwards [ae_read_all] with x hx
    intro z eq
    cases T with
    | zero => exact congrFun eq n
    | succ k => exact (hx _ z eq.symm 0 (by omega) (n+1) (by omega)).symm
  have w (j : Fin T) : ∀ᵐ y ∂coins ℕ, ∀ x, out T x=y → past T y j.val=trace x j.val := by
    apply read_correct ((continuous_apply _).comp continuous_trace)
    filter_upwards [ae_read_past] with x hx
    intro z eq; exact (hx T z eq.symm j.val j.isLt).symm
  filter_upwards [ae_all_iff.mpr e,ae_all_iff.mpr w] with y he hw
  exact fun x eq => ⟨funext fun n => he n x eq,fun j hj => hw ⟨j,hj⟩ x eq⟩

def agree {α : Type*} (W V : α → Half) (T : ℕ) := {r | ∀ j<T, W r j = V r j}

private def selected (T : ℕ) (W : Half → Half) := {y | ∀ j<T, past T y j = W (east T y) j}

private theorem measurable_selected {W : Half → Half} (hW : Measurable W) (T : ℕ) :
    MeasurableSet (selected T W) := by
  have e : Measurable (east T) := Measurable.of_eval fun n =>
    measurable_read ((continuous_apply n).comp continuous_rightHalf) T
  have eq : selected T W = ⋂ j : Fin T, {y | past T y j.val = W (east T y) j.val} := by
    ext y; simp [selected,Fin.forall_iff]
  rw [eq]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    (measurable_read ((continuous_apply j.val).comp continuous_trace) T)
    ((measurable_pi_apply j.val).comp (hW.comp e))

private theorem repr (W : Half → Half) (r : Half) :
    trace (traceRightHalf.symm (W r,r))=W r ∧ rightHalf (traceRightHalf.symm (W r,r))=r := by
  have eq := traceRightHalf.apply_symm_apply (W r,r)
  rw [traceRightHalf_apply] at eq
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem realize {T : ℕ} (W : Half → Half) (x : Full)
    (h : ∀ j<T, trace x j = W (rightHalf x) j) :
    out T x = driven W T (rightHalf x) :=
  right_congr (repr W _).2.symm T (fun j hj => (h j hj).trans (congrFun (repr W _).1 j).symm)

/-- A Borel representative for the literal range. The conull decoder works
even when a comparison selects its input after seeing the output. -/
private theorem range_eq (W : Half → Half) (T : ℕ) :
    Set.range (driven W T) =ᵐ[coins ℕ] selected T W := by
  have support : ∀ᵐ y ∂coins ℕ, y ∈ Set.range (out T) := by
    rw [← (law T).map_eq]
    exact ae_map_mem_range (isCompact_range (cont T)).isClosed.measurableSet (law T).measurable.aemeasurable
  filter_upwards [decode T,support] with y hy hs
  apply propext
  constructor
  · rintro ⟨r,eq⟩
    have d := hy (traceRightHalf.symm (W r,r)) eq
    intro j hj
    rw [d.1,(repr W r).2,d.2 j hj,(repr W r).1]
  · intro h
    obtain ⟨x,eq⟩ := hs
    obtain ⟨e,p⟩ := hy x eq
    exact ⟨rightHalf x,(realize W x (fun j hj => (p j hj).symm.trans
      ((h j hj).trans (congrArg (fun r => W r j) e)))).symm.trans eq⟩

private theorem measurable_drive {W : Half → Half} (hW : Measurable W) (T : ℕ) :
    Measurable (driven W T) := (law T).measurable.comp
      (traceRightHalf.symm.continuous.measurable.comp (hW.prodMk measurable_id))

private theorem agreement {α : Type*} [MeasurableSpace α] {W V : α → Half} (hW : Measurable W) (hV : Measurable V)
    (T : ℕ) : MeasurableSet (agree W V T) := by
  have eq : agree W V T = ⋂ j : Fin T, {r | W r j.val = V r j.val} := by
    ext r; simp [agree,Fin.forall_iff]
  rw [eq]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    ((measurable_pi_apply j.val).comp hW) ((measurable_pi_apply j.val).comp hV)

private theorem graph_mass {W : Half → Half} (hW : Measurable W) (T : ℕ)
    {A : Set Half} (hA : MeasurableSet A) :
    let D := {p : Half × Half | (∀ j<T, p.1 j = W p.2 j) ∧ p.2 ∈ A}
    ((coins ℕ).prod (coins ℕ)) D = (2⁻¹ : ENNReal)^T * coins ℕ A := by
  dsimp only
  have meas : MeasurableSet {p : Half × Half | ∀ j<T, p.1 j = W p.2 j} :=
    agreement measurable_fst (hW.comp measurable_snd) T
  have hD : MeasurableSet {p : Half × Half | (∀ j<T, p.1 j = W p.2 j) ∧ p.2 ∈ A} :=
    meas.inter (hA.preimage measurable_snd)
  rw [Measure.prod_apply_symm hD]
  have sec (r : Half) : coins ℕ {w : Half | (∀ j<T, w j = W r j) ∧ r ∈ A} =
      A.indicator (fun _ => (2⁻¹ : ENNReal)^T) r := by
    by_cases hr : r∈A
    · rw [Set.indicator_of_mem hr]
      have eq : {w : Half | (∀ j<T, w j = W r j) ∧ r∈A} =
          Set.pi (Finset.range T : Set ℕ) (fun j => {W r j}) := by
        ext w; simp [hr,Set.mem_pi]
      rw [eq, coins_pi,Finset.prod_congr rfl fun j _ => coin_singleton (W r j),
        Finset.prod_const,Finset.card_range]
    · simp [hr]
  exact (lintegral_congr sec).trans (lintegral_indicator_const hA _)

/-- A measurable feedback has a range measurable in the completion. -/
theorem nullMeasurable_range {W : Half → Half} (hW : Measurable W) (T : ℕ) :
    NullMeasurableSet (Set.range (driven W T)) (coins ℕ) :=
  ⟨_,measurable_selected hW T,range_eq W T⟩

/-- The two literal ranges overlap in exactly the mass on which the same
initial right half makes both controllers prescribe the same finite word.
The identity also localizes to any measurable observation at time T. -/
theorem overlap_exact {W V : Half → Half} (hW : Measurable W) (hV : Measurable V)
    (T : ℕ) {E : Set Half} (hE : MeasurableSet E) :
    coins ℕ (Set.range (driven W T) ∩ Set.range (driven V T) ∩ E) =
      (2⁻¹ : ENNReal)^T * coins ℕ (agree W V T ∩ driven W T ⁻¹' E) := by
  let A := agree W V T ∩ driven W T ⁻¹' E
  let D := {p : Half × Half | (∀ j<T, p.1 j = W p.2 j) ∧ p.2 ∈ A}
  let S := selected T W ∩ selected T V ∩ E
  have hA : MeasurableSet A := (agreement hW hV T).inter (measurable_drive hW T hE)
  have hD : MeasurableSet D := (agreement measurable_fst (hW.comp measurable_snd) T).inter
    (hA.preimage measurable_snd)
  have hS : MeasurableSet S := ((measurable_selected hW T).inter (measurable_selected hV T)).inter hE
  have same : out T ⁻¹' S =ᵐ[coins ℤ] traceRightHalf ⁻¹' D := by
    filter_upwards [(law T).quasiMeasurePreserving.ae (decode T)] with x hx
    obtain ⟨e,p⟩ := hx x rfl
    apply propext
    change (((∀ j<T, past T (out T x) j = W (east T (out T x)) j) ∧
      (∀ j<T, past T (out T x) j = V (east T (out T x)) j)) ∧ out T x ∈ E) ↔
      ((∀ j<T, trace x j = W (rightHalf x) j) ∧
        (∀ j<T, W (rightHalf x) j = V (rightHalf x) j) ∧ driven W T (rightHalf x) ∈ E)
    rw [e]
    constructor
    · rintro ⟨⟨first,second⟩,mem⟩
      have w := fun j hj => (p j hj).symm.trans (first j hj)
      exact ⟨w,fun j hj => (first j hj).symm.trans (second j hj),(realize W x w) ▸ mem⟩
    · rintro ⟨w,eq,mem⟩
      exact ⟨⟨fun j hj => (p j hj).trans (w j hj),
        fun j hj => ((p j hj).trans (w j hj)).trans (eq j hj)⟩,(realize W x w).symm ▸ mem⟩
  calc
    _ = coins ℕ S := measure_congr (by
      filter_upwards [range_eq W T,range_eq V T] with y hw hv
      exact propext (and_congr (and_congr (Iff.of_eq hw) (Iff.of_eq hv)) Iff.rfl))
    _ = coins ℤ (out T ⁻¹' S) := ((law T).measure_preimage hS.nullMeasurableSet).symm
    _ = coins ℤ (traceRightHalf ⁻¹' D) := measure_congr same
    _ = ((coins ℕ).prod (coins ℕ)) D := measurePreserving_traceRightHalf.measure_preimage hD.nullMeasurableSet
    _ = _ := graph_mass hW T hA

theorem measurable_feedback_exact {W : Half → Half} (hW : Measurable W)
    (T : ℕ) {E : Set Half} (hE : MeasurableSet E) :
    coins ℕ (Set.range (driven W T) ∩ E) =
      (2⁻¹ : ENNReal)^T * coins ℕ (driven W T ⁻¹' E) := by
  simpa [agree] using overlap_exact hW hW T hE

/-- For a fixed initial east, the first T centre bits encode exactly the T
nearest initial cells at and west of the centre. -/
theorem left_prefix_iff (L M r : Half) (T : ℕ) :
    (∀ j<T, trace (row L r) j = trace (row M r) j) ↔ ∀ j<T, L j = M j := by
  induction T with
  | zero => simp
  | succ t ih =>
    have last (prior : ∀ j<t, L j=M j) :
        trace (row L r) t = trace (row M r) t ↔ L t = M t := by
      have same (q : ℤ) (hq : -(t : ℤ) < q) : row L r q = row M r q := by
        by_cases sign : q ≤ 0
        · simp only [row,ite_eq_left sign]; exact prior _ (by omega)
        · simp [row,sign]
      have atEdge (K : Half) : row K r (-(t : ℤ)) = K t := by simp [row]
      change evol (row L r) t 0 = evol (row M r) t 0 ↔ _
      by_cases h : L t=M t
      · simp only [h,iff_true]
        apply AlgebraicDegree.evol_congr
        intro q hq _
        rcases eq_or_lt_of_le hq with eq | lt
        · subst q; simpa using (atEdge L).trans (h.trans (atEdge M).symm)
        · exact same q (by omega)
      · simp only [h,iff_false]
        have flipped : (!L t) = M t := by cases a : L t <;> cases b : M t <;> simp_all
        have eq := AlgebraicDegree.evol_congr (x := Function.update (row L r) (-(t:ℤ))
          (!(row L r (-(t:ℤ)))) ) (y := row M r) t 0 (by
            intro q hq _
            by_cases isEdge : q = -(t:ℤ)
            · subst q; simp [atEdge,flipped]
            · rw [Function.update_of_ne isEdge]; exact same q (by omega))
        rw [evol_flip] at eq
        intro e
        rw [← e] at eq
        cases z : evol (row L r) t 0 <;> simp_all
    constructor
    · intro h
      have prior := ih.mp (fun j hj => h j (by omega))
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact prior j lt
      · subst j; exact (last prior).mp (h t (by omega))
    · intro h
      have prior : ∀ j<t, L j=M j := fun j hj => h j (by omega)
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact ih.mpr prior j lt
      · subst j; exact (last prior).mpr (h t (by omega))

open Classical in
/-- Physical fixed-left images have a dichotomy determined by the two
initial left prefixes, uniformly over every choice of tails farther west. -/
theorem fixed_left_overlap (L M : Half) (T : ℕ) :
    coins ℕ (Set.range (later L T) ∩ Set.range (later M T)) =
      if (∀ j<T, L j=M j) then (2⁻¹ : ENNReal)^T else 0 := by
  classical
  let W := fun r => trace (row L r)
  let V := fun r => trace (row M r)
  have eq := overlap_exact (continuous_wall L).measurable (continuous_wall M).measurable
    T MeasurableSet.univ
  simp only [Set.inter_univ,Set.preimage_univ] at eq
  change _ = (2⁻¹ : ENNReal)^T * coins ℕ (agree W V T) at eq
  rw [later_eq,later_eq]
  by_cases h : ∀ j<T, L j=M j
  · have allInputs : agree W V T = Set.univ :=
      Set.eq_univ_of_forall fun r => (left_prefix_iff L M r T).mpr h
    simpa [ite_eq_left h,allInputs] using eq
  · have none : agree W V T = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r hr => h ((left_prefix_iff L M r T).mp hr)
    simpa [ite_eq_right h,none] using eq

end Rule30Equivalents.DrivenRightHalf.Overlap
