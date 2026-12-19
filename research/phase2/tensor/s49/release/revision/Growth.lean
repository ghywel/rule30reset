module
public import EastSearch
public import Ruliology.CellularAutomata.Rule30DiagonalReversal
import all Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen


/-! ## Forced differences with growing memory -/

/-- At any two late dates with identical recovered patches large enough
for both decisions, equal labels must settle the next western bit.
Only white dates need this property. -/
def Separates (N : Nat) (memory : Nat → Nat) (label : Nat → Bool) : Prop :=
  ∀ v w n, N ≤ v → N ≤ w → n ≤ v → n ≤ w → memory v ≤ n → memory w ≤ n →
    SamePatch n cell v cell w → cell v 0 = false → cell v (-1) ≠ cell w (-1) →
    label v ≠ label w

/-- Both endpoints fit inside the deadline. The bound K applies only
at the selected clock phase. -/
theorem growingSeparation {N T P n K : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (hp : 0 < P) (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (late : N ≤ T) (cap : Cap T P n K P)
    (cost : ∀ t, T+n ≤ t → t < 2*(T+K*P) → memory t ≤ n) :
    ∃ v w, T+n ≤ v ∧ v < w ∧ w < 2*(T+K*P) ∧ P ∣ w-v ∧
      SamePatch n cell v cell w ∧ cell v 0 = false ∧
      cell v (-1) ≠ cell w (-1) ∧ label v ≠ label w := by
  obtain ⟨a,b,ab,bK,ini⟩ := cap T (Nat.le_refl _) (by simp) id
  change Match (T+a*P) (T+b*P) n at ini
  have gap := Nat.mul_lt_mul_of_pos_right ab hp
  have bound := Nat.mul_le_mul_right P bK
  have eq := centers per (S:=T) (Nat.le_refl _) a b
  obtain ⟨i,hi,dep,white,east,west,tri⟩ :=
    witnessPatch (T+a*P) (T+b*P) (n+1) (by omega) (fun i _ => eq i) ini
  let v := T+a*P+i
  let w := T+b*P+i
  have lo : T+n ≤ v := by unfold v; omega
  have lt : v < w := by unfold v w; omega
  have up : w < 2*(T+K*P) := by unfold w; omega
  have same : cell v 0 = cell w 0 := eq i
  have next : cell (v+1) 0 = cell (w+1) 0 := by
    unfold v w
    rw [Nat.add_assoc (T+a*P),Nat.add_assoc (T+b*P)]
    exact eq _
  have p (M : Nat) (h : M ≤ n) : SamePatch M cell v cell w := by
    refine ⟨fun s hs d hd => ?_,next⟩
    rw [show v-s=T+a*P+(i-s) by unfold v; omega,
        show w-s=T+b*P+(i-s) by unfold w; omega]
    exact tri (i-s) d (by omega)
  have av := cost v lo (by omega)
  have aw := cost w (by omega) up
  have diff : cell v (-1) ≠ cell w (-1) := west 1 (by decide) (by omega)
  refine ⟨v,w,lo,lt,up,⟨b-a,?_⟩,p n (by omega),white,diff,
    safe v w n (by omega) (by omega) (by omega) (by omega) av aw
      (p _ (by omega)) white diff⟩
  rw [Nat.mul_comm, Nat.sub_mul]
  unfold v w
  omega

private theorem repeatedWhites {T P : Nat}
    (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0) (r : Nat) :
    (delayedPrefix T (r*P+1)).length = r*(delayedPrefix T (P+1)).length := by
  simp only [delayedPrefix,Nat.add_sub_cancel]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,List.range_add,List.filter_append,List.length_append,ih,
      List.filter_map,List.length_map,Nat.succ_mul]
    have rep : ((fun i => !cell (T+i) 0) ∘ (fun i => r*P+i)) = fun i => !cell (T+i) 0 := by
      funext i
      simp only [Function.comp_apply,← Nat.add_assoc]
      rw [Nat.add_right_comm]
      have h := periodic_mul (f:=fun t => cell t 0) per r (T+i) (by omega)
      rw [h]
    rw [rep]

private theorem strictWhites {T P : Nat} (hp : 0 < P) (black : cell T 0 = true) :
    (delayedPrefix T (P+1)).length < P := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have h := List.length_filter_le (fun i => !cell (T+i) 0)
    ((List.range q).map (fun i => 1+i))
  simp only [List.length_map,List.length_range] at h
  simp only [delayedPrefix,Nat.add_sub_cancel]
  rw [show q.succ=1+q by omega,List.range_add,List.filter_append]
  simpa [List.range_succ,black,Nat.add_comm 1 q] using Nat.lt_succ_of_le h

/-- It suffices to find a suitable horizon for each common period. -/
theorem growingAperiodic {N : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (horizon : ∀ T P, N ≤ T → 0 < P → cell T 0 = true →
      (∀ t ≥ T, cell (t+P) 0 = cell t 0) →
      ∃ n K, Cap T P n K P ∧
        ∀ t, T+n ≤ t → t < 2*(T+K*P) → memory t ≤ n)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  intro obs
  obtain ⟨S,P,hp,per,mask⟩ := common_period ep obs
  have go : ∃ T ≥ S+N, cell T 0 = true := by
    apply Classical.byContradiction
    intro never
    apply Rule30Prize.no_column_eventually_constant 0
    refine ⟨S+N,false,fun t ht => ?_⟩
    cases e : cell t 0 with
    | false => rfl
    | true => exact (never ⟨t,ht,e⟩).elim
  obtain ⟨T,hT,c⟩ := go
  have later : ∀ t ≥ T, cell (t+P) 0 = cell t 0 := fun t ht => per t (by omega)
  obtain ⟨n,K,cap,cost⟩ := horizon T P (by omega) hp c later
  obtain ⟨v,w,lo,lt,_,⟨k,hk⟩,_,_,_,bad⟩ :=
    growingSeparation safe hp later (by omega) cap cost
  have e := periodic_mul mask k v (by omega)
  rw [show v+k*P=w by rw [Nat.mul_comm]; omega] at e
  exact bad e.symm

private theorem deadlineLog {t T P m : Nat} (pos : 0 < t)
    (up : t < 2*(T+2^m*P)) : t.log2 < m+(2*T+2*P) := by
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.pow_add]
  have b : 1 ≤ 2^m := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_right T b
  calc
    t < 2*(T+2^m*P) := up
    _ ≤ 2^m*(2*T+2*P) := by
      rw [Nat.mul_add (2^m),← Nat.mul_assoc (2^m) 2 T,← Nat.mul_assoc (2^m) 2 P,
        Nat.mul_comm (2^m) 2,Nat.mul_assoc 2 _ T,Nat.mul_assoc 2 _ P]
      omega
    _ ≤ 2^m*2^(2*T+2*P) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Memory growing as floor(log₂ v) plus any fixed additive constant is safe.
The test and its memory may vary arbitrarily beneath that bound. -/
theorem logarithmicAperiodic {N A : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply growingAperiodic safe _ ep
  intro T P hT hp black per
  let r := 2*T + 2*P + A
  let m := (delayedPrefix T (P+1)).length
  have gap : m+1 ≤ P := strictWhites hp black
  have slack := Nat.mul_le_mul_left r gap
  rw [Nat.mul_add, Nat.mul_one] at slack
  have cap := onePhaseCap (w:=r*P) per
  rw [repeatedWhites per r] at cap
  refine ⟨r*P,2^(r*m),cap,?_⟩
  intro t lo up
  have pos : 0 < t := by unfold r at *; omega
  have b := deadlineLog pos up
  have g := growth t (by omega)
  unfold r at *
  omega

/-- A full-history lossless report separates two dates whenever the
matched triangle reaches the startup length D−1. -/
theorem Full.separate {D v w n : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (deep : D-1 ≤ n)
    (hv : n ≤ v) (hw : n ≤ w) (p : SamePatch n cell v cell w)
    (white : cell v 0 = false) (diff : cell v (-1) ≠ cell w (-1)) :
    F (aligned D v) ≠ F (aligned D w) := by
  intro eq
  let a := v-(D-1)
  let b := w-(D-1)
  have av : a+(D-1)=v := by omega
  have bw : b+(D-1)=w := by omega
  have c : ∀ i < D+1, cell (a+i) 0 = cell (b+i) 0 := by
    intro i hi
    by_cases last : i = D
    · rw [show a+i=v+1 by omega,show b+i=w+1 by omega] <;> exact p.2
    rw [show a+i=v-(D-1-i) by omega,show b+i=w-(D-1-i) by omega]
    exact p.1 _ (by omega) 0 (by omega)
  have init : ∀ i < D-1, cell (a+i) (-1) = cell (b+i) (-1) := by
    intro i hi
    rw [show a+i=v-(D-1-i) by omega,show b+i=w-(D-1-i) by omega]
    exact p.1 _ (by omega) 1 (by omega)
  have e := (Full.lossless_iff_test hd F).mp loss _ _
    (shiftOrbit orbit_cell a) (shiftOrbit orbit_cell b) c init
    (by simpa only [av] using white)
    (by rw [Full.align,Full.align,av,bw]; exact eq)
  rw [av,bw] at e
  exact diff e

/-- Black and already determined dates may carry arbitrary labels.
The memory may vary with time. Neither a fixed omission decision nor
self-duality on the whole Boolean cube is needed. -/
theorem Full.freeLabelsAperiodic {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (label : Nat → Bool)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply logarithmicAperiodic (N:=N) (A:=A+D) (memory:=fun v => max (memory v) (D-1)) _ _ ep
  · intro v w n lv lw hv hw mv mw p white diff
    change max (memory v) (D-1) ≤ n at mv
    change max (memory w) (D-1) ≤ n at mw
    have mv : memory v ≤ n ∧ D-1 ≤ n := by omega
    have mw : memory w ≤ n ∧ D-1 ≤ n := by omega
    have other : cell w 0 = false := by
      have h := p.1 0 (by omega) 0 (by omega)
      change cell (v-0) 0 = cell (w-0) 0 at h
      simpa using h.symm.trans white
    have left : ¬Determined (memory v) cell v := fun h =>
      diff ((h.mono mv.1 hv).sound orbit_cell orbit_cell p hw)
    have right : ¬Determined (memory w) cell w := fun h =>
      diff ((h.mono mw.1 hw).sound orbit_cell orbit_cell p.symm hv).symm
    rw [keep v lv white left,keep w lw other right]
    exact Full.separate hd loss mv.2 hv hw p white diff
  · intro t ht
    have := growth t ht
    omega

/-- A verified implementation, valid in particular at unbounded logarithmic memory. -/
theorem EastSearch.logarithmicFlag {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => flag (memory v) cell v || alignedMask F v) := by
  apply Full.freeLabelsAperiodic hd loss memory growth _ _ ep
  intro v hv white no
  have h : flag (memory v) cell v = false := by
    cases q : flag (memory v) cell v
    · rfl
    · exact (no ((flag_iff_determined orbit_cell _ _).mp q)).elim
  simp [h,alignedMask,white]

end Ruliology.CellularAutomata.Rule30DiagonalReversal
