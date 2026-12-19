module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal
import all Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-! ## The largest omission rule

A decoder that has recovered every diagonal up to the one ending at (v, 0) may skip the
reading at a white date v whenever no full Rule 30 history showing what it has recovered
could have a different bit at (v, −1). With a bounded memory this rule needs no finite
certificate: at the simultaneous reversal of `simultaneousLag` the two windows show the
same recovered cells, so the rule cannot fire there.
-/

/-- Full Rule 30 histories from an arbitrary starting row. -/
def Orbit (x : Nat → Int → Bool) : Prop :=
  ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))

/-- What a decoder with memory M has recovered at date v: the cells (v−s, −d) with
d ≤ s ≤ M, on or behind the last recovered diagonal, and the next centre. -/
def SamePatch (M : Nat) (x : Nat → Int → Bool) (v : Nat) (y : Nat → Int → Bool) (w : Nat) :
    Prop :=
  (∀ s ≤ M, ∀ d ≤ s, x (v-s) (-(d:Int)) = y (w-s) (-(d:Int))) ∧ x (v+1) 0 = y (w+1) 0

/-- At a white date v ≥ M, every full history from an arbitrary row at v−M that shows the
recovered patch has the same bit at (v, −1). -/
def Determined (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Prop :=
  M ≤ v ∧ x v 0 = false ∧ ∀ y z, Orbit y → Orbit z →
    SamePatch M x v y M → SamePatch M x v z M → y M (-1) = z M (-1)

theorem SamePatch.trans {M : Nat} {x y z : Nat → Int → Bool} {v w u : Nat}
    (a : SamePatch M x v y w) (b : SamePatch M y w z u) : SamePatch M x v z u :=
  ⟨fun s hs d hd => (a.1 s hs d hd).trans (b.1 s hs d hd), a.2.trans b.2⟩

theorem SamePatch.symm {M : Nat} {x y : Nat → Int → Bool} {v w : Nat}
    (a : SamePatch M x v y w) : SamePatch M y w x v :=
  ⟨fun s hs d hd => (a.1 s hs d hd).symm, a.2.symm⟩

private theorem shiftOrbit {x : Nat → Int → Bool} (hx : Orbit x) (a : Nat) :
    Orbit (fun t => x (a+t)) := fun t j => hx (a+t) j

private theorem shiftPatch (M : Nat) (x : Nat → Int → Bool) {v : Nat} (h : M ≤ v) :
    SamePatch M x v (fun t => x (v-M+t)) M :=
  ⟨fun s hs d _ => by dsimp only; rw [show v-M+(M-s) = v-s by omega],
   by dsimp only; rw [show v-M+(M+1) = v+1 by omega]⟩

/-- The rule reads only the recovered patch. -/
theorem Determined.ofPatch {M : Nat} {x y : Nat → Int → Bool} {v w : Nat} (hw : M ≤ w)
    (p : SamePatch M x v y w) (h : Determined M x v) : Determined M y w := by
  obtain ⟨_,white,all⟩ := h
  refine ⟨hw,?_,fun a b ha hb pa pb => all a b ha hb (p.trans pa) (p.trans pb)⟩
  have e := p.1 0 (Nat.zero_le _) 0 (Nat.le_refl _)
  simp only [Nat.sub_zero] at e
  exact e ▸ white

/-- When the rule fires, the patch fixes the bit at (v, −1) among full histories. -/
theorem Determined.sound {M : Nat} {x y : Nat → Int → Bool} {v w : Nat}
    (hx : Orbit x) (hy : Orbit y) (h : Determined M x v) (p : SamePatch M x v y w)
    (hw : M ≤ w) : x v (-1) = y w (-1) := by
  have e := h.2.2 _ _ (shiftOrbit hx (v-M)) (shiftOrbit hy (w-M)) (shiftPatch M x h.1)
    (p.trans (shiftPatch M y hw))
  simp only [show v-M+M = v by have := h.1; omega, show w-M+M = w by omega] at e
  exact e

/-- More memory can only enlarge the rule. -/
theorem Determined.mono {M M' : Nat} {x : Nat → Int → Bool} {v : Nat} (le : M ≤ M')
    (hv : M' ≤ v) (h : Determined M x v) : Determined M' x v := by
  refine ⟨hv,h.2.1,fun y z hy hz py pz => ?_⟩
  let k := M'-M
  have restrict (a : Nat → Int → Bool) (pa : SamePatch M' x v a M') :
      SamePatch M x v (fun t => a (k+t)) M :=
    ⟨fun s hs d hd => by
      dsimp only
      rw [show k+(M-s) = M'-s by omega]
      exact pa.1 s (by omega) d hd,
     by dsimp only; rw [show k+(M+1) = M'+1 by omega]; exact pa.2⟩
  have e := h.2.2 _ _ (shiftOrbit hy k) (shiftOrbit hz k) (restrict y py) (restrict z pz)
  simp only [show k+M = M' by omega] at e
  exact e

/-- Before the first disagreement at the western neighbour, two windows with equal
centres show the same triangle. -/
private theorem triangle (t u i : Nat)
    (centerEq : ∀ j ≤ i, cell (t+j) 0 = cell (u+j) 0)
    (prior : ∀ j < i, cell (t+j) (-1) = cell (u+j) (-1)) :
    ∀ s d : Nat, s+d ≤ i → cell (t+s) (-(d:Int)) = cell (u+s) (-(d:Int)) := by
  intro s d h
  cases d with
  | zero => exact centerEq s (by omega)
  | succ d =>
    exact (matching (t+s) (u+s) d
      (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun j hj => by rw [Nat.add_assoc,Nat.add_assoc]; exact prior _ (by omega))).2

/-- `delayedWitness`, which also keeps the triangle behind the reversed diagonal. -/
theorem witnessPatch (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧ cell (t+i) 1 ≠ cell (u+i) 1 ∧
      (∀ d : Nat, 0 < d → d ≤ i+1 →
        cell (t+i-(d-1)) (-(d:Int)) ≠ cell (u+i-(d-1)) (-(d:Int))) ∧
      ∀ s d : Nat, s+d ≤ i → cell (t+s) (-(d:Int)) = cell (u+s) (-(d:Int)) := by
  rcases firstSplit t u u with agree | ⟨i,hi,split,prior⟩
  · have e := (matching t u (u-1) (fun j hj => centerEq _ (by omega))
      (fun j hj => agree _ (by omega))).2
    rw [show u-1+1=u by omega] at e
    unfold atDepth at e
    rw [cell_left_edge, cell_eq_false_of_lt t _ (by omega)] at e
    contradiction
  · have late : D ≤ i+1 := by
      by_cases h : i < D-1
      · exact (split (initial i h)).elim
      · omega
    have m := mirrorSplit (t+i) (u+i) (centerEq _ (by omega))
      (by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega)) split
    refine ⟨i,hi,late,m.1,m.2,?_,triangle t u i (fun k _ => centerEq k (by omega)) prior⟩
    intro d hd le eq
    have e := (delayed (t+i-(d-1)) (u+i-(d-1)) d hd
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact centerEq _ (by omega))
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact prior _ (by omega))).mp eq
    rw [show t+i-(d-1)+(d-1)=t+i by omega,show u+i-(d-1)+(d-1)=u+i by omega] at e
    exact split e

/-- `simultaneousLag`, which also keeps the triangle: through the D−1 dates before the
endpoint, every cell on or behind the last diagonal before the reversed one is the same
at both dates. -/
theorem lagPatch {T P : Nat} (hp : 0 < P)
    (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (S D : Nat) (hs : T ≤ S) (hd : 0 < D) :
    ∃ v k : Nat, S+(D-1) ≤ v ∧ v < 2*(S+2^(delayedPrefix S D).length*P) ∧
      0 < k ∧ k ≤ 2^(delayedPrefix S D).length ∧
      cell v 0 = false ∧ cell v 1 ≠ cell (v+k*P) 1 ∧
      (∀ d : Nat, 0 < d → d ≤ D →
        cell (v-(d-1)) (-(d:Int)) ≠ cell (v-(d-1)+k*P) (-(d:Int))) ∧
      ∀ s d : Nat, d ≤ s → s < D → cell (v-s) (-(d:Int)) = cell (v-s+k*P) (-(d:Int)) := by
  let code (j : Nat) := (delayedPrefix S D).map (fun i => cell (S+j*P+i) (-1))
  have hlen (j : Nat) : (code j).length = (delayedPrefix S D).length := by simp [code]
  obtain ⟨m,n,lt,hn,e⟩ := pigeonhole _ code hlen
  have fixed (j i : Nat) : cell (S+j*P+i) 0 = cell (S+i) 0 := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f := fun t => cell t 0) per j _ (by omega)
  have eq (i : Nat) : cell (S+m*P+i) 0 = cell (S+n*P+i) 0 :=
    (fixed _ _).trans (fixed _ _).symm
  have ini (i : Nat) (hi : i < D-1) : cell (S+m*P+i) (-1) = cell (S+n*P+i) (-1) := by
    cases c : cell (S+i) 0 with
    | false =>
      unfold code at e
      exact List.map_inj_left.mp e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [c]⟩)
    | true =>
      have h := (fixed m i).trans c
      have g := (fixed n i).trans c
      change cell (S+m*P+i) (0-1) = cell (S+n*P+i) (0-1)
      rw [cell_left _ 0,cell_left _ 0,h,g,Bool.true_or,Bool.true_or,
        Nat.add_assoc (S+m*P),Nat.add_assoc (S+n*P),eq (i+1)]
  have gap := Nat.mul_lt_mul_of_pos_right lt hp
  obtain ⟨i,hi,late,white,east,west,tri⟩ := witnessPatch (S+m*P) (S+n*P) D
    (by omega) (fun i _ => eq i) ini
  have maxGap := Nat.mul_le_mul_right P hn
  have add : m*P+(n-m)*P=n*P := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  refine ⟨S+m*P+i,n-m,by omega,by omega,by omega,by omega,white,?_,?_,?_⟩
  · rwa [show S+m*P+i+(n-m)*P=S+n*P+i by omega]
  · intro d pos le
    rw [show S+m*P+i-(d-1)+(n-m)*P=S+n*P+i-(d-1) by omega]
    exact west d pos (by omega)
  · intro s d ds sD
    rw [show S+m*P+i-s = S+m*P+(i-s) by omega,
      show S+m*P+(i-s)+(n-m)*P = S+n*P+(i-s) by omega]
    exact tri (i-s) d (by omega)

/-- Any omission rule that decides from the patch recovered with memory M, and fires only
where that patch fixes the bit at (v, −1), keeps every fixed self-dual report aperiodic
when the centre is eventually periodic. The skipped dates report 1, as black dates do.
This includes `alignedAperiodic` (no omissions) and `reducedAperiodic` (the three tests). -/
theorem omittedAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F)
    (M N : Nat) (drop : Nat → Bool)
    (patch : ∀ v w, N ≤ v → N ≤ w → SamePatch M cell v cell w → drop v = drop w)
    (sound : ∀ v w, N ≤ v → N ≤ w → SamePatch M cell v cell w → drop v = true →
      cell v 0 = false → cell v (-1) = cell w (-1))
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => drop v || alignedMask F v) := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨v,k,late,_,_,_,white,east,west,tri⟩ :=
    lagPatch hp per (T+N) (max D (M+1)) (by omega) (by omega)
  have same := periodic_mul (f := fun t => cell t 0) per k v (by omega)
  have next := periodic_mul (f := fun t => cell t 0) per k (v+1) (by omega)
  have p : SamePatch M cell v cell (v+k*P) :=
    ⟨fun s hs d hd => by
      rw [show v+k*P-s = v-s+k*P by omega]
      exact tri s d hd (by omega),
     by rw [show v+k*P+1 = v+1+k*P by omega]; exact next.symm⟩
  have w1 := west 1 (by decide) (by omega)
  change cell v (-1) ≠ cell (v+k*P) (-1) at w1
  have no : drop v = false := by
    cases o : drop v with
    | false => rfl
    | true => exact absurd (sound v (v+k*P) (by omega) (by omega) p o white) w1
  have no' : drop (v+k*P) = false := (patch v (v+k*P) (by omega) (by omega) p).symm.trans no
  have flip := negRead D v (v+k*P) east (fun d pos le => by
    rw [show v+k*P-(d-1)=v-(d-1)+k*P by omega]
    exact west d pos (by omega))
  have e := periodic_mul (f := fun v => drop v || alignedMask F v) mask k v (by omega)
  simp only [no,no',Bool.false_or] at e
  exact negMask white same.symm flip F dual e.symm

/-- The seed is a full history. -/
theorem orbit_cell : Orbit cell := fun _ _ => rfl

/-- The rule as a report: 1 where the largest rule with memory M omits. -/
noncomputable def determinedFlag (M v : Nat) : Bool :=
  @decide (Determined M cell v) (Classical.propDecidable _)

/-- The largest omission rule, at any fixed memory M, leaves every fixed self-dual report
aperiodic under an eventually periodic centre. -/
theorem determinedAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F) (M : Nat)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => determinedFlag M v || alignedMask F v) := by
  apply omittedAperiodic F dual M M (determinedFlag M) _ _ ep
  · intro v w hv hw p
    unfold determinedFlag
    by_cases h : Determined M cell v
    · rw [@decide_eq_true _ (Classical.propDecidable _) h,
        @decide_eq_true _ (Classical.propDecidable _) (h.ofPatch hw p)]
    · have g : ¬ Determined M cell w := fun g => h (g.ofPatch hv p.symm)
      rw [@decide_eq_false _ (Classical.propDecidable _) h,
        @decide_eq_false _ (Classical.propDecidable _) g]
  · intro v w _ hw p o _
    exact (@of_decide_eq_true _ (Classical.propDecidable _) o).sound orbit_cell orbit_cell p hw

/-- In full histories, omit every white reading that some memory already fixes.
The decision uses only the recovered triangle and the centre. -/
theorem decodeDetermined {x y : Nat → Int → Bool} {L : Nat}
    (sx : Orbit x) (sy : Orbit y)
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (read : ∀ i, i+1 < L → x i 0 = false → (¬ ∃ M, Determined M x i) →
      ∃ D : Nat, 0 < D ∧ D ≤ i+1 ∧ ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  have hx : History L x := fun t _ j _ => sx t j
  have hy : History L y := fun t _ j _ => sy t j
  apply decodeByStep hx hy centerEq
  intro i hi prior white east diff
  by_cases det : ∃ M, Determined M x i
  · obtain ⟨M,h⟩ := det
    have p : SamePatch M x i y i :=
      ⟨fun s hs d hd => prior (i-s) d (by have := h.1; omega), centerEq (i+1) hi⟩
    exact diff (h.sound sx sy p h.1)
  obtain ⟨D,_,bound,F,dual,eq⟩ := read i hi white det
  rw [historyReverse hx hy i hi prior east diff D bound,dual] at eq
  exact (by decide : ∀ b : Bool, b ≠ !b) _ eq

/-! ## The rule only asks about the east

On a white date t the recovered cells give the east bit, since the next centre is
W(t) xor E(t). The rule fires as soon as the centre and these white-date east bits fix
the east bit at v. -/

/-- The centre on [v−M, v] and the east bits on the white dates in [v−M, v). -/
def EastAgree (M : Nat) (x : Nat → Int → Bool) (v : Nat) (y : Nat → Int → Bool) : Prop :=
  (∀ s ≤ M, y (M-s) 0 = x (v-s) 0) ∧
  ∀ s, 0 < s → s ≤ M → x (v-s) 0 = false → y (M-s) 1 = x (v-s) 1

/-- Every full history that shows that centre and those east bits has the same east bit
at the white date v. -/
def EastFixed (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Prop :=
  M ≤ v ∧ x v 0 = false ∧ ∀ y z, Orbit y → Orbit z →
    EastAgree M x v y → EastAgree M x v z → y M 1 = z M 1

theorem EastFixed.determined {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Orbit x)
    (h : EastFixed M x v) : Determined M x v := by
  obtain ⟨hv,white,all⟩ := h
  have agree (y : Nat → Int → Bool) (hy : Orbit y) (p : SamePatch M x v y M) :
      EastAgree M x v y := by
    refine ⟨fun s hs => by simpa using (p.1 s hs 0 (Nat.zero_le _)).symm,?_⟩
    intro s pos hs w
    have c0 : x (v-s) 0 = y (M-s) 0 := by simpa using p.1 s hs 0 (Nat.zero_le _)
    have c1 : x (v-s+1) 0 = y (M-s+1) 0 := by
      have := p.1 (s-1) (by omega) 0 (Nat.zero_le _)
      simp only [Int.natCast_zero, Int.neg_zero] at this
      rwa [show v-(s-1) = v-s+1 by omega, show M-(s-1) = M-s+1 by omega] at this
    have w1 : x (v-s) (-1) = y (M-s) (-1) := p.1 s hs 1 pos
    rw [hx,hy] at c1
    rw [← c0,w] at c1
    simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide, w1] at c1
    exact ((by decide : ∀ a b c : Bool, rule a false b = rule a false c → b = c) _ _ _ c1).symm
  refine ⟨hv,white,fun y z hy hz py pz => ?_⟩
  have e := all y z hy hz (agree y hy py) (agree z hz pz)
  have cy := py.2
  have cz := pz.2
  rw [hy] at cy
  rw [hz] at cz
  have yw : y M 0 = false := by simpa [white] using (py.1 0 (Nat.zero_le _) 0 (Nat.le_refl _)).symm
  have zw : z M 0 = false := by simpa [white] using (pz.1 0 (Nat.zero_le _) 0 (Nat.le_refl _)).symm
  simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide, yw, zw] at cy cz
  rw [e] at cy
  exact (by decide : ∀ a b c d : Bool, d = rule a false c → d = rule b false c → a = b)
    _ _ _ _ cy cz

/-- Memory one: after a white date whose western neighbour is black, a second white date
has a black east neighbour, so its western neighbour is the complement of the next centre. -/
theorem whiteRepeat {x : Nat → Int → Bool} (hx : Orbit x) {v : Nat} (hv : 1 ≤ v)
    (prev : x (v-1) 0 = false) (white : x v 0 = false) (black : x (v-1) (-1) = true) :
    Determined 1 x v ∧ x v (-1) = !x (v+1) 0 := by
  have ev : x (v-1) 1 = true := by
    have c := hx (v-1) 0
    rw [show v-1+1 = v by omega, white, prev] at c
    simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide] at c
    rw [black] at c
    exact (by decide : ∀ b : Bool, false = rule true false b → b = true) _ c
  refine ⟨EastFixed.determined hx ⟨hv,white,fun y z hy hz ay az => ?_⟩,?_⟩
  · have go (a : Nat → Int → Bool) (ha : Orbit a) (aa : EastAgree 1 x v a) : a 1 1 = true := by
      have c0 : a 0 0 = false := by simpa [prev] using aa.1 1 (Nat.le_refl _)
      have e0 : a 0 1 = true := by simpa [ev] using aa.2 1 (by decide) (Nat.le_refl _) prev
      rw [ha 0 1]
      simp only [show (1:Int)-1 = 0 by decide, c0, e0]
      exact (by decide : ∀ b : Bool, rule false true b = true) _
    rw [go y hy ay, go z hz az]
  · have c := hx v 0
    have e1 : x v 1 = true := by
      rw [show v = v-1+1 by omega, hx (v-1) 1]
      simp only [show (1:Int)-1 = 0 by decide, prev, ev]
      exact (by decide : ∀ b : Bool, rule false true b = true) _
    simp only [show (0:Int)-1 = -1 by decide, show (0:Int)+1 = 1 by decide, white, e1] at c
    rw [c]
    cases x v (-1) <;> decide

/-- The western half of x from date a and the eastern half of y from date 0, with the launch
bit at −(M+1) complemented. -/
private def splice (M a : Nat) (x y : Nat → Int → Bool) : Nat → Int → Bool
  | 0, j => if j ≤ 0 then (if j = -((M:Int)+1) then !x a j else x a j) else y 0 j
  | t+1, j => rule (splice M a x y t (j-1)) (splice M a x y t j) (splice M a x y t (j+1))

private theorem spliceOrbit (M a : Nat) (x y : Nat → Int → Bool) : Orbit (splice M a x y) :=
  fun _ _ => rfl

/-- Up to date M the splice is x right of the moving front, y east of the centre, and the
complement of x on the front. -/
private theorem spliceCone {M a : Nat} {x y : Nat → Int → Bool} (hx : Orbit x) (hy : Orbit y)
    (centre : ∀ t ≤ M, y t 0 = x (a+t) 0)
    (east : ∀ t < M, x (a+t) 0 = false → y t 1 = x (a+t) 1) :
    ∀ t ≤ M, ∀ j : Int,
      ((t:Int)-((M:Int)+1) < j → j ≤ 0 → splice M a x y t j = x (a+t) j) ∧
      (1 ≤ j → splice M a x y t j = y t j) ∧
      (j = (t:Int)-((M:Int)+1) → splice M a x y t j = !x (a+t) j) := by
  intro t
  induction t with
  | zero =>
    intro _ j
    refine ⟨fun lo hi => ?_, fun lo => ?_, fun e => ?_⟩
    · simp only [splice, ite_eq_left hi, ite_eq_right (show ¬ j = -((M:Int)+1) by omega),
        Nat.add_zero]
    · simp only [splice, ite_eq_right (show ¬ j ≤ 0 by omega)]
    · simp only [splice, ite_eq_left (show j ≤ 0 by omega),
        ite_eq_left (show j = -((M:Int)+1) by omega), Nat.add_zero]
  | succ t ih =>
    intro ht j
    have I := ih (by omega)
    have step : splice M a x y (t+1) j =
        rule (splice M a x y t (j-1)) (splice M a x y t j) (splice M a x y t (j+1)) := rfl
    refine ⟨fun lo hi => ?_, fun lo => ?_, fun e => ?_⟩
    · rw [step, show a+(t+1) = a+t+1 by omega, hx, (I (j-1)).1 (by omega) (by omega),
        (I j).1 (by omega) hi]
      by_cases z : j+1 ≤ 0
      · rw [(I (j+1)).1 (by omega) z]
      · have j0 : j = 0 := by omega
        subst j0
        rw [(I (0+1)).2.1 (by omega)]
        cases c : x (a+t) 0 with
        | true => exact (by decide : ∀ l r s : Bool, rule l true r = rule l true s) _ _ _
        | false => rw [show (0:Int)+1 = 1 by decide, east t (by omega) c]
    · rw [step, hy, (I j).2.1 lo, (I (j+1)).2.1 (by omega)]
      by_cases o : j = 1
      · subst o
        rw [(I (1-1)).1 (by omega) (by omega), show (1:Int)-1 = 0 by decide,
          ← centre t (by omega)]
      · rw [(I (j-1)).2.1 (by omega)]
    · rw [step, show a+(t+1) = a+t+1 by omega, hx, (I (j-1)).2.2 (by omega),
        (I j).1 (by omega) (by omega), (I (j+1)).1 (by omega) (by omega)]
      exact (by decide : ∀ a b c : Bool, rule (!a) b c = !rule a b c) _ _ _

/-- Conversely, whenever the rule fires, the centre and the white-date east bits alone fix
the east bit: a history with another east bit would splice into one showing the same patch
with the other western bit. -/
theorem Determined.eastFixed {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Orbit x)
    (h : Determined M x v) : EastFixed M x v := by
  obtain ⟨hv,white,all⟩ := h
  refine ⟨hv,white,?_⟩
  have one (y : Nat → Int → Bool) (hy : Orbit y) (ay : EastAgree M x v y) : y M 1 = x v 1 := by
    apply Classical.byContradiction
    intro ne
    have cone := spliceCone (M := M) (a := v-M) hx hy
      (fun t ht => by
        have e := ay.1 (M-t) (by omega)
        rwa [show M-(M-t) = t by omega, show v-(M-t) = v-M+t by omega] at e)
      (fun t ht w => by
        have e := ay.2 (M-t) (by omega) (by omega) (by rwa [show v-(M-t) = v-M+t by omega])
        rwa [show M-(M-t) = t by omega, show v-(M-t) = v-M+t by omega] at e)
    have p : SamePatch M x v (splice M (v-M) x y) M := by
      refine ⟨fun s hs d hd => ?_, ?_⟩
      · rw [(cone (M-s) (by omega) (-(d:Int))).1 (by omega) (by omega),
          show v-M+(M-s) = v-s by omega]
      · have c : splice M (v-M) x y (M+1) 0 = rule (splice M (v-M) x y M (0-1))
            (splice M (v-M) x y M 0) (splice M (v-M) x y M (0+1)) := rfl
        rw [c, (cone M (Nat.le_refl _) (0-1)).2.2 (by omega),
          (cone M (Nat.le_refl _) 0).1 (by omega) (by omega),
          (cone M (Nat.le_refl _) (0+1)).2.1 (by omega), show v-M+M = v by omega, hx, white]
        simp only [show (0:Int)+1 = 1 by decide]
        revert ne
        cases y M 1 <;> cases x v 1 <;> cases x v (0-1) <;> decide
    have e : x (v-M+M) (-1) = splice M (v-M) x y M (-1) :=
      all _ _ (shiftOrbit hx (v-M)) (spliceOrbit M (v-M) x y) (shiftPatch M x hv) p
    rw [(cone M (Nat.le_refl _) (-1)).2.2 (by omega), show v-M+M = v by omega] at e
    exact (by decide : ∀ b : Bool, b ≠ !b) _ e
  intro y z hy hz ay az
  rw [one y hy ay, one z hz az]

/-- The largest rule reads nothing west of the centre except through the east bits it
recovers on white dates. -/
theorem determined_iff_eastFixed {M : Nat} {x : Nat → Int → Bool} {v : Nat} (hx : Orbit x) :
    Determined M x v ↔ EastFixed M x v :=
  ⟨Determined.eastFixed hx, EastFixed.determined hx⟩

/-- Memory one as a computable rule: skip a white date that follows a white date whose
western neighbour is black. -/
def repeatFlag (v : Nat) : Bool :=
  decide (1 ≤ v) && !cell (v-1) 0 && !cell v 0 && cell (v-1) (-1)

/-- With those dates reporting 1, no fixed self-dual report is eventually periodic if the
centre is. -/
theorem repeatAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => repeatFlag v || alignedMask F v) := by
  have read (v w : Nat) (hv : 1 ≤ v) (hw : 1 ≤ w) (p : SamePatch 1 cell v cell w) :
      repeatFlag v = repeatFlag w := by
    have a := p.1 1 (Nat.le_refl _) 0 (by decide)
    have b := p.1 0 (by decide) 0 (by decide)
    have c := p.1 1 (Nat.le_refl _) 1 (Nat.le_refl _)
    simp only [Nat.sub_zero, Int.natCast_zero, Int.neg_zero] at a b
    change cell (v-1) (-1) = cell (w-1) (-1) at c
    simp only [repeatFlag, decide_eq_true hv, decide_eq_true hw, a, b, c]
  apply omittedAperiodic F dual 1 1 repeatFlag (fun v w hv hw p => read v w hv hw p) _ ep
  intro v w hv hw p o _
  have o' := (read v w hv hw p).symm.trans o
  simp only [repeatFlag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at o o'
  have rv := (whiteRepeat orbit_cell hv o.1.1.2 o.1.2 o.2).2
  have rw' := (whiteRepeat orbit_cell hw o'.1.1.2 o'.1.2 o'.2).2
  rw [rv, rw', p.2]

end Ruliology.CellularAutomata.Rule30DiagonalReversal
