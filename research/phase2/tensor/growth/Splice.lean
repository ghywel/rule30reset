module
public import Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-- Start a full history at age a and keep the actual centre up to
but excluding t+n.  Until t it shows the actual masked east C OR E.
At t it switches to the n masked bits starting at u. -/
def EastSplice (a t u n : Nat) : Prop :=
  ∃ y, Orbit y ∧
    (∀ j, a ≤ j → j < t+n → y (j-a) 0 = cell j 0) ∧
    (∀ j, a ≤ j → j < t → (y (j-a) 0 || y (j-a) 1) = (cell j 0 || cell j 1)) ∧
    ∀ i < n, (y (t+i-a) 0 || y (t+i-a) 1) = (cell (u+i) 0 || cell (u+i) 1)

private theorem sameOr (v w : Nat)
    (h : cell v (-1) = cell w (-1)) (c : cell (v+1) 0 = cell (w+1) 0) :
    (cell v 0 || cell v 1) = (cell w 0 || cell w 1) := by
  change cell v (0-1) = cell w (0-1) at h
  rw [cell_left,cell_left,c] at h
  change (cell (w+1) 0 ^^ (cell v 0 || cell v 1)) =
    (cell (w+1) 0 ^^ (cell w 0 || cell w 1)) at h
  exact Bool.xor_right_inj.mp h

/-- A possible change after the same launch prefix defeats all
lookbacks that stay within this recording. -/
theorem EastSplice.openAt {a t u n i M : Nat} (p : EastSplice a t u n)
    (at0 : a ≤ t) (hi : i < n) (mem : M ≤ t+i-a)
    (eq : ∀ j ≤ i, cell (t+j) 0 = cell (u+j) 0)
    (prior : Match t u i) (white : cell (t+i) 0 = false)
    (east : cell (t+i) 1 ≠ cell (u+i) 1) :
    ¬Determined M cell (t+i) := by
  intro force
  have fixed := ((force.mono mem (by omega)).eastFixed orbit_cell).2.2
  obtain ⟨y,hy,cy,pre,post⟩ := p
  let z := fun j => cell (a+j)
  have hz : Orbit z := fun j k => by
    unfold z
    rw [← Nat.add_assoc]
    exact orbit_cell (a+j) k
  have az : EastAgree (t+i-a) cell (t+i) z := by
    constructor
    · intro s hs
      unfold z
      rw [show a+(t+i-a-s)=t+i-s by omega]
    · intro s _ hs _
      unfold z
      rw [show a+(t+i-a-s)=t+i-s by omega]
  have ay : EastAgree (t+i-a) cell (t+i) y := by
    constructor
    · intro s hs
      rw [show t+i-a-s=t+i-s-a by omega]
      exact cy _ (by omega) (by omega)
    · intro s pos hs cw
      have e : (y (t+i-s-a) 0 || y (t+i-s-a) 1) =
          (cell (t+i-s) 0 || cell (t+i-s) 1) := by
        by_cases h : t+i-s < t
        · exact pre _ (by omega) h
        · let j := t+i-s-t
          have hj : j < i := by unfold j; omega
          have c : cell (t+j+1) 0 = cell (u+j+1) 0 := by
            rw [Nat.add_assoc,Nat.add_assoc]
            exact eq _ (by omega)
          rw [show t+i-s=t+j by unfold j; omega]
          exact (post j (by omega)).trans (sameOr _ _ (prior j hj) c).symm
      rw [cy _ (by omega) (by omega),cw,Bool.false_or,Bool.false_or] at e
      rwa [show t+i-a-s=t+i-s-a by omega]
  have e := post i hi
  rw [cy _ (by omega) (by omega),← eq i (by omega),white,Bool.false_or,Bool.false_or,
    fixed y z hy hz ay az] at e
  unfold z at e
  rw [show a+(t+i-a)=t+i by omega] at e
  exact east e

/-- A bilateral exchange of two finite blocks forces a split of labels.
The two histories witnessing the exchange may start at different dates
a,b. They need not be reachable from the seed. -/
theorem exchangeSeparation {N D a b t u : Nat} {F : AlignedReadout D}
    {memory : Nat → Nat} {label : Nat → Bool}
    (hd : 1 ≤ D) (loss : Full.Lossless F)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (late : N ≤ t) (lt : t < u)
    (clock : ∀ j ≤ u, cell (t+j) 0 = cell (u+j) 0)
    (ini : Match t u (D-1))
    (p : EastSplice a t u u) (q : EastSplice b u t u)
    (at0 : a ≤ t) (bu : b ≤ u)
    (fits : ∀ i < u, D-1 ≤ i → memory (t+i) ≤ t+i-a ∧ memory (u+i) ≤ u+i-b) :
    ∃ i < u, D-1 ≤ i ∧ cell (t+i) 0 = false ∧ cell (u+i) 0 = false ∧
      ¬Determined (memory (t+i)) cell (t+i) ∧ ¬Determined (memory (u+i)) cell (u+i) ∧
      label (t+i) ≠ label (u+i) := by
  obtain ⟨i,hi,dep,white,east,west,tri⟩ := witnessPatch t u D lt clock ini
  have vv := (clock i (by omega)).symm.trans white
  have init : Match t u i := fun j hj => tri j 1 (by omega)
  have fc := fits i hi (by omega)
  have v := p.openAt at0 hi fc.1 (fun j _ => clock j (by omega)) init white east
  have w := q.openAt bu hi fc.2 (fun j _ => (clock j (by omega)).symm)
    (fun j hj => (init j hj).symm) vv east.symm
  refine ⟨i,hi,by omega,white,vv,v,w,?_⟩
  have ss : SamePatch i cell (t+i) cell (u+i) := by
    constructor
    · intro s hs d ds
      rw [show t+i-s=t+(i-s) by omega,show u+i-s=u+(i-s) by omega]
      exact tri _ _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact clock _ (by omega)
  rw [keep _ (by omega) white v, keep _ (by omega) vv w]
  exact Full.separate hd loss (by omega) (by omega) (by omega) ss white
    (west 1 (by decide) (by omega))

/-- With exchanges possible at a fixed launch age a, the lookback
can use the entire recording from a. In particular take a = 0 and
memory t = t. No entropy bound or logarithmic clock is required. -/
theorem Full.exchangeAperiodic {D N a : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F)
    (memory : Nat → Nat) (within : ∀ t ≥ N, memory t ≤ t-a)
    (label : Nat → Bool)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (exchange : ∀ S P, 0 < P → ∃ t u, S ≤ t ∧ t < u ∧ P ∣ u-t ∧
      Match t u (D-1) ∧ EastSplice a t u u ∧ EastSplice a u t u)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨t,u,hs,lt,⟨k,hk⟩,ini,p,q⟩ := exchange (T+N+a) P hp
  have step (j : Nat) : u+j=t+j+k*P := by rw [Nat.mul_comm k]; omega
  have clock (j : Nat) (_ : j ≤ u) : cell (t+j) 0 = cell (u+j) 0 := by
    rw [step]
    exact (periodic_mul (f:=fun t => cell t 0) per k _ (by omega)).symm
  obtain ⟨i,_,_,_,_,_,_,bad⟩ := exchangeSeparation hd loss keep
    (by omega) lt clock ini p q (by omega) (by omega)
    (fun i _ _ => ⟨within _ (by omega),within _ (by omega)⟩)
  have e := periodic_mul mask k (t+i) (by omega)
  rw [← step] at e
  exact bad e.symm

end Ruliology.CellularAutomata.Rule30DiagonalReversal
