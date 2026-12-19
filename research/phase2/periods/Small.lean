module
public import Aligned
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton

/-!
# Prescribing the lag of a diagonal reversal

If all but one residue of the western neighbour repeat on a clock of period p,
every chosen positive multiple of p admits complementary diagonals of depth 2p
arbitrarily late. The proof compares a prescribed lag and its double. The
kit's skeletons put every primitive centre word of length 2, 3 or 4 in this
class, including the words with more than one white date.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SmallReversals
open Rule30Jen Rule30Entry

/-- The centre depends only on the clock phase. -/
def Clock (T p : Nat) : Prop :=
  ∀ t u, T ≤ t → T ≤ u → (t-T)%p = (u-T)%p → cell t 0 = cell u 0

/-- At each phase other than r, column −1 is fixed after H. -/
def OneFree (T H p r : Nat) : Prop :=
  ∀ t u, H ≤ t → H ≤ u → (t-T)%p = (u-T)%p → (t-T)%p ≠ r →
    cell t (-1) = cell u (-1)

private theorem samePhase {T p t h : Nat} (ht : T ≤ t) (mult : p ∣ h) :
    (t-T)%p = (t+h-T)%p := by
  obtain ⟨k,rfl⟩ := mult
  rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left]

private theorem phaseGap {a b p : Nat} (lt : a < b) (eq : a%p = b%p) : a+p ≤ b := by
  have ea := Nat.mod_add_div a p
  have eb := Nat.mod_add_div b p
  have div : a/p < b/p := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left p h
    omega
  have z := Nat.mul_le_mul_left p div
  rw [Nat.mul_succ] at z
  omega

private theorem alone {a b T p r : Nat} (ha : T ≤ a) (hb : T ≤ b)
    (lo : a < b+p) (hi : b < a+p) (e : (a-T)%p = r) (f : (b-T)%p = r) : a=b := by
  rcases Nat.lt_trichotomy a b with g|g|g
  · have := phaseGap (show a-T < b-T by omega) (e.trans f.symm)
    omega
  · exact g
  · have := phaseGap (show b-T < a-T by omega) (f.trans e.symm)
    omega

/-- The plus-one reading and all shifted western readings through depth 2p
reverse at lag h. At that endpoint the centre is white and the clock is on
its sole unfrozen phase. All the observations lie at dates at least S. -/
def Reversal (T p r S h : Nat) : Prop :=
  ∃ t, S+(2*p-1) ≤ t ∧ t < 4*S+2*p+7*h ∧ (t-T)%p = r ∧
    cell t 0 = false ∧ aligned (2*p) (t+h) = (fun j => !aligned (2*p) t j) ∧
    ∀ F : AlignedReadout (2*p), SelfDual F → alignedMask F t ≠ alignedMask F (t+h)

/-- At the prescribed lag h, some matched bit occurs at the exceptional phase.
Otherwise a comparison at twice the lag could not separate the two dates. -/
private theorem matched {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S) (pos : 0 < h) (mult : p ∣ h) :
    ∃ v, S+p-1 ≤ v ∧ v < 2*(S+p-1)+3*h ∧ (v-T)%p = r ∧
      cell v (-1) = cell (v+h) (-1) := by
  let a := S+p-1
  have mm : p ∣ h+h := Nat.dvd_add mult mult
  obtain ⟨i,hi,_,_,_,eq⟩ := delayedWitness a (a+(h+h)) 1 (by omega) (fun j _ => by
    rw [show a+(h+h)+j = a+j+(h+h) by omega]
    have ht : T ≤ a+j := by unfold a; omega
    exact clock _ _ ht (by omega) (samePhase ht mm)) (by intro j hj; omega)
  have e := eq 1 (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.sub_zero,Int.ofNat_one] at e
  rw [show a+(h+h)+i = a+i+(h+h) by omega] at e
  have late : H ≤ a+i := by unfold a; omega
  have active : (a+i-T)%p = r := by
    apply Classical.byContradiction
    intro bad
    exact e (free _ _ late (by omega) (samePhase (by omega) mm) bad)
  by_cases good : cell (a+i) (-1) = cell (a+i+h) (-1)
  · exact ⟨a+i, by unfold a; omega, by change a+i < 2*a+3*h; omega, active, good⟩
  refine ⟨a+i+h,by unfold a; omega,by change a+i+h < 2*a+3*h; omega,
    (samePhase (T:=T) (t:=a+i) (by omega) mult).symm.trans active,?_⟩
  rw [Nat.add_assoc (a+i) h h]
  exact (by decide : ∀ x y z : Bool, x ≠ z → x ≠ y → y=z) _ _ _ e good

/-- Stronger than choosing a short multiple by counting initial histories.
The lag can be fixed before any colours are seen. -/
theorem prescribed {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S)
    (pos : 0 < h) (mult : p ∣ h) : Reversal T p r S h := by
  obtain ⟨v,lo,hi,active,e⟩ := matched hp clock free hT hS pos mult
  let a := v-(p-1)
  have late : S ≤ a := by unfold a; omega
  have initial (j : Nat) (hj : j < 2*p-1) : cell (a+j) (-1) = cell (a+h+j) (-1) := by
    rw [show a+h+j = a+j+h by omega]
    by_cases rj : (a+j-T)%p = r
    · have av := alone (show T ≤ a+j by omega) (show T ≤ v by omega)
        (by unfold a; omega) (by unfold a; omega) rj active
      rwa [av]
    exact free _ _ (by omega) (by omega) (samePhase (by omega) mult) rj
  obtain ⟨i,hi',d,w,f,g⟩ := alignedWitness a (a+h) (2*p) (by omega) (fun j _ => by
    rw [show a+h+j = a+j+h by omega]
    exact clock _ _ (by omega) (by omega) (samePhase (by omega) mult)) initial
  rw [show a+h+i = a+i+h by omega] at f g
  refine ⟨a+i,by omega,by unfold a at *; omega,?_,w,f,g⟩
  apply Classical.byContradiction
  intro other
  have q := free (a+i) (a+i+h) (by omega) (by omega) (samePhase (by omega) mult) other
  have opposite := congrFun f (⟨1,by omega⟩ : Fin (2*p+1))
  change cell (a+i+h) (-1) = !cell (a+i) (-1) at opposite
  rw [← q] at opposite
  exact (by decide : ∀ b : Bool, b ≠ !b) _ opposite

/-- One white per period, any length, including rotations. This covers
01, 011, 0111 and longer clocks with a single white date. -/
theorem oneWhite {T p r : Nat} (hp : 0 < p)
    (h : ∀ t, T ≤ t → cell t 0 = decide ((t-T)%p ≠ r)) :
    ∀ S ≥ T, ∀ lag > 0, p ∣ lag → Reversal T p r S lag := by
  have cl : Clock T p := by
    intro t u a b e
    rw [h t a,h u b,e]
  have free : OneFree T T p r := by
    intro t u a b e f
    have g : (t+1-T)%p = (u+1-T)%p := by
      rw [show t+1-T=t-T+1 by omega,show u+1-T=u-T+1 by omega]
      exact Nat.add_mod_eq_add_mod_right 1 e
    change cell t (0-1) = cell u (0-1)
    rw [cell_left _ 0,cell_left _ 0,cl _ _ (by omega) (by omega) g, ← cl t u a b e,
      h t a,decide_eq_true f,Bool.true_or,Bool.true_or]
  exact fun _ b _ c d => prescribed hp cl free (Nat.le_refl T) b c d

/-- All least-period-three and least-period-four cases with a single
white are covered above. These are the other primitive words. -/
theorem three001 {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w001 (t-T)) :
    ∃ H ≥ T, ∀ S ≥ H, ∀ lag > 0, 3 ∣ lag → Reversal T 3 1 S lag := by
  have cl : Clock T 3 := by
    intro t u a b e
    rw [h t a,h u b]
    unfold Rule30EtherThree.wordAt3
    rw [e]
  obtain ⟨H,late,g⟩ := Rule30EtherThree.col_m1_001_skeleton T h
  have free : OneFree T H 3 1 := by
    intro t u a b e f
    rcases (show (t-T)%3 = 0 ∨ (t-T)%3 = 2 by omega) with z|z
    · exact ((g t a).1 z).trans ((g u b).1 (e.symm.trans z)).symm
    · exact ((g t a).2.2 z).trans ((g u b).2.2 (e.symm.trans z)).symm
  exact ⟨H,late,fun _ b _ c d => prescribed (by decide) cl free late b c d⟩

theorem four0001 {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = decide ((t-T)%4 = 3)) :
    ∃ H ≥ T, ∀ S ≥ H, ∀ lag > 0, 4 ∣ lag → Reversal T 4 1 S lag := by
  have cl : Clock T 4 := by
    intro t u a b e
    rw [h t a,h u b,e]
  obtain ⟨H,late,g⟩ := Rule30PeriodFourSkeleton.skeleton_0001_explicit T h
  have free : OneFree T H 4 1 := by
    intro t u a b e f
    rcases (show (t-T)%4 = 0 ∨ (t-T)%4 = 2 ∨ (t-T)%4 = 3 by omega) with z|z|z
    · exact ((g t a).1 z).2.2.trans ((g u b).1 (e.symm.trans z)).2.2.symm
    · exact ((g t a).2.2.1 z).2.trans ((g u b).2.2.1 (e.symm.trans z)).2.symm
    · exact ((g t a).2.2.2 z).2.2.trans ((g u b).2.2.2 (e.symm.trans z)).2.2.symm
  exact ⟨H,late,fun _ b _ c d => prescribed (by decide) cl free late b c d⟩

theorem four0011 {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = decide (2 ≤ (t-T)%4)) :
    ∃ H ≥ T, ∀ S ≥ H, ∀ lag > 0, 4 ∣ lag → Reversal T 4 0 S lag := by
  have cl : Clock T 4 := by
    intro t u a b e
    rw [h t a,h u b,e]
  obtain ⟨H,late,g⟩ := Rule30PeriodFourSkeleton.skeleton_0011_explicit T h
  have free : OneFree T H 4 0 := by
    intro t u a b e f
    rcases (show (t-T)%4 = 1 ∨ (t-T)%4 = 2 ∨ (t-T)%4 = 3 by omega) with z|z|z
    · exact ((g t a).2.1 z).2.trans ((g u b).2.1 (e.symm.trans z)).2.symm
    · exact ((g t a).2.2.1 z).2.trans ((g u b).2.2.1 (e.symm.trans z)).2.symm
    · exact ((g t a).2.2.2 z).2.trans ((g u b).2.2.2 (e.symm.trans z)).2.symm
  exact ⟨H,late,fun _ b _ c d => prescribed (by decide) cl free late b c d⟩

end Ruliology.CellularAutomata.Rule30SmallReversals
