module
public import Ruliology.CellularAutomata.Rule30EdgeNoSpatialPeriod
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Three

/-!
# Spatial periodicity near the single seed's left edge

In moving coordinates the k-step map at i+2k is permutive in i.
A repeated 2k-bit window in the earlier row thus pulls a periodic
output interval all the way back to depth zero. The edge theorem
then excludes the resulting period, which may be a multiple of
the observed period.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.LogGain
open Rule30Jen Rule30LeftUnbounded Rule30EdgeNoSpatialPeriod

private theorem step (t i : Nat) :
    w (t+1) (i+2) = xor (w t i) (w t (i+1) || w t (i+2)) := by
  rw [w_succ _ _ (by omega)]
  simp

/-- If the later bits agree, the bit entering from the left decides
the output, even when the compared windows overlap. -/
private theorem travels (k t i D : Nat)
    (bad : w t (i+D) ≠ w t i)
    (rest : ∀ z, i < z → z ≤ i+2*k → w t (z+D) = w t z) :
    w (t+k) (i+2*k+D) ≠ w (t+k) (i+2*k) := by
  induction k generalizing t i with
  | zero => simpa using bad
  | succ k ih =>
    rw [show t+(k+1)=t+1+k by omega,show i+2*(k+1)=i+2+2*k by omega]
    apply ih
    · rw [show i+2+D=i+D+2 by omega,step,step,
        show i+D+1=i+1+D by omega,show i+D+2=i+2+D by omega,
        rest (i+1) (by omega) (by omega),rest (i+2) (by omega) (by omega)]
      exact (show ∀ a b c : Bool, a ≠ b → xor a c ≠ xor b c by decide) _ _ _ bad
    · intro z lo hi
      rw [w_succ _ _ (by omega),w_succ _ _ (by omega),
        show z+D-2=z-2+D by omega,show z+D-1=z-1+D by omega,
        rest _ (by omega) (by omega),rest _ (by omega) (by omega),
        rest _ (by omega) (by omega)]

private theorem pull (k t d D : Nat)
    (gate : ∀ z, d ≤ z → z < d+2*k → w t (z+D) = w t z)
    (out : ∀ z, 2*k ≤ z → z < d+2*k → w (t+k) (z+D) = w (t+k) z)
    (i : Nat) (lt : i < d) : w t (i+D) = w t i := by
  generalize eq : d-i = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    apply Classical.byContradiction
    intro bad
    apply travels k t i D bad _ (out _ (by omega) (by omega))
    intro z lo hi
    by_cases e : z < d
    · exact ih (d-z) (by omega) z e rfl
    exact gate z (by omega) (by omega)

private theorem copies (t q k L : Nat)
    (per : ∀ z, 2*k ≤ z → z+q ≤ L → w t (z+q) = w t z)
    (i n : Nat) (lo : 2*k ≤ i) (hi : i+q*n ≤ L) :
    w t (i+q*n) = w t i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at hi ⊢
    rw [per _ (by omega) hi,ih (by omega)]

/-- Maximum possible induced period on the row k ticks earlier. -/
def cap (q k : Nat) := q * 2^(2*k)

/-- Last depth needed for the obstruction. -/
def depth (q k : Nat) := cap q k / 2 * cap q k + 7 + cap q k + 2*k

/-- No spatial period q from depth 2k through the stated finite depth.
No restriction on the temporal behaviour of the proposed pattern. -/
theorem no_strip (q k s : Nat) (qp : 2 ≤ q) (age : k + cap q k / 2 + 6 ≤ s) :
    ¬ ∀ z, 2*k ≤ z → z+q ≤ depth q k → w s (z+q) = w s z := by
  intro per
  let M := 2^(2*k)
  let H := cap q k
  let B := H/2*H+7
  let t := s-k
  let x := fun n i => w t (B+q*n+i)
  let key := fun n => code (x n) (2*k)
  obtain ⟨a,b,lt,top,eq⟩ : ∃ a b : Nat, a<b ∧ b≤M ∧ key a=key b := by
    apply Classical.byContradiction
    intro no
    have inj (i j : Nat) (hi : i < M+1) (hj : j < M+1) (e : key i=key j) : i=j := by
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact False.elim (no ⟨i,j,h,by omega,e⟩)
      · exact h
      · exact False.elim (no ⟨j,i,h,by omega,e.symm⟩)
    have bound := pigeonhole M (M+1) key (fun _ _ => code_lt _ _) inj
    omega
  let d := B+q*a
  let D := q*(b-a)
  have hD : 2 ≤ D := by
    have := Nat.mul_le_mul_left q (show 1 ≤ b-a by omega)
    unfold D; omega
  have dp : d+D = B+q*b := by
    unfold d D
    rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  have hb : q*b ≤ H := Nat.mul_le_mul_left q top
  have hd : D ≤ H := Nat.mul_le_mul_left q (by omega : b-a ≤ M)
  have hn : D/2*D+7 ≤ B :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_le_div_right hd) hd) 7
  have hT : t+k=s := by unfold t; omega
  have gate (z : Nat) (lo : d ≤ z) (hi : z < d+2*k) : w t (z+D) = w t z := by
    have e := (code_inj (x a) (x b) (2*k) eq (z-d) (by omega)).symm
    unfold x at e
    rwa [show B+q*b+(z-d)=z+D by omega,show B+q*a+(z-d)=z by unfold d;omega] at e
  have out (z : Nat) (lo : 2*k ≤ z) (hi : z < d+2*k) :
      w (t+k) (z+D) = w (t+k) z := by
    rw [hT]
    apply copies s q k _ per z (b-a) lo
    change z+D ≤ B+H+2*k
    omega
  apply edge_no_spatial_period_all D t hD (by unfold H at hd; omega)
  intro i small
  exact pull k t d D gate out i (by unfold d; omega)

/-- The five-periodic launch patch cannot reach depth 2k. -/
theorem band_bound (k : Nat) {s N : Nat} {j : Int}
    (age : k + cap 5 k / 2 + 6 ≤ s) (far : (depth 5 k : Int) ≤ s+j)
    (h : Band cell s j N) : (N : Int)+2*k ≤ s+j+1 := by
  apply Classical.byContradiction
  intro long
  have len : 3 ≤ N := by unfold depth at far; omega
  let A := triple cell s j
  let b := (A == (false,true,false))
  let q := phase A
  have patch (i : Nat) (lo : 2*k ≤ i) (hi : i ≤ depth 5 k) :
      w s i = initialBit b (q+4*((s:Int)+j-i).toNat) := by
    let m := ((s:Int)+j-i).toNat
    have e : (m:Int) = s+j-i := by unfold m; omega
    unfold w
    rw [show (i:Int)-s=j-m by omega]
    exact congrArg Prod.fst (start_row law_seed h len m (by omega))
  apply no_strip 5 k s (by decide) age
  intro z lo hi
  rw [patch _ (by omega) hi,patch _ lo (by omega)]
  unfold initialBit bit
  split <;> simp only [decide_eq_decide] <;> omega

/-- The fixed-band interruption deadline saves two further ticks
for each factor sixteen increase in the leading asymptotic threshold. -/
theorem centre (k a : Nat) (ha : depth 5 k + 2 ≤ a) :
    ∃ t, a ≤ t ∧ t ≤ 2*a-(2*k+1) ∧
      active (triple cell (t-1) (-1)) (triple cell t (-1)) = false := by
  apply Classical.byContradiction
  intro no
  have h : Band cell (a-1) (-1) (a-2*k) := by
    intro n hn
    cases e : active (triple cell (a-1+n) (-1)) (triple cell (a-1+n+1) (-1)) with
    | true => rfl
    | false => exact False.elim (no ⟨a-1+n+1,by omega,by omega,e⟩)
  have := band_bound k (by unfold depth at ha; omega) (by omega) h
  omega

end Ruliology.CellularAutomata.Rule30EventWords.LogGain
