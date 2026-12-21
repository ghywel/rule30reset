module
public import Ruliology.CellularAutomata.Rule30EdgeNoSpatialPeriod
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public import Three

/-!
# A stronger edge exclusion for nonconstant spatial patterns

Use the finite periodic predecessor theorem of Rule30VacuumGapAncestry
and the left-edge exclusion of Rule30EdgeNoSpatialPeriod. Each inverse
step needs a white marker. A black child supplies both a white and a
black somewhere in its three parents, preserving the two markers.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.MixedGain
open Rule30Jen Rule30VacuumGapAncestry Rule30EdgeNoSpatialPeriod

def Mixed (s : Nat) (l b : Int) :=
  ∀ c : Bool, ∃ i : Int, l ≤ i ∧ i ≤ b ∧ cell s i = c

private theorem back {s : Nat} {l b : Int} (h : Mixed (s+1) l b) :
    Mixed s (l-1) (b+1) := by
  obtain ⟨i,lo,hi,black⟩ := h true
  intro c
  apply Classical.byContradiction
  intro no
  have same (j : Int) (a : l-1 ≤ j) (z : j ≤ b+1) : cell s j = !c := by
    have diff : cell s j ≠ c := fun e => no ⟨j,a,z,e⟩
    cases c <;> cases f : cell s j <;> simp_all
  rw [cell,same _ (by omega) (by omega),same _ (by omega) (by omega),
    same _ (by omega) (by omega)] at black
  cases c <;> cases black

private theorem rewind (s k q : Nat) (l b r : Int)
    (pos : 0 < q) (age : k ≤ s)
    (model : PeriodOn (cell s) l r q)
    (mixed : Mixed s l b)
    (fit : b + k ≤ r - 2*(q*2^k : Nat) + 2*q) :
    PeriodOn (cell (s-k)) (l-k) (r - 2*(q*2^k : Nat) + 2*q) (q*2^k) ∧
      Mixed (s-k) (l-k) (b+k) := by
  induction k with
  | zero => simpa using And.intro model mixed
  | succ k ih =>
    let p := q*2^k
    have hp : 0 < p := Nat.mul_pos pos (Nat.two_pow_pos _)
    have twice : q*2^(k+1) = 2*p := by unfold p; rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
    rw [twice] at fit ⊢
    obtain ⟨per,m⟩ := ih (by omega) (by change b+k ≤ r-2*(p:Int)+2*q;omega)
    obtain ⟨i,lo,hi,w⟩ := m false
    have eq : Rule30Realization.evol (cell (s-(k+1))) 1 = cell (s-k) := by
      funext z
      change cell (s-(k+1)+1) z = cell (s-k) z
      rw [show s-(k+1)+1=s-k by omega]
    rw [←eq] at per w
    have h := period_predecessor_finite _ hp per lo
      (by change i ≤ r-2*(p:Int)+2*q-2*(p:Int);omega) w
    rw [show s-k=s-(k+1)+1 by omega] at m
    have prev := back m
    change PeriodOn _ _ (r-2*(p:Int)+2*q-2*(p:Int)) _ at h
    rw [show l-((k+1:Nat):Int)=l-k-1 by omega,show b+((k+1:Nat):Int)=b+k+1 by omega,
      show r-2*((2*p:Nat):Int)+2*q=r-2*(p:Int)+2*q-2*(p:Int) by omega]
    exact ⟨h,prev⟩

def cap (q k : Nat) := q * 2^k

def depth (q k : Nat) := cap q k / 2 * cap q k + 7 + 2*cap q k + 3*k + q

/-- The observed period need not be least. Both colours occur in
the first period, at depths 2k through 2k+q−1. -/
theorem no_strip (q k s : Nat) (qp : 2 ≤ q) (age : k + cap q k / 2 + 6 ≤ s)
    (both : Mixed s (2*(k:Int)-s) (2*(k:Int)-s+q-1)) :
    ¬ ∀ z, 2*k ≤ z → z+q ≤ depth q k → w s (z+q) = w s z := by
  intro per
  let H := cap q k
  have hp : 2 ≤ H := Nat.le_trans qp (by
    have a := Nat.mul_le_mul_left q (Nat.one_le_two_pow (n:=k))
    simpa [H,cap] using a)
  have obs : PeriodOn (cell s) (2*(k:Int)-s) ((depth q k:Int)-s) q := by
    intro j lo hi
    have a := per (j+s).toNat (by omega) (by omega)
    unfold w at a
    rwa [show (↑((j+s).toNat+q):Int)-s=j+q by omega,
      show (↑(j+s).toNat:Int)-s=j by omega] at a
  have old := (rewind s k q _ _ _ (by omega) (by omega) obs both
    (by unfold depth cap; omega)).1
  apply edge_no_spatial_period_all H (s-k) hp (by unfold H; omega)
  intro i hi
  have a := old ((i:Int)-(s-k:Nat)) (by omega) (by
    change (i:Int)-(s-k:Nat)+H ≤ (depth q k:Int)-s-2*(H:Int)+2*q
    change i + H ≤ H/2*H+7 at hi
    change (i:Int)-(s-k:Nat)+H ≤ (↑(H/2*H+7+2*H+3*k+q):Int)-s-2*(H:Int)+2*q
    omega)
  unfold w
  rw [show ((i+H:Nat):Int)-(s-k:Nat)=(i:Int)-(s-k:Nat)+H by omega]
  exact a

private theorem colours (b : Bool) (q : Nat) (c : Bool) :
    ∃ i : Nat, i < 5 ∧ initialBit b (q+i) = c := by
  have tab : ∀ (b : Bool) (q : Fin 5) (c : Bool), ∃ i : Fin 5, initialBit b (q.val+i.val) = c :=
    by decide
  obtain ⟨i,h⟩ := tab b ⟨q%5,by omega⟩ c
  refine ⟨i.val,i.isLt,?_⟩
  rw [←h]
  change initialBit b (q+i.val) = initialBit b (q%5+i.val)
  simp [initialBit,bit,Nat.mod_add_mod]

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
  have both : Mixed s (2*(k:Int)-s) (2*(k:Int)-s+5-1) := by
    intro c
    obtain ⟨i,hi,col⟩ := colours b (q+4*((s:Int)+j-2*k).toNat) c
    refine ⟨(↑(2*k+i):Int)-s,by omega,by omega,?_⟩
    change w s (2*k+i) = c
    have wide : 2*k+i ≤ depth 5 k := by unfold depth; omega
    rw [patch _ (by omega) wide,←col]
    unfold initialBit bit
    split <;> simp only [decide_eq_decide] <;> omega
  apply no_strip 5 k s (by decide) age both
  intro z lo hi
  rw [patch _ (by omega) hi,patch _ lo (by omega)]
  unfold initialBit bit
  split <;> simp only [decide_eq_decide] <;> omega

/-- The interruption deadline saves two further ticks for each
factor four increase in the leading asymptotic threshold. -/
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

end Ruliology.CellularAutomata.Rule30EventWords.MixedGain
