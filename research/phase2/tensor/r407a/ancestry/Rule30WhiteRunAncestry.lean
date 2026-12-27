module
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public import Ruliology.CellularAutomata.Rule30VacuumGapPeriodLocks
public import Rule30BlackAncestorCensus

/-!
# White runs limited by the ancestors of the black row

A long white run in a fixed column of a row with a leftmost black cell needs, just before it, a
black slab that begins close to the left edge. The rows before a wide slab repeat in space, with the
period of some ancestor of the all-black row (`Rule30VacuumGapAncestry`). Once those rows reach the
left edge, its settled collar holds an isolated black cell, so the period stops growing, and a
periodic row cannot contain the white half-line west of the edge.

For every H from 1 to 1,015,809, a white run of length L read from age a ≥ 2H + 219 in a column at
distance m ≥ 398H + 76,037 from the left edge satisfies 5L + 4H ≤ 5m + 16 (`every_column`). At the
centre of the single seed it therefore satisfies L + 812,644 ≤ a from a = 404,368,019 on
(`seed_far`). The input is `Rule30BlackAncestorCensus.black_ancestor_period`.

In general, suppose every ancestor of the black row up to depth H has period at most P. Then a white run of
length L in any column, read from age a at distance m from the left edge, satisfies
5L + 4H ≤ 5m + 16 as soon as m ≥ 2(P+6)(H+P) + 2H + 5 and a ≥ 2H + P + 27 (`every_column_of_cap`,
`seed_of_cap`). No clock is used and the age enters linearly. If the period at depth H never exceeds
H, the margin grows like the square root of m (`root_margin`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteRunAncestry
set_option autoImplicit false

open Rule30Realization (evol)
open Rule30TraceEdge (HasLeftEdge hasLeftEdge_evol)
open Rule30InverseSpatialPeriod (Period)
open Rule30InverseDoublingPause (IsolatedBlack marker_preserves_period)
open Rule30VacuumGapAncestry
open Rule30VacuumGapPeriodLocks (leftFinite_collar_has_isolatedBlack)
open Rule30AlternatingPreimageSync (west alternate rewind whiteProfile white_initial_profile
  profile_before profile_after)

/-- Every ancestor of the all-black row at depths 1 to H repeats in space with a period at most P. -/
def PeriodCap (H P : Nat) : Prop :=
  ∀ z : Int → Bool, ∀ h : Nat, 1 ≤ h → h ≤ H → evol z h = (fun _ => true) →
    ∃ p : Nat, 0 < p ∧ p ≤ P ∧ Period z p

private theorem white_somewhere {y : Int → Bool} {h : Nat} (pos : 1 ≤ h)
    (black : evol y h = (fun _ => true)) : ∃ q, y q = false := by
  apply Classical.byContradiction
  intro no
  have all : ∀ q, evol y 0 q = true := by
    intro q
    cases c : y q
    · exact absurd ⟨q,c⟩ no
    · exact c
  have w := Rule30PeriodicPreimageDepth.black_then_white all h pos 0
  rw [Nat.zero_add,black] at w
  contradiction

/-- A wide black slab cannot begin within 2H cells of the left edge. -/
theorem slab_margin {x : Int → Bool} {lo : Int} (edge : HasLeftEdge x lo) {t H P : Nat} {l r : Int}
    (hH : 1 ≤ H) (hP : 3 ≤ P) (cap : PeriodCap H P) (age : H+P+26 ≤ t)
    (len : l+((2*((P+6)*(H+P)) : Nat):Int) ≤ r) (black : Uniform (evol x t) l r true) :
    2*(H:Int) < l+t-lo := by
  apply Classical.byContradiction
  intro near
  have split : (P+6)*(H+P)=P*(H+P)+6*(H+P) := Nat.add_mul _ _ _
  have inside : lo-(t:Int) ≤ l := by
    apply Classical.byContradiction
    intro out
    have w := (hasLeftEdge_evol edge t).2 l (by omega)
    rw [black l (Int.le_refl _) (by omega)] at w
    contradiction
  have room (h : Nat) (hh : h ≤ H+P) : 2*(P:Int)*(h:Int) ≤ 2*((P*(H+P):Nat):Int) := by
    have := Nat.mul_le_mul_left P hh
    rw [Int.mul_assoc,←Int.natCast_mul]
    omega
  obtain ⟨z0,p,hp0,hpP,per0,black0,same0⟩ := black_slab_ancestry_of_period_cap x t H P l r hP
    (by omega) (by
      have := room H (by omega)
      omega) black cap H hH (Nat.le_refl H)
  have climb (n : Nat) (hn : n ≤ P) : ∃ z : Int → Bool, Period z p ∧
      evol z (H+n) = (fun _ => true) ∧
      ∀ j, l-((H+n:Nat):Int) ≤ j → j ≤ r-2*(P:Int)*((H+n:Nat):Int) → evol x (t-(H+n)) j = z j := by
    induction n with
    | zero => exact ⟨z0,per0,black0,same0⟩
    | succ n ih =>
      obtain ⟨y,per,yBlack,same⟩ := ih (by omega)
      have now := room (H+n) (by omega)
      have next := room (H+(n+1)) (by omega)
      have grow : 2*(P:Int)*((H+(n+1):Nat):Int)=2*(P:Int)*((H+n:Nat):Int)+2*(P:Int) := by
        rw [show ((H+(n+1):Nat):Int)=((H+n:Nat):Int)+1 by omega,Int.mul_add,Int.mul_one]
      generalize 2*(P:Int)*((H+n:Nat):Int)=u at *
      rw [grow] at next ⊢
      have image : evol (evol x (t-(H+(n+1)))) 1 = evol x (t-(H+n)) := by
        funext q
        change evol x (t-(H+(n+1))+1) q = _
        rw [show t-(H+(n+1))+1=t-(H+n) by omega]
      obtain ⟨z,_,zImage,agree⟩ := mixed_template_predecessor (evol x (t-(H+(n+1)))) y
        (l:=l-((H+n:Nat):Int)) (r:=r-u) hp0 (by omega) per (white_somewhere (by omega) yBlack)
        (fun j a b => by rw [image]; exact same j a b)
      obtain ⟨j,j1,j2,m0,m1,m2⟩ :=
        leftFinite_collar_has_isolatedBlack x lo edge.1 edge.2 (t-(H+n)) (by omega)
      have mark : IsolatedBlack (evol z 1) (lo-((t-(H+n):Nat):Int)+(j:Int)) := by
        rw [zImage]
        exact ⟨(same _ (by omega) (by omega)).symm.trans m0,
          (same _ (by omega) (by omega)).symm.trans m1,
          (same _ (by omega) (by omega)).symm.trans m2⟩
      refine ⟨z,marker_preserves_period hp0 (by rw [zImage]; exact per) mark,?_,
        fun j a b => agree j (by omega) (by omega)⟩
      funext q
      rw [show H+(n+1)=1+(H+n) by omega,←Rule30ZeroBoundaryBarriers.evol_restart z 1 (H+n) q,
        zImage,yBlack]
  obtain ⟨z,per,_,same⟩ := climb P (Nat.le_refl P)
  have far := room (H+P) (Nat.le_refl _)
  have e := hasLeftEdge_evol edge (t-(H+P))
  have one := e.1
  have none := e.2 (lo-((t-(H+P):Nat):Int)-(p:Int)) (by omega)
  rw [same _ (by omega) (by omega)] at one none
  have shift := per (lo-((t-(H+P):Nat):Int)-(p:Int))
  rw [Int.sub_add_cancel,one,none] at shift
  contradiction

/-- A wide white interval cannot begin within 2H+2 cells of the left edge. -/
theorem white_margin {x : Int → Bool} {lo : Int} (edge : HasLeftEdge x lo) {t H P : Nat} {l r : Int}
    (hH : 1 ≤ H) (hP : 3 ≤ P) (cap : PeriodCap H P) (age : 2*H+P+27 ≤ t)
    (len : l+((2*((P+6)*(H+P)) : Nat):Int) ≤ r) (inside : lo-(t:Int) ≤ r)
    (white : Uniform (evol x t) l r false) : 2*(H:Int)+2 < l+t-lo := by
  apply Classical.byContradiction
  intro near
  rcases white_or_black_ancestor x (h:=H+1) (by omega : l ≤ r) (by omega) white with w | ⟨d,d1,d2,s⟩
  · have e := (hasLeftEdge_evol edge (t-(H+1))).1
    rw [w _ (by omega) (by omega)] at e
    contradiction
  · have := slab_margin edge (t:=t-d) hH hP cap (by omega) (by omega) s
    omega

/-- White runs in column zero. The distance from the left edge to the column at age a is m. -/
theorem white_run_of_cap {x : Int → Bool} {lo : Int} (edge : HasLeftEdge x lo) {a m L H P : Nat}
    (hH : 1 ≤ H) (hP : 3 ≤ P) (cap : PeriodCap H P) (whereAt : (m:Int)=a-lo)
    (age : 2*H+P+27 ≤ a) (wide : 2*((P+6)*(H+P))+2*H+5 ≤ m)
    (run : ∀ t, t < L → evol x (a+t) 0=false) : 5*L+4*H ≤ 5*m+16 := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨v,hv,profile⟩ := white_initial_profile (evol x a) L (fun t ht => by
    exact (Rule30ZeroBoundaryBarriers.evol_restart x a t 0).trans (run t ht))
  obtain ⟨n,hn⟩ : ∃ n, n=(m+4-L)/2 := ⟨_,rfl⟩
  by_cases stripe : v+2+5*n ≤ m
  · have band : ∀ d : Nat, v+2 ≤ d → d < L → west x (a-n+n) d = alternate false d := by
      intro d h1 h2
      rw [show a-n+n=a by omega]
      exact (profile d h2).trans (profile_after v d (by omega))
    have read := rewind x (a-n) n false (v+2) L band
    have e := hasLeftEdge_evol edge (a-n)
    have one : west x (a-n) ((m-n:Nat):Int)=true := by
      unfold west
      rw [show -((m-n:Nat):Int)=lo-((a-n:Nat):Int) by omega]
      exact e.1
    have none : west x (a-n) ((m-n+2:Nat):Int)=false := e.2 _ (by omega)
    rw [read _ (by omega) (by omega)] at one none
    unfold alternate at one none
    rw [show (m-n+2)%2=(m-n)%2 by omega,one] at none
    contradiction
  · have w : Uniform (evol x a) (-(v:Int)) 0 false := by
      intro j h1 h2
      obtain ⟨d,rfl⟩ : ∃ d : Nat, j=-(d:Int) := ⟨(-j).toNat,by omega⟩
      rw [profile d (by omega)]
      exact profile_before v d (by omega)
    have := white_margin edge hH hP cap age (by omega) (by omega) w
    omega

/-- Every column of every configuration with a leftmost black cell. -/
theorem every_column_of_cap {x : Int → Bool} {lo i : Int} (edge : HasLeftEdge x lo) {a m L H P : Nat}
    (hH : 1 ≤ H) (hP : 3 ≤ P) (cap : PeriodCap H P) (whereAt : (m:Int)=a+i-lo)
    (age : 2*H+P+27 ≤ a) (wide : 2*((P+6)*(H+P))+2*H+5 ≤ m)
    (run : ∀ t, t < L → evol x (a+t) i=false) : 5*L+4*H ≤ 5*m+16 := by
  refine white_run_of_cap (x:=fun q => x (q+i)) (lo:=lo-i) ⟨?_,fun q hq => edge.2 _ (by omega)⟩
    hH hP cap (by omega) age wide (fun t ht => ?_)
  · simpa using edge.1
  · rw [Rule30SuperluminalWaves.evol_shift,Int.zero_add]
    exact run t ht

/-- The centre of the single seed. -/
theorem seed_of_cap {a L H P : Nat} (hH : 1 ≤ H) (hP : 3 ≤ P) (cap : PeriodCap H P)
    (age : 2*((P+6)*(H+P))+2*H+5 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=false) : 5*L+4*H ≤ 5*a+16 := by
  refine every_column_of_cap (x:=Rule30Realization.seed) (lo:=0) (i:=0) (a:=a) (m:=a)
    (Rule30TraceEdge.hasLeftEdge_evol_seed 0) hH hP cap (by omega) ?_ age (fun t ht => ?_)
  · have split : (P+6)*(H+P)=P*(H+P)+6*(H+P) := Nat.add_mul _ _ _
    omega
  · exact (Rule30Realization.evol_seed (a+t) 0).trans (run t ht)

/-- The census gives the period cap 192 to depth 1,015,809. -/
theorem black_cap {H : Nat} (hH : H ≤ 1015809) : PeriodCap H 192 := fun _ _ h1 h2 black =>
  ⟨192,by decide,Nat.le_refl _,Rule30BlackAncestorCensus.black_ancestor_period h1 (by omega) black⟩

/-- Every column of every configuration with a leftmost black cell, with no hypothesis on periods. -/
theorem every_column {x : Int → Bool} {lo i : Int} (edge : HasLeftEdge x lo) {a m L H : Nat}
    (h1 : 1 ≤ H) (h2 : H ≤ 1015809) (whereAt : (m:Int)=a+i-lo) (age : 2*H+219 ≤ a)
    (wide : 398*H+76037 ≤ m) (run : ∀ t, t < L → evol x (a+t) i=false) : 5*L+4*H ≤ 5*m+16 :=
  every_column_of_cap edge h1 (by decide) (black_cap h2) whereAt (by omega) (by omega) run

/-- The centre of the single seed. -/
theorem seed_run {a L H : Nat} (h1 : 1 ≤ H) (h2 : H ≤ 1015809) (age : 398*H+76037 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=false) : 5*L+4*H ≤ 5*a+16 :=
  seed_of_cap h1 (by decide) (black_cap h2) (by omega) run

/-- A white run that starts at age a ≥ 404,368,019 at the centre ends at least 812,644 ticks before
age 2a. -/
theorem seed_far {a L : Nat} (age : 404368019 ≤ a)
    (run : ∀ i, i < L → Rule30Prize.center (a+i)=false) : L+812644 ≤ a := by
  have := seed_run (H:=1015809) (by decide) (Nat.le_refl _) (by omega) run
  omega

/-- If the period at depth H never exceeds H from H₀ on, the margin grows like the square root of
the distance. -/
theorem root_margin {x : Int → Bool} {lo i : Int} (edge : HasLeftEdge x lo) {H₀ : Nat}
    (slow : ∀ H, H₀ ≤ H → PeriodCap H H) {a m L H : Nat} (big : H₀ ≤ H) (hH : 3 ≤ H)
    (whereAt : (m:Int)=a+i-lo) (age : 3*H+27 ≤ a) (wide : 4*(H*H)+26*H+5 ≤ m)
    (run : ∀ t, t < L → evol x (a+t) i=false) : 5*L+4*H ≤ 5*m+16 := by
  refine every_column_of_cap edge (by omega) hH (slow H big) whereAt (by omega) ?_ run
  have : (H+6)*(H+H)=2*(H*H)+12*H := by rw [Nat.add_mul,Nat.mul_add]; omega
  omega

open Rule30AgedLeftDiagonals (Recurrence) in
/-- Beside a clock of period p, a black interval that lasts n+1 periods is already black on its first
n diagonals one period earlier. So its wait is at most two periods more than p times the black run
found in its own past. -/
theorem wait_reads_a_run {b : Nat → Nat → Bool} (law : Recurrence b) {k T p s n : Nat} (hk : 1 ≤ k)
    (hp : 0 < p) (start : Rule30ClockReach.Pair b k T p) (old : T+(n+1)*p ≤ s)
    (slab : ∀ i, k ≤ i → i < k+n → b i s=true) : ∀ i, k ≤ i → i < k+n → b i (s-p)=true := by
  intro i lo hi
  obtain ⟨j,rfl⟩ : ∃ j, i=k+j := ⟨i-k,by omega⟩
  have le := Nat.mul_le_mul_right p (show j+1 ≤ n+1 by omega)
  rw [Nat.succ_mul] at le
  have h := (Rule30ClockReach.cross law hk hp start (U:=s-p) j (by omega)
    (fun q a c => ⟨s,by omega,slab q a (by omega)⟩)).2 (s-p) (Nat.le_refl _)
  rw [show s-p+p=s by omega,slab _ lo hi] at h
  exact h.symm

end Ruliology.CellularAutomata.Rule30WhiteRunAncestry
