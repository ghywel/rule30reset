module
public import Ruliology.CellularAutomata.Rule30FrozenRuler
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
public import Ruliology.CellularAutomata.Rule30CheckerboardLock

/-!
# Sharp western reach of a constant tail

Suppose the rightmost black starts at site 0. If the centre stays white
from T, the initial row agrees with the corresponding checkerboard from
depth 5T+1. WhiteBound refines this to the sharp cutoff at every onset.
For black the existing 4T is exact at any positive onset, with this rightmost
black possible precisely for T ≥ 2 among positive onsets.

Credits. Rule30AlternatingPreimageSync gives the latch, profile and rewind.
Rule30CheckerboardLock supplies the exact backward displacement of the lock.
Rule30FrozenRuler supplies the right-edge code.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ConstantCost
open Rule30Jen Rule30Realization Rule30CheckerboardLock
open Rule30AlternatingPreimageSync Rule30FrozenRuler
open Rule30FiniteRoots (evol_add)

abbrev Row := Int → Bool
def TipAt (x : Row) (i : Int) := x i = true ∧ ∀ j, i < j → x j = false

/-- The white run forces the alternating pattern once the first eastern
black cell is reached. Only one black cell somewhere on that row is needed. -/
theorem white_reach {x : Row} {s b : Nat}
    (run : ∀ t, s≤t → evol x t 0=false)
    (atB : evol x s b=true) (r : Nat) (h : 4*s+b+1≤r) :
    x (-(r:Int)) = alternate false r := by
  have pos : 0<b := by
    by_cases v : b=0
    · subst b;have z := run s (by omega);simp [z] at atB
    omega
  have drv (t : Nat) (_ : t<r+2) : evol (evol x s) t 0=false := by
    rw [evol_add,run _ (by omega)]
  obtain ⟨l,_,east,p⟩ := white_initial_latch _ _ drv
  have early : l < b := by
    apply Classical.byContradiction; intro H
    have q (n t : Nat) (len : n+t≤b) : evol (evol x s) t n = false := by
      induction n using Nat.strongRecOn generalizing t with
      | ind n ih =>
        match n with
        | 0 => exact drv t (by omega)
        | 1 => rw [Int.natCast_one,east t (by omega),decide_eq_false (by omega)]
        | n+2 =>
          have g := ih (n+1) (by omega) (t+1) (by omega)
          rw [evol,show ((n+1:Nat):Int)-1=n by omega,
            show ((n+1:Nat):Int)+1=((n+2:Nat):Int) by omega,
            ih n (by omega) t (by omega),ih (n+1) (by omega) t (by omega)] at g
          simpa [rule] using g
    have z : evol x s b=false := q b 0 (by omega)
    rw [z] at atB; contradiction
  have band (m : Nat) (lo : b+1≤m) (hi : m<r+1) :
      west x (0+s) m = alternate false m := by
    rw [Nat.zero_add]
    exact (p _ (by omega)).trans (profile_after _ _ (by omega))
  exact rewind x 0 s false (b+1) (r+1) band r (by omega) (by omega)

theorem white_tip {x : Row} {s : Nat} (tip : TipAt x 0)
    (run : ∀ t, s≤t → evol x t 0=false)
    (r : Nat) (h : 5*s+1≤r) : x (-(r:Int)) = alternate false r := by
  have e := (edge_evol x 0 tip.1 tip.2 s).1
  rw [Int.zero_add] at e
  exact white_reach run e r (by omega)

private def undo (c : Nat → Bool) : Nat → Bool
  | 0 => c 0
  | 1 => c 1 ^^ c 0
  | k+2 => c (k+2) ^^ (undo c (k+1) || undo c k)

private theorem onto (f : Nat → Bool) (s : Nat) : ∃ g, iter s g = f := by
  induction s generalizing f with
  | zero => exact ⟨f,rfl⟩
  | succ s ih =>
    obtain ⟨g,e⟩ := ih (undo f)
    refine ⟨g,?_⟩
    rw [iter,e]
    funext i
    match i with
    | 0 => rfl
    | 1 => exact xor_xor_cancel _ _
    | i+2 => exact xor_xor_cancel _ _

theorem tip_past {y : Row} {s : Nat} (tip : TipAt y s) :
    ∃ x, TipAt x 0 ∧ evol x s = y := by
  obtain ⟨g,e⟩ := onto (code y s) s
  let x : Row := fun i => if i≤0 then g (-i).toNat else false
  have c : code x 0 = g := by
    funext i
    simp [x,code]
  have tipx : TipAt x 0 := by
    have on := congrFun e 0
    simp only [iter_zero,code,Int.natCast_zero,Int.sub_zero,tip.1] at on
    exact ⟨on,fun j h => by simp [x,show ¬ j≤0 by omega]⟩
  refine ⟨x,tipx,?_⟩
  obtain ⟨_,a,b⟩ := edge_evol x 0 tipx.1 tipx.2 s
  rw [Int.zero_add,c,e] at b
  funext i
  by_cases l : i≤s
  · have v := congrFun b ((s:Int)-i).toNat
    simpa only [code,show (s:Int)-↑((s:Int)-i).toNat=i by omega] using v
  rw [a _ (by omega),tip.2 _ (by omega)]

theorem black_one {x : Row} (tip : TipAt x 0)
    (run : ∀ t, 1≤t → evol x t 0=true) (r : Nat) :
    x (-(r:Int)) = alternate true r := by
  apply black_tail_sync x 0 (r+1) r _ (by omega) (by omega)
  intro t _ _
  cases t with
  | zero => exact tip.1
  | succ n => exact run _ (by omega)

private def load3 (z j : Int) :=
  decide ((j< -11 ∧ j%2=0) ∨ j= -11 ∨ (-7≤j ∧ j≤ -4) ∨
    j= -1 ∨ (1≤j ∧ j≤z) ∨ j=z)
private def load2 (z j : Int) :=
  decide ((j< -7 ∧ j%2=0) ∨ j= -7 ∨ (-3≤j ∧ j≤ -1) ∨
    (j=0 ∧ z= -1) ∨ (j=1 ∧ 0≤z) ∨ (j=2 ∧ z=1))
private def load1 (j : Int) :=
  decide ((j< -3 ∧ j%2=0) ∨ j= -3 ∨ j=1)

private theorem rule_on (a b c : Bool) :
    rule a b c = true ↔ ¬(a=true ↔ b=true ∨ c=true) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem to2 (z j : Int) (a : 0≤z) (b : j≤2) :
    rule (load3 z (j-1)) (load3 z j) (load3 z (j+1)) = load2 z j := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [load3,load2,decide_eq_true_eq]
  omega

private theorem to1 (z j : Int) (a : -1≤z) (b : j≤1) :
    rule (load2 z (j-1)) (load2 z j) (load2 z (j+1)) = load1 j := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [load2,load1,decide_eq_true_eq]
  omega

private theorem to0 (j : Int) (b : j≤0) :
    rule (load1 (j-1)) (load1 j) (load1 (j+1)) = cb (j-1) := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [load1,cb,decide_eq_true_eq]
  omega

private theorem occupied {x : Row} {t : Nat}
    (h : ∀ j, j≤0 → evol x t j=cb (j-1)) (u : Nat) :
    ∀ j, j≤0 → evol x (t+u) j=cb (j-1) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    intro j l
    rw [← Nat.add_assoc,evol,ih _ (by omega),ih _ l]
    by_cases b : j+1≤0
    · rw [ih _ b,show j+1-1=j-1+1 by omega,cb_fixed]
    rw [show j=0 by omega]
    rfl

private def moved (x : Row) : Row := fun i => x (i+1)

private theorem moves (x : Row) (s : Nat) :
    evol (moved x) s = moved (evol x s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext i
    rw [evol,ih]
    simp only [moved,evol,show i+1-1=i-1+1 by omega]

private theorem load3_lock (z : Int) (a : 0≤z) :
    Lock (moved (load3 z)) (-12) := by
  refine ⟨false,rfl,fun i hi => ?_,fun k hk => ?_⟩
  · rw [moved,load3,cb,decide_eq_decide];omega
  have r : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases r with r|r|r|r|r|r|r|r|r|r <;> subst k <;>
    simp [moved,load3,cb,letter] <;> omega

/-- At any onset s ≥ 2 a rightmost initial black at zero still permits
a discrepancy at depth 4s−1. -/
theorem black_tip_exact (s : Nat) (p : 2≤s) :
    ∃ x : Row, TipAt x 0 ∧ (∀ t, s≤t → evol x t 0=true) ∧ evol x (s-1) 0=false ∧
      (∀ r : Nat, 4*s≤r → x (-(r:Int))=alternate true r) ∧
      x (-((4*s-1:Nat):Int)) ≠ alternate true (4*s-1) := by
  have setup : ∃ (x : Row) (z : Int), TipAt x 0 ∧ -1≤z ∧
      (∀ j, j≤2 → evol x (s-2) j=load2 z j) ∧
      x (-((4*s-1:Nat):Int)) ≠ alternate true (4*s-1) := by
    by_cases a : s=2
    · subst s
      refine ⟨load2 (-1),-1,⟨rfl,fun j l => ?_⟩,by decide,fun _ _ => rfl,by decide⟩
      rw [load2,decide_eq_false_iff_not];omega
    let z : Int := ↑(s-3:Nat)
    have pos : 0≤z := by unfold z;omega
    have tip : TipAt (load3 z) ↑(s-3:Nat) := by
      refine ⟨?_,fun j l => ?_⟩
      · rw [load3,decide_eq_true_eq];unfold z;omega
      · rw [load3,decide_eq_false_iff_not];unfold z;omega
    obtain ⟨x,t,h⟩ := tip_past tip
    refine ⟨x,z,t,by omega,fun j l => ?_,?_⟩
    · rw [show s-2=s-3+1 by omega,evol,h,to2 _ _ pos l]
    have lock : Lock (evol (moved x) (s-3)) (-12) := by
      rw [moves,h];exact load3_lock z pos
    have e := (front_exact _ _ _ lock).2
    rw [moved,show -12-4*↑(s-3:Nat)+1 = -((4*s-1:Nat):Int) by omega] at e
    rw [e,cb,alternate,decide_eq_false (by omega),ite_eq_right (by omega)]
    decide
  obtain ⟨x,z,t,a,h,e⟩ := setup
  have u (j : Int) (l : j≤1) : evol x (s-1) j = load1 j := by
    rw [show s-1=s-2+1 by omega,evol,h _ (by omega),h _ (by omega),
      h _ (by omega),to1 _ _ a l]
  have v (j : Int) (l : j≤0) : evol x s j = cb (j-1) := by
    rw [show s=s-1+1 by omega,evol,u _ (by omega),u _ (by omega),
      u _ (by omega),to0 _ l]
  have run (m : Nat) (l : s≤m) : evol x m 0=true := by
    rw [show m=s+(m-s) by omega]
    exact occupied v _ 0 (by decide)
  refine ⟨x,t,run,u _ (by decide),fun r hr => ?_,e⟩
  exact black_tail_sync x s (r+1) r (fun m hm _ => run m hm) hr (by omega)


/-- The unrestricted bound is attained at every positive onset. -/
theorem black_exact (s : Nat) (h : 0<s) :
    ∃ x : Row, (2≤s → TipAt x 0) ∧ (∀ t, s≤t → evol x t 0=true) ∧ evol x (s-1) 0=false ∧
      (∀ r : Nat, 4*s≤r → x (-(r:Int))=alternate true r) ∧
      x (-((4*s-1:Nat):Int)) ≠ alternate true (4*s-1) := by
  by_cases a : 2≤s
  · obtain ⟨x,p,q⟩ := black_tip_exact s a
    exact ⟨x,fun _ => p,q⟩
  have eq : s=1 := by omega
  subst s
  have v (j : Int) (l : j≤0) : evol load1 1 j = cb (j-1) := to0 j l
  have run (t : Nat) (l : 1≤t) : evol load1 t 0=true := by
    rw [show t=1+(t-1) by omega]
    exact occupied v _ 0 (by decide)
  refine ⟨load1,fun p => False.elim (a p),run,rfl,fun r hr => ?_,by decide⟩
  exact black_tail_sync load1 1 (r+1) r (fun m hm _ => run m hm) hr (by omega)

private def dash (m j : Int) : Bool :=
  decide ((j < -m ∧ j % 2 = 1) ∨ j = -m ∨ j = m)

private theorem dash_step (m j : Int) (pos : 1<m) (hi : j≤m-1) :
   rule (dash m (j-1)) (dash m j) (dash m (j+1)) = dash (m-1) j := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [dash,decide_eq_true_eq]
  omega

private theorem quiet {x : Row} {u m : Nat} (pos : 0<m)
    (h : ∀ j : Int, j≤m → evol x u j = dash m j) (v : Nat) :
    evol x (u+v) 0=false := by
  induction v generalizing u m with
  | zero => rw [Nat.add_zero,h _ (by omega),dash,decide_eq_false_iff_not];omega
  | succ v ih =>
    rw [show u+(v+1)=u+1+v by omega]
    by_cases k : m=1
    · subst m
      apply ih (m:=1) (by decide)
      intro j hj
      have id (i : Int) (l : i≤1) : dash 1 i=cb i := by
        rw [dash,cb,decide_eq_decide];omega
      rw [Int.natCast_one] at hj h ⊢
      rw [evol,h _ (by omega),h _ hj,id _ (by omega),id _ hj]
      by_cases b : j<1
      · rw [h _ (by omega),id _ (by omega),cb_fixed]
      rw [show j=1 by omega];rfl
    apply ih (m:=m-1) (by omega)
    intro j hj
    rw [evol,h _ (by omega),h _ (by omega),h _ (by omega),dash_step _ _ (by omega) (by omega),
      show ((m-1:Nat):Int)=m-1 by omega]

/-- d is the largest even number at most s not divisible by 3.
The phase f specifies one of the two locks. -/
private def tag (s d f : Int) :=
  d ≤ s ∧ ((d%6=4 ∧ ((f=0 ∧ s≤d+2) ∨ (f=2 ∧ s=d+3))) ∨
    (d%6=2 ∧ f=2 ∧ s≤d+1))

private def before (s d f j : Int) : Bool :=
  decide ((j< -d-8 ∧ j%2=1) ∨ j= -d-8 ∨ (-d-4 ≤ j ∧ j ≤ -d-2)
    ∨ (-d-1 ≤ j ∧ j ≤ d-2 ∧ (j+d)%3=f) ∨ j=s-2)

private def bridge (s d j : Int) : Bool :=
  decide ((j< -d-4 ∧ j%2=1) ∨ j= -d-4 ∨ (-d ≤ j ∧ j ≤ s-1 ∧ (j≠d-1 ∨ s=d)))

set_option maxHeartbeats 2000000 in
private theorem before_step (s d f j : Int) (a : 2≤d) (b : tag s d f) :
    rule (before s d f (j-1)) (before s d f j) (before s d f (j+1)) = bridge s d j := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [before,bridge,decide_eq_true_eq]
  rw [show j+1+d=j+d+1 by omega,show j-1+d=j+d-1 by omega,
      Int.add_emod (j+d) 1,Int.sub_emod (j+d) 1]
  have q : (j+d)%3=0 ∨ (j+d)%3=1 ∨ (j+d)%3=2 := by omega
  unfold tag at b
  rcases q with q|q|q <;> rw [q] <;> omega

private theorem bridge_step (s d f j : Int) (a : 2≤d) (b : tag s d f) (l : j≤d) :
    rule (bridge s d (j-1)) (bridge s d j) (bridge s d (j+1)) = dash d j := by
  rw [Bool.eq_iff_iff,rule_on]
  simp only [bridge,dash,decide_eq_true_eq]
  unfold tag at b
  omega

private theorem before_lock (s d f : Int) (a : 2≤d) (b : tag s d f) :
    Lock (before s d f) (-d-8) := by
  unfold tag at b
  refine ⟨decide (f=0),by omega,?_,?_⟩
  · intro j l
    rw [before,cb,decide_eq_decide]
    omega
  intro k hk
  have letters : ∀ (v : Bool) (k : Fin 10), letter v k.val =
      decide (k.val = 0 ∨ k.val = 1 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val=6 ∨
        (v=true ∧ 6≤k.val) ∨ k.val=9) := by decide +kernel
  rw [letters _ ⟨k,hk⟩]
  have xm (d e : Bool) : (d ^^ e) = true ↔ ¬(d=true ↔ e=true) := by
    cases d <;> cases e <;> decide
  rw [Bool.eq_iff_iff,xm]
  simp only [before,cb,decide_eq_true_eq]
  omega

theorem white_exact (s d : Nat) (a : d≤s)
    (b : (d%6=2 ∧ s≤d+1) ∨ (d%6=4 ∧ s≤d+3)) :
    ∃ x : Row, TipAt x 0 ∧ (∀ t, s≤t → evol x t 0=false) ∧ evol x (s-1) 0=true ∧
      (∀ r : Nat, 4*s+d+1≤r → x (-(r:Int))=alternate false r) ∧
      x (-((4*s+d:Nat):Int)) ≠ alternate false (4*s+d) := by
  have p : 2≤(d:Int) := by omega
  let f : Int := if d%6=4 ∧ s≤d+2 then 0 else 2
  have q : tag s d f := by unfold tag f; split <;> omega
  have tip : TipAt (before s d f) ↑(s-2:Nat) := by
    refine ⟨?_,fun j l => ?_⟩
    · rw [before,decide_eq_true_eq];omega
    · rw [before,decide_eq_false_iff_not];omega
  obtain ⟨x,t,h⟩ := tip_past tip
  have u : evol x (s-1) = bridge s d := by
    funext j
    rw [show s-1=s-2+1 by omega,evol,h,before_step _ _ _ _ p q]
  have v (j : Int) (l : j≤d) : evol x s j = dash d j := by
    conv => lhs;rw [show s=s-1+1 by omega,evol,u,bridge_step _ _ _ _ p q l]
  have run (m : Nat) (l : s≤m) : evol x m 0=false := by
    rw [show m=s+(m-s) by omega]
    exact quiet (m:=d) (by omega) v _
  have edge : evol x s d = true := by
    rw [v _ (by omega),dash,decide_eq_true_eq]
    exact Or.inr (Or.inr rfl)
  refine ⟨x,t,run,?_,white_reach run edge,?_⟩
  · rw [u,bridge,decide_eq_true_eq];omega
  have lock : Lock (evol x (s-2)) (-↑d-8) := by rw [h];exact before_lock _ _ _ p q
  have e := (front_exact _ _ _ lock).2
  rw [show -(d:Int)-8-4*↑(s-2:Nat)= -((4*s+d:Nat):Int) by omega] at e
  rw [e,cb,alternate,decide_eq_false (by omega),ite_eq_left (by omega)]
  decide


theorem white_one :
    ∃ x : Row, TipAt x 0 ∧ (∀ t, 1≤t → evol x t 0=false) ∧ x 0=true ∧
      (∀ r : Nat, 1≤r → x (-(r:Int))=alternate false r) ∧ x 0 ≠ alternate false 0 := by
  let x : Row := fun i => decide ((i<0 ∧ i%2=1) ∨ i=0)
  have h (j : Int) (l : j≤ ((1:Nat):Int)) : evol x 1 j = dash 1 j := by
    rw [evol,Bool.eq_iff_iff,rule_on]
    simp only [evol,x,dash,decide_eq_true_eq]
    omega
  refine ⟨x,⟨rfl,fun j l => ?_⟩,?_,rfl,?_,by decide⟩
  · unfold x;rw [decide_eq_false_iff_not];omega
  · intro t l
    rw [show t=1+(t-1) by omega]
    exact quiet (m:=1) (by decide) h _
  intro r hr
  unfold x alternate
  split
  · rw [decide_eq_false_iff_not];omega
  · rw [show (!false)=true by rfl,decide_eq_true_eq];omega

end Ruliology.CellularAutomata.Rule30ConstantCost
