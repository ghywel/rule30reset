module
public import Sharp
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry

/-! Exact dependence on the settling date for a white centre.
The exceptional residues come from a period-three strip two ticks earlier. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ConstantCost
open Rule30Jen Rule30Realization Rule30CheckerboardLock
open Rule30AlternatingPreimageSync Rule30FrozenRuler Rule30VacuumGapAncestry
open Rule30FiniteRoots (evol_add)

private theorem geometry {x : Row} {n : Nat} (tip : TipAt x 0)
    (run : ∀ t, n+1≤t → evol x t 0=false) (last : evol x n 0=true) (r : Nat) :
    ∃ d : Nat, 1≤d ∧ d≤n+1 ∧ evol x (n+1) d=true ∧
      Uniform (evol x n) (-(d:Int)) (d-2) true ∧
      ∀ m : Nat, m<r+n+12 → evol x (n+1) (-(m:Int)) = whiteProfile (d-1) m := by
  obtain ⟨l,_,E,P⟩ := white_initial_latch (evol x (n+1)) (r+n+12)
    (fun t _ => by rw [evol_add,run _ (by omega)])
  have gap (k : Nat) (h : k<l) := white_pair_run_forces_gap x 0 (n+1) k (by
    intro s hs j a b
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact run _ (by omega)
    rw [←evol_add,E _ (by omega),decide_eq_false (by omega)])
  have ll : l≤n := by
    apply Classical.byContradiction;intro h
    have e := (edge_evol x 0 tip.1 tip.2 (n+1)).1
    rw [gap n (by omega) _ (by omega) (by omega)] at e
    contradiction
  have g : Uniform (evol x (n+1)) (-(l:Int)) l false := by
    intro j a b
    by_cases q : j≤0
    · rw [show j= -↑(-j).toNat by omega,P _ (by omega),profile_before _ _ (by omega)]
    exact gap (l-1) (by omega) _ (by omega) (by omega)
  have first : evol x (n+1) ↑(l+1:Nat)=true := by
    apply Classical.byContradiction;intro h
    have empty (a i : Nat) (hi : a+i≤l+1) : evol x (n+1+a) i = false := by
      induction a generalizing i with
      | zero =>
        rw [Nat.add_zero]
        by_cases b : i=l+1
        · subst i; exact Bool.eq_false_iff.mpr h
        exact g _ (by omega) (by omega)
      | succ a ih =>
        cases i with
        | zero => exact run _ (by omega)
        | succ i =>
          rw [←Nat.add_assoc,evol,show ↑(i+1:Nat)-(1:Int)=i by omega,
            show ↑(i+1:Nat)+(1:Int)=↑(i+2:Nat) by omega,ih _ (by omega),
            ih _ (by omega),ih _ (by omega)]
          rfl
    have q := empty l 1 (by omega)
    rw [Int.natCast_one,←evol_add,E _ (by omega),decide_eq_true (by omega)] at q
    contradiction
  refine ⟨l+1,by omega,by omega,first,?_,P⟩
  have p := white_predecessor (evol x n) (-(l:Int)) l (by omega) (by rw [evol_add];exact g)
  split at p
  · exact fun j a b => p j (by omega) (by omega)
  have q := p 0 (by omega) (by omega)
  rw [last] at q
  contradiction

private def source (b : Bool) (i : Nat) := if i=0 then true else alternate b i

private theorem translated (d i : Nat) :
    alternate false (d+i) = alternate (decide (d%2=1)) i := by
  unfold alternate
  by_cases a : d%2=1
  · rw [decide_eq_true a];split <;> split <;> first | rfl | omega
  rw [decide_eq_false a];split <;> split <;> first | rfl | omega

private theorem near {x : Row} {n d r : Nat} (pos : 1≤d)
    (strip : Uniform (evol x n) (-(d:Int)) (d-2) true)
    (P : ∀ m : Nat, m≤d+8 → evol x (n+1) (-(m:Int)) = whiteProfile (d-1) m)
    (hr : r≤8) :
    evol x n (-(d:Int)-r) =
      (back (source (decide (d%2=1))) r (true,evol x n (-↑d+1))).1 := by
  have h := back_spec _ _ (-↑d) 8 (source (decide (d%2=1)))
    ((preAll_evol x n).pre _) (by
      intro i hi
      rw [show -(d:Int)-↑i= -↑(d+i:Nat) by omega,P _ (by omega)]
      unfold whiteProfile source
      rw [show d-1+1=d by omega,translated]
      by_cases u : i=0
      · subst i;simp
      rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right u]) r hr
  rw [strip (-↑d) (by omega) (by omega)] at h
  exact (congrArg Prod.fst h).symm

private theorem odd_reach {x : Row} {n d r : Nat} (odd : d%2=1)
    (strip : Uniform (evol x n) (-(d:Int)) (d-2) true)
    (P : ∀ m : Nat, m<r+d+10 → evol x (n+1) (-(m:Int)) = whiteProfile (d-1) m)
    (budget : 4*n+d≤r) : x (-(r:Int)) = alternate false r := by
  have cert : ∀ (i : Fin 5) (q : Bool), (back (source true) i.val (true,q)).1 =
      alternate true i.val := by decide +kernel
  apply rewind x 0 n false d (r+1) _ r (by omega) (by omega)
  intro m lo hi
  rw [Nat.zero_add]
  by_cases a : d+5≤m
  · exact rewind x n 1 false (d+1) (r+1)
      (fun k u h => (P k (by omega)).trans (profile_after _ _ (by omega))) m (by omega) (by omega)
  let i : Fin 5 := ⟨m-d,by omega⟩
  have z : m=d+i.val := by unfold i;simp;omega
  rw [z,west,show -↑(d+i.val:Nat)= -(d:Int)-i.val by omega,near (by omega) strip
    (fun k u => P k (by omega)) (by omega),translated,decide_eq_true odd,cert i]

private theorem anchors {x : Row} {n d : Nat} (tip : TipAt x 0)
    (six : d%6=0) (pos : 1≤d) (a : d≤n+2) (b : n+2≤d+1)
    (first : evol x (n+2) d=true) (strip : Uniform (evol x (n+1)) (-(d:Int)) (d-2) true) :
    evol x n (-(d:Int))=false ∧ evol x n (-↑d+1)=true := by
  have edge (t : Nat) : evol x t t = true := by
    simpa using (edge_evol x 0 tip.1 tip.2 t).1
  have right : evol x n (↑d-2)=true := by
    rcases show n+2=d ∨ n+1=d by omega with h|h
    · rw [show (d:Int)-2=n by omega,edge]
    have u := Rule30CheckerboardLock.rule_left ((preAll_evol x (n+1)) d)
    rw [first,←h,edge] at u
    have v := Rule30CheckerboardLock.rule_left ((preAll_evol x n) (↑d-1))
    rw [show (d:Int)-1-1= ↑d-2 by omega,show (d:Int)-1=n by omega,
      show (n:Int)=↑(n+1:Nat)-1 by omega] at v
    rw [u,show ↑(n+1:Nat)-(1:Int)=n by omega,edge] at v
    exact v
  have per := black_predecessor_period_three (evol x n) (l:= -(d:Int)) (r:=d-2)
    (by rw [evol_add];exact strip)
  have repeats (u : Nat) (l : -(d:Int)+1+3*u≤d-2) :
      evol x n (-↑d+1+3*u)=evol x n (-↑d+1) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show -(d:Int)+1+3*↑(u+1:Nat) = -↑d+1+3*u+↑(3:Nat) by omega,
        per _ (by omega) (by omega),ih (by omega)]
  have eq := repeats (4*(d/6)-1) (by omega)
  rw [show -(d:Int)+1+3*↑(4*(d/6)-1:Nat)=d-2 by omega,right] at eq
  have v := Rule30CheckerboardLock.rule_left ((preAll_evol x n) (-↑d+1))
  rw [strip _ (by omega) (by omega),←eq,show -(d:Int)+1-1= -↑d by omega] at v
  exact ⟨v,eq.symm⟩

private theorem six_reach {x : Row} {n d r : Nat} (tip : TipAt x 0)
    (six : d%6=0) (pos : 1≤d) (a : d≤n+2) (b : n+2≤d+1)
    (first : evol x (n+2) d=true) (strip : Uniform (evol x (n+1)) (-(d:Int)) (d-2) true)
    (P : ∀ m : Nat, m<r+d+10 → evol x (n+2) (-(m:Int)) = whiteProfile (d-1) m)
    (budget : 4*n+d+7≤r) : x (-(r:Int)) = alternate false r := by
  let f := fun q : Bool => fun i : Nat => (back (source false) i (true,q)).1
  have cert : ∀ (i : Fin 9) (q : Bool), 7≤i.val →
      (back (f q) i.val (false,true)).1 = alternate false i.val := by decide +kernel
  obtain ⟨c,e⟩ := anchors tip six pos a b first strip
  have prev := back_spec _ _ (-(d:Int)) 8 (f (evol x (n+1) (-↑d+1))) ((preAll_evol x n).pre _)
    (by
      intro i hi
      rw [near pos strip (fun k u => P k (by omega)) (by omega),decide_eq_false (by omega)])
  rw [c,e] at prev
  apply rewind x 0 n false (d+7) (r+1) _ r (by omega) (by omega)
  intro m lo hi
  rw [Nat.zero_add]
  by_cases h : d+9≤m
  · exact rewind x n 2 false (d+1) (r+1)
      (fun k u h => (P k (by omega)).trans (profile_after _ _ (by omega))) m (by omega) (by omega)
  let i : Fin 9 := ⟨m-d,by omega⟩
  have z : m=d+i.val := by unfold i;simp;omega
  rw [z,west,show -↑(d+i.val:Nat)= -(d:Int)-i.val by omega,
    ←show _ = evol x n (-(d:Int)-i.val) from congrArg Prod.fst (prev i.val (by omega)),
    cert i _ (by omega),translated,decide_eq_false (by omega)]

theorem white_one_upper {x : Row} (tip : TipAt x 0)
    (run : ∀ t, 1≤t → evol x t 0=false) (r : Nat) (h : 1≤r) :
    x (-(r:Int))=alternate false r := by
  obtain ⟨d,p,a,_,strip,P⟩ := geometry (n:=0) tip run tip.1 r
  exact odd_reach (by omega) strip (fun k u => P k (by omega)) (by omega)

/-- Exact western cutoff when the rightmost black starts at zero. -/
theorem white_upper {x : Row} {s g : Nat} (tip : TipAt x 0)
    (run : ∀ t, s≤t → evol x t 0=false)
    (a : g≤s) (b : (g%6=2 ∧ s≤g+1) ∨ (g%6=4 ∧ s≤g+3))
    (r : Nat) (h : 4*s+g+1≤r) : x (-(r:Int))=alternate false r := by
  obtain ⟨n,rfl⟩ : ∃ n, s=n+2 := ⟨s-2,by omega⟩
  cases last : evol x (n+1) 0 with
  | false =>
    apply white_tip (s:=n+1) tip _ r (by omega)
    intro t l
    rcases show t=n+1 ∨ n+2≤t by omega with rfl|u
    · exact last
    exact run _ u
  | true =>
    obtain ⟨d,p,c,e,strip,P⟩ := geometry tip run last r
    by_cases k : d≤g
    · exact white_reach run e r (by omega)
    by_cases q : d%2=1
    · exact odd_reach q strip (fun m u => P m (by omega)) (by omega)
    have v : d%6=0 ∧ n+2≤d+1 ∧ d=g+2 := by omega
    exact six_reach tip v.1 p c v.2.1 e strip (fun m u => P m (by omega)) (by omega)

end Ruliology.CellularAutomata.Rule30ConstantCost
