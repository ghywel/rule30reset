module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Exact first entry can be hidden from any bounded observation

For every proposed positive onset and every sufficiently large specified
least period, changing the initial row far enough west can realize that
first entry while preserving the entire observed half-strip. This
strengthens the constant-tail control in Rule30Realization.seed_perturbation.
The altered row need not have a leftmost black cell.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Counterfeit
open Rule30Realization Rule30Jen

abbrev Trace := Nat → Bool
abbrev Row := Int → Bool

def Clock (c : Trace) (s q : Nat) : Prop :=
  ∀ t, s ≤ t → c t = c (t+q)

def Exact (c : Trace) (T p : Nat) : Prop :=
  Clock c T p ∧ ∀ s q, 0 < q → Clock c s q → T ≤ s ∧ p ∣ q

def Primitive (w : Trace) (p : Nat) : Prop :=
  ∀ q, 0 < q → q < p → ¬ (∀ i, w i = w (i+q))

/-- One free letter suffices. Two cyclic words differing only at position
zero cannot both have a shorter period. -/
theorem oneFree {x y : Trace} {p : Nat} (bad : x 0 ≠ y 0)
    (px : ∀ i, x (i+p) = x i) (agree : ∀ i, 0 < i → i < p → x i = y i)
    (py : ∀ i, y (i+p) = y i) :
    Primitive x p ∨ Primitive y p := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no r hr rp e
  apply no
  intro q hq qp f
  apply bad
  have a : x 0 = x q := by simpa using f 0
  have b : y 0 = y r := by simpa using e 0
  by_cases sum : q+r=p
  · have h := e q
    rw [sum,show p=0+p by omega,py] at h
    exact a.trans ((agree q hq qp).trans h)
  have middle : x (q+r) = y (q+r) := by
    by_cases l : q+r<p
    · exact agree _ (by omega) l
    rw [show q+r=(q+r-p)+p by omega,px,py]
    exact agree _ (by omega) (by omega)
  rw [← Nat.add_comm r q] at middle
  exact a.trans ((agree q hq qp).trans ((e q).trans
    ((congrArg y (Nat.add_comm q r)).trans (middle.symm.trans
      ((f r).symm.trans ((agree r hr rp).trans b.symm))))))

-- The free letter is at residue 0, the prescribed last letter at 1.
private def word (c : Trace) (T p : Nat) (a : Bool) (i : Nat) : Bool :=
  if i%p=0 then a else if i%p=1 then !(c (T-1)) else c (T+(i%p-2))

private theorem lift {w : Trace} {p : Nat} (h : ∀ i, w (i+p)=w i) (i n : Nat) :
    w (i+p*n) = w i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

private theorem divide {w : Trace} {p q : Nat} (hp : 0 < p)
    (h : ∀ i, w (i+p) = w i) (prim : Primitive w p)
    (e : ∀ i, w i = w (i+q)) : p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases z : q%p=0
  · exact z
  apply False.elim
  apply prim (q%p) (by omega) (Nat.mod_lt q hp)
  intro i
  exact (e i).trans (by
    have eq := lift h (i+q%p) (q/p)
    rw [Nat.add_assoc,Nat.mod_add_div] at eq
    exact eq)

private theorem exactTail {c w : Trace} {T p : Nat}
    (ht : 0 < T) (hp : 2 ≤ p) (h : ∀ i, w (i+p) = w i)
    (prim : Primitive w p) (tail : ∀ i, c (T+i) = w (i+2))
    (last : c (T-1) ≠ w 1) : Exact c T p := by
  constructor
  · intro t l
    rw [show t=T+(t-T) by omega,Nat.add_assoc,tail,tail,
      show t-T+p+2=t-T+2+p by omega,h]
  intro s q hq clk
  have eq (i : Nat) : w i = w (i+q) := by
    let k := i+p*(s+2)-2
    have e : k+2 = i+p*(s+2) := by
      unfold k
      rw [Nat.mul_comm p]
      have := Nat.le_mul_of_pos_right (s+2) (show 0<p by omega)
      omega
    have z : s ≤ T+k := by
      have a := Nat.le_mul_of_pos_right (s+2) (show 0<p by omega)
      rw [Nat.mul_comm (s+2)] at a
      omega
    have f := clk (T+k) z
    rw [Nat.add_assoc,tail,tail,show k+q+2=(i+q)+p*(s+2) by omega,e,lift h,lift h] at f
    exact f
  have dv := divide (by omega) h prim eq
  refine ⟨?_,dv⟩
  by_cases z : T ≤ s
  · exact z
  have f := clk (T-1) (by omega)
  rw [show T-1+q=T+(q-1) by omega,tail,show q-1+2=1+q by omega,← eq] at f
  exact False.elim (last f)

/-- Complete a finite trace through N to an infinite trace whose very
first periodic date is T and whose least eventual period is p. -/
theorem complete (c : Trace) {T N p : Nat} (ht : 0<T) (tn : T≤N)
    (size : N-T+3≤p) :
    ∃ z : Trace, (∀ i, i≤N → z i=c i) ∧ Exact z T p := by
  have hp : 2 ≤ p := by omega
  have per (a i) : word c T p a (i+p) = word c T p a i := by
    unfold word
    rw [Nat.add_mod_right]
  have good : ∃ a, Primitive (word c T p a) p := by
    have neq : word c T p false 0 ≠ word c T p true 0 := by simp [word]
    have same : ∀ i, 0<i → i<p → word c T p false i = word c T p true i := by
      intro i l u
      simp [word,Nat.mod_eq_of_lt u,show i ≠ 0 by omega]
    rcases oneFree neq (per false) same (per true) with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  obtain ⟨a,prim⟩ := good
  let z : Trace := fun i => if i<T then c i else word c T p a (i-T+2)
  have init (i) (l : i≤N) : z i=c i := by
    unfold z
    by_cases r : i<T
    · exact ite_eq_left r
    rw [ite_eq_right r,word,Nat.mod_eq_of_lt (show i-T+2<p by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),show T+(i-T+2-2)=i by omega]
  refine ⟨z,init,exactTail ht hp (per a) prim ?_ ?_⟩
  · intro i
    unfold z
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  · rw [init _ (by omega)]
    simp [word,Nat.mod_eq_of_lt (show 1<p by omega)]

private theorem pastCone {x y : Row} {N : Nat}
    (eq : ∀ j : Int, -(N:Int) ≤ j → x j = y j) :
    ∀ n : Nat, ∀ j : Int, (n:Int) ≤ j + N → evol x n j = evol y n j := by
  intro n
  induction n with
  | zero => intro j l; exact eq j (by omega)
  | succ n ih =>
    intro j l
    rw [evol,evol,ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

/-- Preserve the whole observed half-strip, including all of the strict
east and R western cells, at every date from 0 through H. This works
for any original row. -/
theorem imitate (x : Row) {T H R p : Nat} (ht : 0<T) (th : T≤H)
    (size : H+R-T+3≤p) :
    ∃ y : Row, (∀ j : Int, -((H+R:Nat):Int) ≤ j → y j = x j) ∧
      (∀ t : Nat, t≤H → ∀ j : Int, -(R:Int) ≤ j → evol y t j = evol x t j) ∧
      Exact (fun t => evol y t 0) T p := by
  let c : Trace := fun i => evol x i 0
  obtain ⟨z,matchc,f⟩ := complete c ht (by omega) size
  have same : x = conf x c := by
    apply unique
    · exact fun j hj => ((realize x c).1 j hj).symm
    · exact fun i => ((realize x c).2 i).symm
  have eq (j : Int) (l : -((H+R:Nat):Int) ≤ j) : conf x z j = x j := by
    by_cases r : 1≤j
    · exact (realize x z).1 j r
    have a : conf x z j = lc x z (-j).toNat 0 := ite_eq_right r
    have b : conf x c j = lc x c (-j).toNat 0 := ite_eq_right r
    rw [a,show x j = conf x c j from congrFun same j,b]
    exact lc_congr x _ _ (fun i u => matchc i (by omega))
  refine ⟨conf x z,eq,fun t l j u => pastCone eq t j (by omega),?_⟩
  rw [show (fun t => evol (conf x z) t 0) = z from funext (realize x z).2]
  exact f

/-- In particular there is a clock with this exact first entry
indistinguishable from the singleton on the entire observation. -/
theorem singleton {T H R p : Nat} (ht : 0<T) (th : T≤H)
    (size : H+R-T+3≤p) :
    ∃ y : Row, (∀ j : Int, -((H+R:Nat):Int) ≤ j → y j = seed j) ∧
      (∀ t : Nat, t≤H → ∀ j : Int, -(R:Int) ≤ j → evol y t j = cell t j) ∧
      Exact (fun t => evol y t 0) T p := by
  obtain ⟨y,a,b,e⟩ := imitate seed ht th size
  exact ⟨y,a,fun t l j u => (b t l j u).trans (evol_seed _ _),e⟩

/-- A finite initial row can carry the same observation and imitate
the exact clock through any chosen finite date L. -/
theorem truncate {T H R p L : Nat} (ht : 0<T) (th : T≤H)
    (size : H+R-T+3≤p) (hl : H+R≤L) :
    ∃ x y : Row, (∀ j : Int, j < -(L:Int) ∨ 0 < j → x j = false) ∧
      (∀ t : Nat, t≤H → ∀ j : Int, -(R:Int) ≤ j → evol x t j = cell t j) ∧
      (∀ t : Nat, t≤L → evol x t 0 = evol y t 0) ∧
      Exact (fun t => evol y t 0) T p := by
  obtain ⟨y,a,b,e⟩ := singleton ht th size
  let x := fun j : Int => if -(L:Int) ≤ j then y j else false
  have eq (j : Int) (u : -(L:Int) ≤ j) : x j = y j := ite_eq_left u
  refine ⟨x,y,?_,?_,fun t l => pastCone eq t 0 (by omega),e⟩
  · intro j l
    rcases l with h|h
    · exact ite_eq_right (by omega)
    rw [eq j (by omega),a j (by omega)]
    simp [seed,show j ≠ 0 by omega]
  · intro t l j u
    exact (pastCone eq t j (by omega)).trans (b t l j u)

/-- The bound is attained already for T=3, H=4, R=0.
Exact entry to a primitive period three is impossible there. -/
theorem sharp (z : Trace) (obs : ∀ t, t≤4 → z t=cell t 0) :
    ¬ Exact z 3 3 := by
  intro e
  have two : z 2 = false := (obs 2 (by decide)).trans (by decide)
  have three : z 3 = true := (obs 3 (by decide)).trans (by decide)
  have four : z 4 = true := (obs 4 (by decide)).trans (by decide)
  have five : z 5 = true := by
    cases a : z 5 with
    | true => rfl
    | false =>
      have old : Clock z 2 3 := by
        intro t u
        by_cases r : t=2
        · subst t; exact two.trans a.symm
        exact e.1 t (by omega)
      have := (e.2 2 3 (by decide) old).1
      omega
  have fixed (t : Nat) (l : 3≤t) : z t = true := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases r : 6≤t
      · have h := e.1 (t-3) (by omega)
        rw [show t-3+3=t by omega] at h
        exact h.symm.trans (ih (t-3) (by omega) (by omega))
      have u : t=3 ∨ t=4 ∨ t=5 := by omega
      rcases u with rfl|rfl|rfl
      · exact three
      · exact four
      · exact five
  have short : Clock z 3 1 := fun t l => (fixed t l).trans (fixed (t+1) (by omega)).symm
  exact (by decide : ¬ 3 ∣ 1) (e.2 3 1 (by decide) short).2

end Ruliology.CellularAutomata.Rule30Counterfeit
