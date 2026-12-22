module
public import Three

/-!
# A sharp delay for seeing the first eastern defect

The reference wave has phase 2 at site zero on the initial date. Replacing
the eastern half starting at zero by 010001 followed by arbitrary bits
launches a phase-1 defect at site 5 on date 2. Such a defect travels west
one site every three ticks, irrespective of the cells to its east.
Its arrival is exactly the first empty transition at each western site.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

private def ref5 (t : Nat) (i : Int) :=
  decide ((2+2*(t:Int)+i)%5<3)

/-- Attach the six bits 010001 to the wave. The remaining eastern
cells are entirely free. -/
def launch5 (east : Int → Bool) (i : Int) :=
  if i<0 then decide ((2+i)%5<3) else
    if i<6 then decide (i=1 ∨ i=5) else east i

private def Prefix5 (x : History) (t : Nat) (d : Int) :=
  ∀ i, i<d → x t i=ref5 t i

private theorem step5 (t : Nat) (i : Int) :
    rule (ref5 t (i-1)) (ref5 t i) (ref5 t (i+1)) = ref5 (t+1) i := by
  have test (a b c : Bool) : rule a b c=true ↔ ¬(a=true ↔ b=true ∨ c=true) := by
    cases a <;> cases b <;> cases c <;> decide
  rw [Bool.eq_iff_iff,test]
  simp only [ref5,decide_eq_true_eq]
  omega

private theorem safe5 {x : History} {t : Nat} {d : Int} (law : Law x)
    (h : Prefix5 x t d) (b : ref5 t (d-1)=true) :
    Prefix5 x (t+1) d := by
  intro i l
  rw [law,h _ (by omega),h _ l,←step5]
  by_cases e : i+1<d
  · rw [h _ e]
  rw [show i=d-1 by omega,b]
  rfl

private theorem advance5 {x : History} {t : Nat} {d : Int} (law : Law x)
    (h : Prefix5 x t d) (p : (2+2*(t:Int)+d)%5=1) (b : x t d=false) :
    Prefix5 x (t+1) d ∧ Prefix5 x (t+2) d ∧
    Prefix5 x (t+3) (d-1) ∧ x (t+3) (d-1)=false := by
  have u : ref5 t (d-1)=true := by rw [ref5,decide_eq_true_eq];omega
  have v : ref5 (t+1) (d-1)=true := by rw [ref5,decide_eq_true_eq];omega
  have a := safe5 law h u
  have c := safe5 law a v
  refine ⟨a,c,?_,?_⟩
  · intro i l
    rw [law,c _ (by omega),c _ (by omega),c _ (by omega),step5]
  have z : x (t+2) d=false := by
    rw [law,a _ (by omega),v,law,law,h _ (by omega),u,Int.add_sub_cancel,b]
    cases x t (d+1) <;> rfl
  rw [law,c _ (by omega),c _ (by omega),Int.sub_add_cancel,z,
    show ref5 (t+2) (d-1-1)=false by rw [ref5,decide_eq_false_iff_not];omega,
    show ref5 (t+2) (d-1)=false by rw [ref5,decide_eq_false_iff_not];omega]
  rfl

private theorem day0 (e : Int → Bool) : Prefix5 (evol (launch5 e)) 0 0 := by
  intro i l
  simp [evol,launch5,l,ref5]

private theorem day1 (e : Int → Bool) : Prefix5 (evol (launch5 e)) 1 3 := by
  intro i l
  by_cases a : i<0
  · exact safe5 (law_evol _) (day0 e) (by decide) _ a
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with w|w|w <;> subst i <;> rfl

private theorem day2 (e : Int → Bool) : Prefix5 (evol (launch5 e)) 2 5 := by
  intro i l
  by_cases a : i<3
  · exact safe5 (law_evol _) (day1 e) (by decide) _ a
  have : i=3 ∨ i=4 := by omega
  rcases this with w|w <;> subst i <;> rfl

private theorem travel5 (e : Int → Bool) (k : Nat) :
    Prefix5 (evol (launch5 e)) (2+3*k) (5-k) ∧ evol (launch5 e) (2+3*k) (5-k)=false := by
  induction k with
  | zero => exact ⟨day2 e,rfl⟩
  | succ k ih =>
    rw [show 2+3*(k+1)=2+3*k+3 by omega,show 5-↑(k+1:Nat)=(5-(k:Int))-1 by omega]
    exact (advance5 (law_evol _) ih.1 (by omega) ih.2).2.2

private theorem before5 (e : Int → Bool) (k : Nat) (i : Int) (l : i<0) (a : (k:Int)<17-3*i) :
    evol (launch5 e) k i = ref5 k i := by
  by_cases b : k<2
  · have : k=0 ∨ k=1 := by omega
    rcases this with w|w
    · subst k;exact day0 e _ l
    · subst k;exact day1 e _ (by omega)
  let n := (k-2)/3
  have near : 2+3*n≤k ∧ k≤2+3*n+2 := by unfold n;omega
  obtain ⟨h,z⟩ := travel5 e n
  have h' := advance5 (law_evol _) h (by omega) z
  have : k=2+3*n ∨ k=2+3*n+1 ∨ k=2+3*n+2 := by omega
  rcases this with w|w|w
  · rw [w];exact h _ (by omega)
  · rw [w];exact h'.1 _ (by omega)
  · rw [w];exact h'.2.1 _ (by omega)

/-- A single initial row realizes every delay simultaneously. For each
distance m to the west, site −m first disagrees with the wave at 3m+17. -/
theorem all_delays_sharp (e : Int → Bool) :
    let x := launch5 e
    x 0=false ∧
      ∀ m : Nat, 1≤m →
        (∀ t : Nat, t<3*m+17 → evol x t (-(m:Int))=decide ((2+2*(t:Int)-m)%5<3)) ∧
        evol x (3*m+17) (-(m:Int)) ≠ decide ((2+2*↑(3*m+17:Nat)-(m:Int))%5<3) := by
  refine ⟨rfl,fun m hm => ⟨fun t l => ?_,?_⟩⟩
  · rw [before5 e _ _ (by omega) (by omega),ref5,Int.sub_eq_add_neg]
  rw [show 3*m+17=2+3*(m+5) by omega,show -(m:Int)=5-↑(m+5:Nat) by omega,
    (travel5 e (m+5)).2,decide_eq_true (by omega)]
  decide

/-- The first wrong bit at −m is also its first empty transition.
The cells beyond the six-bit launch word never affect this deadline. -/
theorem first_empty5 (e : Int → Bool) (m : Nat) (hm : 1≤m) :
    let c := fun t => evol (launch5 e) t (-(m:Int))
    (∀ t : Nat, t<3*m+16 → c t=true ∨ c (t+1)=true) ∧
      c (3*m+16)=false ∧ c (3*m+17)=false := by
  have a := (all_delays_sharp e).2 m hm
  dsimp only
  refine ⟨fun t l => ?_,?_,?_⟩
  · rw [a.1 t (by omega),a.1 (t+1) (by omega),decide_eq_true_eq,decide_eq_true_eq]
    omega
  · rw [a.1 (3*m+16) (by omega),decide_eq_false_iff_not]
    omega
  have v := a.2
  rw [decide_eq_true (by omega)] at v
  exact Bool.eq_false_iff.mpr v

private theorem shifted5 (e : Int → Bool) (r : Int) (k : Nat) (i : Int) :
    evol (fun j => launch5 e (j-r)) k i=evol (launch5 e) k (i-r) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [evol,evol,ih,ih,ih,show i-1-r=i-r-1 by omega,show i+1-r=i-r+1 by omega]

/-- The pair at zero can follow the wave for exactly 3m+17 dates even
when site m+1 was wrong on the first date. -/
theorem pair_delay_sharp (m : Nat) (hm : 1≤m) :
    ∃ (x : Int → Bool) (p : Nat), Pair (evol x) 0 0 (3*m+17) p ∧
      x (m+1) ≠ bit (p+m+1) ∧ evol x (3*m+17) 1 ≠ bit (p+2*(3*m+17)+1) := by
  let e : Int → Bool := fun _ => false
  let r : Int := (m:Int)+1
  let p : Nat := 4*m+1
  refine ⟨fun j => launch5 e (j-r),p,?_,?_,?_⟩
  · intro k hk
    rw [Nat.zero_add,shifted5,shifted5,before5 e _ _ (by unfold r;omega) (by unfold r;omega),
      before5 e _ _ (by unfold r;omega) (by unfold r;omega)]
    simp only [ref5,bit,decide_eq_decide,p,r]
    have eq (a : Int) (b : Nat) (c : Int) (h : a=(b:Int)+5*c) :
        a%5<3 ↔ b%5<3 := by
      rw [h,Int.add_mul_emod_self_left]
      omega
    exact ⟨eq _ _ (-(m:Int)) (by omega),eq _ _ (-(m:Int)) (by omega)⟩
  · dsimp only
    rw [show (m:Int)+1-r=0 by unfold r;omega,show launch5 e 0=false by rfl,
      bit,decide_eq_true (by unfold p;omega)]
    decide
  rw [shifted5,show 3*m+17=2+3*(m+5) by omega,show 1-r=5-↑(m+5:Nat) by unfold r;omega,
    (travel5 e (m+5)).2,bit,decide_eq_true (by unfold p;omega)]
  decide

end Ruliology.CellularAutomata.Rule30EventWords
