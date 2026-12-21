module
public import Predict
public import Bounds

/-!
# Two independently selectable companions to a centre interruption

Distances in this file use W = 0, C = 1, E = 2. The two controlling
bits are immediately outside the specified interval. Nothing beyond
them matters. Finite support is used only to terminate an east scan.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Forecast
open EastClock

private theorem eastern {x : History} (law : Law x) (n u : Nat) (bd : Bounded (x 0) n)
    (early : ∀ i : Int, 2 ≤ i → i < 2+u → x 0 i = wave (2+i)) (hu : 0 < u) :
    ∃ v : Nat, u ≤ v ∧ Clock x 2 (time (x 0) 2 4 v) ∧
      (v = u ↔ x 0 (2+u) ≠ wave (4+u)) := by
  have h : ∃ i, i ≤ n+2 ∧ east (x 0) 2 i = true := by
    have go (i : Nat) (lo : n ≤ i) (hi : i ≤ n+2) (z : ((2:Int)+3+i)%5<3) :
        ∃ i, i ≤ n+2 ∧ east (x 0) 2 i = true :=
      ⟨i,hi,by simp [east,bd (3+↑i) (by omega),wave]; omega⟩
    by_cases a : ((2:Int)+3+n)%5<3
    · exact go n (by omega) (by omega) a
    by_cases b : ((2:Int)+3+(n+1))%5<3
    · exact go (n+1) (by omega) (by omega) (by omega)
    exact go (n+2) (by omega) (by omega) (by omega)
  let r := firstMiss (east (x 0) 2) (n+2)
  let v := r+1
  obtain ⟨m,a⟩ := found h
  simp only [east,bne_iff_ne,bne_eq_false_iff_eq] at m a
  have before (i : Int) (lo : 2 ≤ i) (hi : i < 2+v) : x 0 i = wave (2+i) := by
    by_cases z : i = 2
    · exact early i lo (by omega)
    have y := a (i-3).toNat (by unfold v r at hi;omega)
    rw [show (3:Int)+↑(i-3).toNat=i by omega,show ((↑(2:Nat)):Int)+3+↑(i-3).toNat=2+i by omega] at y
    exact y
  have g : x 0 (2+v) ≠ wave (4+v) := by
    rw [show (2:Int)+v=3+r by unfold v;omega,show (4:Int)+v=2+3+↑r by unfold v;omega]
    exact m
  have lo : u ≤ v := by
    apply Classical.byContradiction
    intro bad
    apply g
    simpa only [show (2:Int)+(2+v)=4+v by omega] using early (2+v) (by omega) (by omega)
  refine ⟨v,lo,drive (p:=2) law (by omega) ?_ g,?_⟩
  · intro i l z
    rw [show ((↑(2:Nat)):Int)+2+(i-2)=2+i by omega]
    exact before i l z
  constructor
  · rintro rfl
    exact g
  intro hit
  apply Classical.byContradiction
  intro ne
  apply hit
  simpa only [show (2:Int)+(2+u)=4+u by omega] using before (2+u) (by omega) (by omega)

/-- From the same observed path, switch W and E independently in
the first empty mask. Set the two cells to the *complement* of
the desired W flag and the desired E flag respectively. -/
theorem two_bits {x : History} {n d u : Nat} (law : Law x) (bd : Bounded (x 0) n)
    (k : Nat) (D : d = 15*k+10) (U : u = 5*k+5)
    (same : ∀ i : Int, -(d:Int) < i → i < 2+u → x 0 i = wave (2+i))
    (defect : x 0 (-d) = false) :
    (∀ t, t < d → triple x t 0 = motif (2+2*t)) ∧
    triple x d 0 = (false,false,false) ∧
    FirstEmpty x 0 0 (d,!x 0 (-d-1),true,x 0 (2+u)) := by
  have s : Start x 2 d := by
    refine ⟨by omega,fun i l h => same i l (by omega),?_⟩
    rw [defect, wave,Ne,eq_comm,decide_eq_false_iff_not]
    omega
  obtain ⟨v,lo,b,e⟩ := eastern law n u bd (fun i l h => same i (by omega) h) (by omega)
  let B := time (x 0) 2 4 v
  have a : d < B ∧ (B=d+1 ↔ x 0 (2+u) = true) := by
    by_cases f : v=u
    · have y := e.mp f
      have a : wave (4+u) = false := by simp only [wave,decide_eq_false_iff_not];omega
      rw [a] at y
      have g : x 0 (2+u) = true := (show ∀ b : Bool, b ≠ false → b = true by decide) _ y
      have h : B = d+1 := by
        simp only [B,time,weight,show ((4:Int)+v)%5=4 by omega]
        simp [clock]
        split <;> omega
      simp [h,g]
    · have y := Classical.not_not.mp (mt e.mpr f)
      have a : wave (4+u) = false := by simp only [wave,decide_eq_false_iff_not];omega
      rw [a] at y
      have h : 3*v-4 ≤ B := (clock_bounds _ _ _ _).1
      simp only [y,Bool.false_eq_true,iff_false]
      omega
  obtain ⟨before,atd⟩ := before_west law s b a.1
  refine ⟨before,?_,?_⟩
  · rw [atd]
    simp only [bit,Prod.mk.injEq,Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have combined' := combined law s b (by omega)
  change FirstEmpty x 0 0 (guess (x 0) 2 d B) at combined'
  have kBit : (run (↑(2:Nat)-↑d) (start (x 0) d) ((d-1)%10)).2.1 = !x 0 (-d-1) := by
    rw [start,defect]
    apply near_five <;> omega
  have E : (!(if d-1+2=B then false else bit (2+2*(d-1+2)+2))) = x 0 (2+u) := by
    have h : bit (2+2*(d-1+2)+2) = true := by rw [bit,decide_eq_true_eq];omega
    rw [h,show d-1+2=d+1 by omega]
    simp only [eq_comm (a:=d+1) (b:=B),a.2]
    cases x 0 (2+u) <;> decide
  have computation : guess (x 0) 2 d B = (d,!x 0 (-d-1),true,x 0 (2+u)) := by
    simp only [guess,finish,show min d B = d by omega, Bool.false_eq_true, ↓reduceIte,decide_eq_false (by omega : ¬B≤d),
      show (2+2*(d-1)+2)%5=2 by omega,kBit,E,show d-1+1=d by omega]
  rwa [computation] at combined'

end Ruliology.CellularAutomata.Rule30EventWords.Forecast
