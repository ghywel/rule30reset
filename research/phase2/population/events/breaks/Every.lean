module
public import Predict
public import Bounds

/-!
# All four centre-containing masks at any prescribed wait ≥ 2

The first departure occurs at d, at W phase 2, making WCE=000.
The two independent input bits are at -d-1 and 2+u relative to W.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Forecast
open EastClock

def chooseWest (d : Nat) (b : Bool) :=
  if d%5 = 1 ∨ d%5 = 3 then b else !b

private theorem trail {p d : Nat} (ph : (p+2*d)%5=2) (pos : 0<d) (b c : Bool) :
    (run ((p:Int)-d) (!wave ((p:Int)-d),b,c) ((d-1)%10)).2.1 = chooseWest d b := by
  let k := (d-1)%10
  have tab : ∀ i : Fin 10, ∀ b c : Bool,
      let q := (2 - 3*((i.val:Int)+1))%5
      (run q (!wave q,b,c) i.val).2.1 = chooseWest (i.val+1) b := by decide +kernel
  let q := (2 - 3*((k:Int)+1))%5
  have e : ((p:Int)-d)%5 = q%5 := by unfold q k; omega
  have f : wave ((p:Int)-d) = wave q := by simp only [wave,e]
  have g : chooseWest d b = chooseWest (k+1) b := by
    unfold chooseWest
    rw [show d%5=(k+1)%5 by unfold k;omega]
  rw [cong_run e,f,g]
  exact tab ⟨k,by unfold k;omega⟩ b c

private theorem delayed {p d u : Nat} (r : Row) (h : (p+2*d)%5=2)
    (hu : u=(d+3)/3) (pos : 0<d) :
    time r 2 (p+2) u = d+1 := by
  have cases : (3*u=d+1 ∧ ((p:Int)+2+u)%5=1) ∨
               (3*u=d+2 ∧ ((p:Int)+2+u)%5=3) ∨
               (3*u=d+3 ∧ ((p:Int)+2+u)%5=0) := by
    have z : 3*u=d+1 ∨ 3*u=d+2 ∨ 3*u=d+3 := by omega
    rcases z with a|a|a <;> omega
  rcases cases with ⟨_,q⟩|⟨_,q⟩|⟨_,q⟩ <;>
    simp [time,weight,q,clock] <;> split <;> omega

/-- The guard just east of the second control bit agrees with the wave,
and the next bit differs. Everything outside the stated segment is free.
For each d≥1 take p satisfying the displayed congruence, e.g. (2+3*d)%5. -/
theorem any_delay {x : History} (law : Law x) {p d u : Nat} (pos : 0<d)
    (ph : (p+2*d)%5=2) (hu : u=(d+3)/3)
    (same : ∀ i : Int, -(d:Int) < i → i < 2+u → x 0 i = wave (p+i))
    (defect : x 0 (-d) ≠ wave ((p:Int)-d))
    (guard₁ : x 0 (2+u+1) = wave ((p:Int)+2+u+1))
    (guard₂ : x 0 (2+u+2) ≠ wave ((p:Int)+2+u+2)) :
    (∀ t, t < d → triple x t 0 = motif (p+2*t)) ∧
    triple x d 0 = (false,false,false) ∧
    FirstEmpty x 0 0 (d,chooseWest d (x 0 (-d-1)),true,xor (x 0 (2+u)) (wave ((p:Int)+2+u))) := by
  have s : Start x p d := ⟨pos,fun i l h => same i l (by omega),defect⟩
  let e := xor (x 0 (2+u)) (wave ((p:Int)+2+u))
  have avail : ∃ B, Clock x p B ∧ d < B ∧ (B=d+1 ↔ e=true) := by
    by_cases z : x 0 (2+u) = wave ((p:Int)+2+u)
    · have a : Clock x p (time (x 0) 2 (p+2) (u+2)) := by
        apply drive law (by omega)
        · intro i l r
          rw [show (p:Int)+2+(i-2)=p+i by omega]
          by_cases g : i < 2+u
          · exact same i (by omega) g
          have j : i = 2+u ∨ i=2+u+1 := by omega
          rcases j with h|h <;> rw [h]
          · rw [z,show (p:Int)+(2+u)=p+2+u by omega]
          rw [guard₁,show (p:Int)+(2+u+1)=p+2+u+1 by omega]
        rw [show (2:Int)+↑(u+2:Nat)=2+u+2 by omega,show (p:Int)+2+↑(u+2:Nat)=p+2+u+2 by omega]
        exact guard₂
      have h := (clock_bounds (x 0) 2 (p+2) (u+2)).1
      have g : e=false := by unfold e; rw [z]; cases wave ((p:Int)+2+u) <;> rfl
      refine ⟨_,a,by omega,?_⟩
      simp only [g,Bool.false_eq_true,iff_false]
      omega
    have y : e=true := (show ∀ a b : Bool, a ≠ b → xor a b=true by decide) _ _ z
    refine ⟨_,drive (p:=p) law (by omega) ?_ z,?_,?_⟩
    · intro i l r
      rw [show (p:Int)+2+(i-2)=p+i by omega]
      exact same i (by omega) r
    · rw [delayed _ ph hu pos]; omega
    rw [delayed _ ph hu pos,y]
    simp
  obtain ⟨B,b,lt,iff⟩ := avail
  obtain ⟨before,atd⟩ := before_west law s b lt
  refine ⟨before,?_,?_⟩
  · rw [atd]
    simp only [bit,Prod.mk.injEq,Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  have k : (run ((p:Int)-d) (start (x 0) d) ((d-1)%10)).2.1 = chooseWest d (x 0 (-d-1)) := by
    have a := (show ∀ z r : Bool, z ≠ r → z = !r by decide) _ _ defect
    rw [start,a]
    exact trail ph pos _ _
  have last : (!(if d-1+2=B then false else bit (p+2*(d-1+2)+2))) = e := by
    have h : bit (p+2*(d-1+2)+2) = true := by rw [bit,decide_eq_true_eq];omega
    rw [h,show d-1+2=d+1 by omega]
    simp only [eq_comm (a:=d+1) (b:=B),iff]
    cases e <;> decide
  have g : guess (x 0) p d B = (d,chooseWest d (x 0 (-d-1)),true,e) := by
    simp only [guess,finish,show min d B = d by omega, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false (by omega : ¬B≤d),show (p+2*(d-1)+2)%5=2 by omega,
      k,last,show d-1+1=d by omega]
  have f := combined law s b (by omega)
  rwa [g] at f

end Ruliology.CellularAutomata.Rule30EventWords.Forecast
