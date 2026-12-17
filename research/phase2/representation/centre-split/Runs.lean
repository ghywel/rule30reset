import Boundary

/-!
# How far does one observation of the east determine a centre trace?

Only a finite western interval is assumed equal. If one trace exhibits the
specified runs, every compatible completion has the same run lengths.
-/

namespace SplitForecast

def shift (x : Film) (a : Nat) : Film := fun t => x (a+t)

theorem shift_rule {x : Film} (hx : Rule x) (a : Nat) : Rule (shift x a) := by
  intro t i
  exact hx (a+t) i

def SameWest (x y : Film) (n : Nat) : Prop :=
  ∀ i : Int, -(n:Int) ≤ i → i ≤ 0 → x 0 i = y 0 i

variable {x y : Film} {c : Bool} {r s k D : Nat}

/-- Through a run the eastern contribution is determined by just D.
On a black run even this datum is unnecessary. -/
theorem through_run (hx : Rule x) (hy : Rule y) (xr : Run x c r)
    (ex : East x c r D) (ey : East y c r D) (hd : 0 < D)
    (hw : SameWest x y (r+k)) :
    Run y c r ∧ SameWest (shift x r) (shift y r) k := by
  have same : ∀ t ≤ r, ∀ i : Int, -(↑r+↑k) + ↑t ≤ i → i ≤ 0 → x t i = y t i := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht i hlo hhi
      cases t with
      | zero => exact hw i (by omega) hhi
      | succ t =>
        have prev := ih t (by omega) (by omega)
        have mid := prev i (by omega) hhi
        rw [hx,hy,prev (i-1) (by omega) (by omega)]
        by_cases z : i = 0
        · subst i
          rw [← mid,xr.1 t ht]
          cases c
          · have wy : ∀ u < t+1, y u 0 = false := by
              intro u hu
              rw [← ih u hu (by omega) 0 (by omega) (by omega),xr.1 u (by omega)]
            have ee : East y false (t+1) D := by
              intro h j hj hj' hl
              exact ey h j hj (by omega) hl
            rw [show (0:Int)+1=1 by rfl, east_one hx xr.1 ex hd t ht,
                east_one hy wy ee hd t (by omega)]
          · simp
        · rw [mid,prev (i+1) (by omega) (by omega)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [← same t (by omega) 0 (by omega) (by omega),xr.1 t ht]
  · rw [← same r (by omega) 0 (by omega) (by omega),xr.2]
  · intro i hi hi'
    exact same r (by omega) i (by omega) hi'

/-- White then black. The first eastern black can be arbitrarily far.
D>r also represents a right half white through r, including an empty one. -/
theorem two_runs (hx : Rule x) (hy : Rule y) (xr : Run x false r)
    (xs : Run (shift x r) true s)
    (ex : East x false r D) (ey : East y false r D) (hd : 0 < D)
    (hw : SameWest x y (r+s)) : Run y false r ∧ Run (shift y r) true s := by
  obtain ⟨yr,w⟩ := through_run hx hy xr ex ey hd hw
  exact ⟨yr,(through_run (k:=0) (D:=1) (shift_rule hx r) (shift_rule hy r)
    xs (by simp [East]) (by simp [East]) (by decide) w).1⟩

/-- Three runs from a black pin. The eastern measurement is taken at the
first change. In particular, this covers the nine-black shield. -/
theorem three_runs (hx : Rule x) (hy : Rule y) (xr : Run x true r)
    (xs : Run (shift x r) false s) (xk : Run (shift (shift x r) s) true k)
    (ex : East (shift x r) false s D) (ey : East (shift y r) false s D) (hd : 0 < D)
    (hw : SameWest x y (r+(s+k))) :
    Run y true r ∧ Run (shift y r) false s ∧ Run (shift (shift y r) s) true k := by
  obtain ⟨yr,w⟩ := through_run (D:=1) hx hy xr (by simp [East]) (by simp [East]) (by decide) hw
  exact ⟨yr,two_runs (shift_rule hx r) (shift_rule hy r) xs xk ex ey hd w⟩

theorem stays_01 (hx : Rule x) (xr : Run x true r)
    (a : x 0 1 = false) (b : x 0 2 = true) :
    ∀ t ≤ r, x t 1 = false ∧ x t 2 = true := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨a,b⟩
  | succ t ih =>
    intro h
    obtain ⟨e,f⟩ := ih (by omega)
    rw [hx,hx]
    simp [show (1:Int)-1=0 by rfl,show (1:Int)+1=2 by rfl,show (2:Int)-1=1 by rfl,
          e,f,xr.1 t h]

end SplitForecast
