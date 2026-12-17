import Runs

/-!
# What information did the western interval contribute?

The same centre changes and the same visible eastern distances
force the western digits, even if the rest of the east varies.
-/

namespace SplitForecast

variable {x y : Film} {c : Bool} {r s k D h : Nat}

private theorem cancel (a b p q : Bool) (g : p = q) (z : (a ^^ p) = (b ^^ q)) :
    a = b := by subst q; cases p <;> simpa using z

/-- Undo one run. Each reversed tick recovers one more cell to the west. -/
theorem undo_run (hx : Rule x) (hy : Rule y) (xr : Run x c r) (yr : Run y c r)
    (ex : East x c r D) (ey : East y c r D) (hd : 0 < D)
    (last : SameWest (shift x r) (shift y r) h) :
    SameWest x y (r+h) := by
  have back : ∀ n ≤ r, ∀ i : Int, -(↑n+↑h) ≤ i → i ≤ 0 →
      x (r-n) i = y (r-n) i := by
    intro n
    induction n with
    | zero =>
      intro hn i hi he
      simpa [shift] using last i (by omega) he
    | succ n ih =>
      intro hn
      let t := r-(n+1)
      have ht : t < r := by omega
      have base : x t 0 = y t 0 := by rw [xr.1 t ht,yr.1 t ht]
      have row : ∀ j : Nat, j ≤ n+1+h → x t (-(j:Int)) = y t (-(j:Int)) := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j hist =>
          intro hj
          cases j with
          | zero => simpa using base
          | succ j =>
            have z := ih (by omega) (-(j:Int)) (by omega) (by omega)
            rw [show r-n = t+1 by omega, hx,hy] at z
            rw [show -((↑(j+1)):Int) = -(j:Int)-1 by omega]
            refine cancel _ _ _ _ ?_ z
            rw [hist j (by omega) (by omega)]
            cases j with
            | zero =>
              simp only [Int.ofNat_zero,Int.neg_zero,Int.zero_add,yr.1 t ht]
              cases c with
              | false => rw [east_one hx xr.1 ex hd t ht,east_one hy yr.1 ey hd t ht]
              | true => simp
            | succ j =>
              rw [show -((↑(j+1)):Int)+1 = -(j:Int) by omega,
                  hist j (by omega) (by omega)]
      intro i hi he
      have z := row (-i).toNat (by omega)
      rw [show -((↑(-i).toNat):Int) = i by omega] at z
      exact z
  intro i hi he
  simpa using back r (by omega) i (by omega) he

private theorem pin_eq (xr : Run x c r) (yr : Run y c r) :
    SameWest (shift x r) (shift y r) 0 := by
  intro i hi he
  have : i = 0 := by omega
  subst i
  simp [shift,xr.2,yr.2]

theorem two_iff (hx : Rule x) (hy : Rule y) (xr : Run x false r)
    (xs : Run (shift x r) true s)
    (ex : East x false r D) (ey : East y false r D) (hd : 0 < D) :
    (Run y false r ∧ Run (shift y r) true s) ↔ SameWest x y (r+s) := by
  refine ⟨fun ⟨yr,ys⟩ => ?_,two_runs hx hy xr xs ex ey hd⟩
  apply undo_run hx hy xr yr ex ey hd
  simpa using undo_run (D:=1) (shift_rule hx r) (shift_rule hy r) xs ys
    (by simp [East]) (by simp [East]) (by decide) (pin_eq xs ys)

def Starts01 (x : Film) := x 0 1 = false ∧ x 0 2 = true

private theorem east_at_break (hx : Rule x) (xr : Run x true r) (u : Starts01 x) :
    East (shift x r) false s 2 := by
  obtain ⟨a,b⟩ := stays_01 hx xr u.1 u.2 r (by omega)
  intro _ j hj _ hj'
  rcases show j = 1 ∨ j = 2 by omega with e|e
  · subst j; simpa [shift] using a
  · subst j; simpa [shift] using b

/-- Starting with 1|01, the exact next three change times are equivalent
to the initial western word through their total length, including the pin. -/
theorem three_01_iff (hx : Rule x) (hy : Rule y) (xr : Run x true r)
    (xs : Run (shift x r) false s) (xk : Run (shift (shift x r) s) true k)
    (u : Starts01 x) (v : Starts01 y) :
    (Run y true r ∧ Run (shift y r) false s ∧ Run (shift (shift y r) s) true k) ↔
      SameWest x y (r+(s+k)) := by
  constructor
  · rintro ⟨yr,ys,yk⟩
    have at_r := (two_iff (shift_rule hx r) (shift_rule hy r) xs xk
      (east_at_break hx xr u) (east_at_break hy yr v) (by decide)).mp ⟨ys,yk⟩
    exact undo_run (D:=1) hx hy xr yr (by simp [East]) (by simp [East]) (by decide) at_r
  · intro w
    have yr := (through_run (D:=1) hx hy xr (by simp [East]) (by simp [East])
      (by decide) w).1
    exact three_runs hx hy xr xs xk (east_at_break hx xr u)
      (east_at_break hy yr v) (by decide) w

end SplitForecast

namespace SplitForecast

/-- A representative of the age-64 local pattern, with white padding.
The least significant bit of the constant below is at site +2. -/
def sample : Film
  | 0, i => decide (i ≤ 2) && (0b100001000010101 : Nat).testBit (2-i).toNat
  | t+1, i => sample t (i-1) ^^ (sample t i || sample t (i+1))

private theorem sample_rule : Rule sample := by
  intro t i
  rfl

def FourFourFour (y : Film) :=
  Run y true 4 ∧ Run (shift y 4) false 4 ∧ Run (shift (shift y 4) 4) true 4

set_option maxHeartbeats 800000 in
private theorem sample_runs : FourFourFour sample := by
  unfold FourFourFour Run
  refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
  all_goals
    intro t ht
    rcases show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega with h|h|h|h <;>
      subst t <;> decide +kernel

/-- A local pattern classification. No hypotheses on other sites, or on
the origin of the row. Includes the third change, to white at offset 12. -/
theorem classify_444 {y : Film} (hy : Rule y) (v : Starts01 y) :
    FourFourFour y ↔ SameWest sample y 12 :=
  three_01_iff sample_rule hy sample_runs.1 sample_runs.2.1 sample_runs.2.2
    (by unfold Starts01; decide +kernel) v

end SplitForecast
