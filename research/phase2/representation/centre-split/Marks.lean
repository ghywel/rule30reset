import Runs
import Spot

/-!
# Lowry's marks and the centre run decoder

Lowry's Rule30MarkedGaps.Mark at time zero, interpreted on an arbitrary orbit.
The length l counts whites strictly west of the pin, with a black at -l-1.
This differs from the distance to the settled wheels.

The quiet shortening of a gap is the mechanism of I321's next_gap_iff.
Here the exact first white run and the eastern distance test whether the
original cap survives to the first black centre. See gap_survives_iff,
mark_after_white and first_black_test. The first black run of length
exactly two is a genuine exception, as two_black shows.

Use Lean 4.35.0 with Boundary, Runs and Spot available on LEAN_PATH.
-/
namespace SplitForecast

def Gap (x : Film) (l : Nat) : Prop :=
  (∀ k : Nat, 1 ≤ k → k ≤ l → x 0 (-(k:Int)) = false) ∧ x 0 (-(l:Int)-1) = true

def Mark (x : Film) (l : Nat) : Prop := Gap x l ∧ x l 0 = true

variable {x : Film} {r D l : Nat}

/-- A black cap travels right one cell per tick through the quiet interval. -/
theorem gap_after (hx : Rule x) (w : Run x false r) (g : Gap x l) (hl : r ≤ l) :
    Gap (shift x r) (l-r) := by
  have a : ∀ t ≤ r, ∀ j : Nat, 1 ≤ j → t+j ≤ l+1 →
      x t (-(j:Int)) = decide (t+j = l+1) := by
    intro t
    induction t with
    | zero =>
      intro ht j hj hp
      by_cases u : j = l+1
      · rw [show -(j:Int) = -(l:Int)-1 by omega, g.2, decide_eq_true (by omega)]
      · rw [g.1 j hj (by omega), decide_eq_false (by omega)]
    | succ t ih =>
      intro ht j hj hp
      have b : x t (-(j:Int)+1) = false := by
        by_cases z : j = 1
        · subst j; exact w.1 t (by omega)
        rw [show -(j:Int)+1 = -((↑(j-1)):Int) by omega, ih (by omega) (j-1)
            (by omega) (by omega), decide_eq_false (by omega)]
      rw [hx, b, ih (by omega) j hj (by omega), decide_eq_false (by omega),
          show -(j:Int)-1 = -((↑(j+1)):Int) by omega, ih (by omega) (j+1) (by omega) (by omega),
          show t+(j+1)=t+1+j by omega]
      simp
  unfold Gap shift
  rw [Nat.add_zero]
  constructor
  · intro k hk he
    rw [a r (by omega) k hk (by omega), decide_eq_false (by omega)]
  · rw [show -((↑(l-r)):Int)-1 = -((↑(l-r+1)):Int) by omega,
        a r (by omega) _ (by omega) (by omega), decide_eq_true (by omega)]

theorem gap_survives_iff (hx : Rule x) (w : Run x false r) (e : East x false r D)
    (hd : 0 < D) (hrun : 0 < r) (g : Gap x l) : r ≤ l ↔ D = r := by
  have z := west_triangle hx w e hd
  constructor
  · intro h
    by_cases d : D < r
    · have v := z D 0 (by omega)
      rw [g.1 D hd (by omega)] at v
      simp [template,hd,show D ≠ r by omega] at v
    · have v := z r 0 (by omega)
      rw [g.1 r (by omega) h] at v
      by_cases u : D = r
      · exact u
      simp [template,show ¬D ≤ r by omega] at v
  · rintro rfl
    by_cases u : D ≤ l
    · exact u
    have v := z (l+1) 0 (by omega)
    rw [show -(↑(l+1):Int) = -(l:Int)-1 by omega,g.2] at v
    by_cases eq : l+1 = D
    · simp [template,eq,hd] at v
    simp [template, show ¬D ≤ l+1 by omega,eq] at v

theorem mark_after_white (hx : Rule x) (w : Run x false r) (e : East x false r D)
    (hd : 0 < D) (hrun : 0 < r) (g : Gap x l) :
    Mark x l ↔ D = r ∧ Mark (shift x r) (l-r) := by
  have h := gap_survives_iff hx w e hd hrun g
  constructor
  · intro m
    have hr : r ≤ l := by
      by_cases u : r ≤ l
      · exact u
      have z := w.1 l (by omega)
      rw [m.2] at z
      contradiction
    exact ⟨h.mp hr,gap_after hx w g hr,by unfold shift; rw [show r+(l-r)=l by omega,m.2]⟩
  · rintro ⟨u,_,a⟩
    unfold shift at a
    rw [Nat.add_sub_of_le (h.mpr u)] at a
    exact ⟨g,a⟩

/-- A black start with a black followed by white, or with three black
readings, is always marked. In the former case l=0, in the latter l=1. -/
theorem black_ends (hx : Rule x) (g : Gap x l) (b : x 0 0 = true)
    (next : x 1 0 = false ∨ x 2 0 = true) :
    Mark x l ∧ l = (if x 1 0 then 1 else 0) := by
  have e : x 1 0 = !(x 0 (-1)) := by rw [hx 0 0,b]; simp
  by_cases z : l = 0
  · subst l
    have a : x 0 (-1) = true := g.2
    exact ⟨⟨g,b⟩,by simp [e,a]⟩
  have a : x 0 (-1) = false := g.1 1 (by decide) (by omega)
  have d : x 1 0 = true := by simp [e,a]
  have hit : x 2 0 = true := next.resolve_left (by simp [d])
  have one : l = 1 := by
    by_cases u : l = 1
    · exact u
    have f : x 0 (-2) = false := g.1 2 (by decide) (by omega)
    have k : x 1 (-1) = true := by
      rw [hx 0 (-1),show (-1:Int)-1 = -2 by decide,show (-1:Int)+1 = 0 by decide,f,b]
      simp
    rw [hx 1 0,show (0:Int)-1 = -1 by decide,k,d] at hit
    contradiction
  exact ⟨⟨g,by rw [one,d]⟩,by simp [d,one]⟩

/-- For a trace beginning with r whites (r>0) then 10 or 111,
a physical gap is marked precisely when the first eastern black is at r. -/
theorem first_black_test (hx : Rule x) (w : Run x false r) (e : East x false r D)
    (hd : 0 < D) (hrun : 0 < r) (g : Gap x l)
    (next : x (r+1) 0 = false ∨ x (r+2) 0 = true) :
    (Mark x l ↔ D = r) ∧ (D = r → l = r + (if x (r+1) 0 then 1 else 0)) := by
  have m := mark_after_white hx w e hd hrun g
  have k (h : D = r) := (gap_survives_iff hx w e hd hrun g).mpr h
  have b : shift x r 0 0 = true := by simpa [shift] using w.2
  have a (h : D = r) := black_ends (shift_rule hx r) (gap_after hx w g (k h)) b next
  refine ⟨⟨fun v => (m.mp v).1,fun h => m.mpr ⟨h,(a h).1⟩⟩,fun h => ?_⟩
  exact (Nat.add_sub_of_le (k h)).symm.trans (congrArg (r+·) (a h).2)

namespace Examples
open Spot

-- Packed order with the pin at bit n. These local facts do not assume a seed for the second row.
def pair : Nat := (1 <<< 10) ||| 1 -- pin at 4, sites -6 and +4
def west (z n width : Nat) := (z >>> (n+1)) &&& ((1 <<< width) - 1)
def east (z n width : Nat) := (z >>> (n-width)) &&& ((1 <<< width) - 1)

theorem comparison :
    west (seed 64) 64 2 = 2 ∧ trace 2 64 (seed 64) = 3 ∧
    west (seed 68) 68 2 = 2 ∧ east (seed 68) 68 2 = 1 ∧
    west pair 4 6 = 32 ∧ east pair 4 4 = 1 ∧
    trace 9 68 (seed 68) = 0b000011110 ∧ trace 9 4 pair = 0b000011110 := by
  decide +kernel


/-- Both rows have the same eastern half (111 then white) and a white pin.
The only western black is at -4 or -5. Both centres read 0110. Only the
second is black at its gap width (4 rather than 3). -/
theorem two_black :
    trace 4 3 ((1 <<< 7) ||| 7) = 0b0110 ∧
    trace 5 3 ((1 <<< 8) ||| 7) = 0b01101 := by decide +kernel

end Examples
end SplitForecast
