import Ruliology.CellularAutomata.Rule30MaskedJen

/-! Two adjacent fixed columns at the western vertex of any single-seed
row cannot both start locally periodic with small periods. -/
namespace TracePairs
open Ruliology.CellularAutomata
open Rule30Jen (cell)

def PeriodOn (word : Nat → Bool) (length p : Nat) : Prop :=
  ∀ t, t+p < length → word (t+p) = word t

private theorem PeriodOn.mul {w : Nat → Bool} {m p : Nat} (h : PeriodOn w m p) :
    ∀ k, PeriodOn w m (p*k) := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t room
    rw [Nat.mul_succ] at room ⊢
    rw [←Nat.add_assoc, h (t+p*k) (by omega), ih t (by omega)]

theorem edge_word_complex (a m K : Nat) (room : 2*(K*K) < m) :
    ∃ d : Nat, d ≤ 1 ∧ ∀ p, 0 < p → p ≤ K →
      ¬ PeriodOn (fun t => cell (a+t) ((d : Int)-(a : Int))) m p := by
  let w (d t : Nat) := cell (a+t) ((d:Int)-(a:Int))
  by_cases zero : ∃ p, 0<p ∧ p≤K ∧ PeriodOn (w 0) m p
  · refine ⟨1,by decide,?_⟩
    intro r hr rK right
    obtain ⟨p,hp,pK,left⟩ := zero
    change PeriodOn (w 1) m r at right
    let q := p*r
    have hq : 0<q := Nat.mul_pos hp hr
    have bound : q ≤ K*K := Nat.mul_le_mul pK rK
    have lq : PeriodOn (w 0) m q := left.mul r
    have rq : PeriodOn (w 1) m q := by simpa [q,Nat.mul_comm] using right.mul p
    have frame (d s : Nat) (hs : s ≤ q) (per : PeriodOn (w d) m q) :
        cell (a+s) ((d:Int)-a) = cell (a+q+s) ((d:Int)-a) := by
      have e := (per s (by omega)).symm
      simpa [w, Nat.add_assoc, Nat.add_comm s q] using e
    apply Rule30MaskedJen.window_jen_col (i := -(a:Int)) (t₁ := a) (t₂ := a+q) q
      (by omega) (by omega)
    · intro s hs; simpa using frame 0 s hs lq
    · intro s hs
      unfold Rule30MaskedJen.orCol
      have l := frame 0 s (by omega) lq
      have r := frame 1 s (by omega) rq
      simp only [Int.natCast_zero, Int.zero_sub] at l
      rw [l,show -(a:Int)+1 = 1-a by omega]
      rw [show (1:Int)-(a:Int) = ((1:Nat):Int)-a by rfl,r]
  · exact ⟨0,by decide,fun p pos small per => zero ⟨p,pos,small,per⟩⟩

end TracePairs
