module
public import WhiteMasks

/-! Ordered black visits turn a catch on a finite driven model into a
    catch inside a true interval. The clocks need never agree globally. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30RootedWhiteReturns (Column)
open Rule30RecurrentStrip (Reset)
set_option autoImplicit false
variable {x y d : Nat → Column} {w t s a b i j k n T : Nat}

structure Patch (x : Nat → Column) (w T : Nat) : Prop where
  base : ∀ t, t ≤ T → x 0 t = false
  step : ∀ j, j+2 ≤ w → ∀ t, t < T →
    x (j+2) (t+1) = xor (x j t) (x (j+1) t || x (j+2) t)

/-- Columns 1,...,w-1 have black visits in that order strictly before t. -/
inductive Visits (x : Nat → Column) : Nat → Nat → Prop where
  | start (t : Nat) : Visits x 1 t
  | move {k u t : Nat} : Visits x k u → x k u = true → u < t → Visits x (k+1) t

namespace Visits

theorem positive (v : Visits x k t) : 0 < k := by
  cases v <;> omega

theorem seen (v : Visits x k t) (pos : 0 < i) (lt : i < k) :
    ∃ u, u < t ∧ x i u = true := by
  induction v with
  | start => omega
  | @move k u t _ black before ih =>
    by_cases eq : i=k
    · exact ⟨u,before,eq.symm ▸ black⟩
    obtain ⟨r,p,q⟩ := ih (by omega)
    exact ⟨r,by omega,q⟩

end Visits

/-- No assumptions on the unknown histories away from the two entrance columns. -/
theorem trail_copy (px : Patch x w T) (py : Patch y w T)
    (input : ∀ r, r ≤ T → x 1 r = y 1 r)
    (v : Visits x k t) (room : k ≤ w) (made : t ≤ T) :
    ∀ i, i ≤ k → ∀ r, t ≤ r → r ≤ T → x i r = y i r := by
  induction v with
  | start =>
    intro i hi r _ hr
    rcases Nat.eq_zero_or_pos i with h|h
    · subst i; rw [px.base _ hr,py.base _ hr]
    rw [show i=1 by omega,input r hr]
  | @move k u t path black before ih =>
    have pos := path.positive
    have old := ih (by omega) (by omega)
    intro i hi r tr rt
    by_cases h : i ≤ k
    · exact old i h r (by omega) rt
    rw [show i=k+1 by omega]
    have lift (q : Nat) (lo : u ≤ q) (less : q < T)
        (prev : u = q ∨ x (k+1) q = y (k+1) q) :
        x (k+1) (q+1) = y (k+1) (q+1) := by
      have f := px.step (k-1) (by omega) q less
      have g := py.step (k-1) (by omega) q less
      rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at f g
      rw [f,g,old (k-1) (by omega) q lo (by omega),←old k (by omega) q lo (by omega)]
      rcases prev with e|e
      · subst q; simp [black]
      · rw [e]
    have copy (q : Nat) (lo : u < q) (endq : q ≤ T) : x (k+1) q = y (k+1) q := by
      induction q with
      | zero => omega
      | succ q smaller =>
        apply lift q (by omega) (by omega)
        by_cases eq : u=q
        · exact Or.inl eq
        exact Or.inr (smaller (by omega) (by omega))
    exact copy r (by omega) rt

theorem trail_pass (px : Patch x w T) (py : Patch y w T)
    (input : ∀ r, r ≤ T → x 1 r = y 1 r)
    (v : Visits x k t) (room : k ≤ w) (made : t ≤ T) : Visits y k t := by
  induction v with
  | start => exact .start _
  | @move k u t prev black before ih =>
    have copy := trail_copy px py input prev (by omega) (by omega)
    exact .move (ih (by omega) (by omega))
      ((copy k (Nat.le_refl _) u (Nat.le_refl _) (by omega)).symm.trans black) before

def part (d : Nat → Column) (a s i t : Nat) := d (a+i) (s+t)

theorem part_ok (hd : Recurrence d) (wa : White d a) : Patch (part d a s) w T := by
  constructor
  · intro r _; exact wa _
  intro i _ r _
  simpa only [part, Nat.add_assoc] using hd.2.2 (a+i) (s+r)

/-- A real closing white cannot intervene. The same reset transfers
    at its original site, including when that white is the right end. -/
theorem trail_capture (hd : Recurrence d) (wa : White d a) (ab : NextWhite d a b)
    (px : Patch x w T) (v : Visits x w T)
    (input : ∀ r, r ≤ T → x 1 r = d (a+1) (s+r))
    (room : j+1+n ≤ w) (word : Reset (fun i => x i T) j n) :
    a+w ≤ b ∧ Reset (fun i => d i (s+T)) (a+j) n ∧ Catch d a b (s+T) := by
  have eq := trail_copy px (part_ok (s:=s) hd wa) input v (Nat.le_refl _) (Nat.le_refl _)
  have fit : a+w ≤ b := by
    apply Classical.byContradiction
    intro h
    have lt := ab.1
    have path := trail_pass px (part_ok (s:=s) hd wa) input v (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨z,_,yes⟩ := path.seen (i:=b-a) (by omega) (by omega)
    rw [part,show a+(b-a)=b by omega,ab.2.1] at yes
    contradiction
  have cur (i) (hi : i ≤ w) : d (a+i) (s+T) = x i T := (eq i hi T (Nat.le_refl _) (Nat.le_refl _)).symm
  have hit : Reset (fun i => d i (s+T)) (a+j) n := by
    refine ⟨word.1,(cur j (by omega)).trans word.2.1,?_,?_⟩
    · intro i hi
      simpa only [Nat.add_assoc] using (cur (j+1+i) (by omega)).trans (word.2.2.1 i hi)
    · simpa only [Nat.add_assoc] using (cur (j+1+n) room).trans word.2.2.2
  exact ⟨fit,hit,a+j,n,by omega,by omega,hit⟩

/-- For an arbitrary first loss it suffices to match the entrance OR its
    complement. Only the finite observed word matters. -/
theorem trail_pair {e : Nat} (hd : Recurrence d) (loss : FirstLoss d a e)
    (ab : NextWhite d a b) (px : Patch x w T) (v : Visits x w T)
    (input : (∀ r, r ≤ T → x 1 r = d (a+1) (s+r)) ∨
             (∀ r, r ≤ T → x 1 r = !(d (a+1) (s+r))))
    (room : j+1+n ≤ w) (word : Reset (fun i => x i T) j n) :
    a+w ≤ b ∧ (Catch d a b (s+T) ∨ Catch d a b (s+T+2^e)) := by
  rcases input with pos|neg
  · obtain ⟨fit,_,hit⟩ := trail_capture hd loss.white ab px v pos room word
    exact ⟨fit,Or.inl hit⟩
  have matchLater (r) (hr : r ≤ T) : x 1 r = d (a+1) (s+2^e+r) := by
    rw [show s+2^e+r=s+r+2^e by omega,loss.flip]
    exact neg r hr
  obtain ⟨fit,_,hit⟩ := trail_capture hd loss.white ab px v matchLater room word
  rw [show s+2^e+T=s+T+2^e by omega] at hit
  exact ⟨fit,Or.inr hit⟩

end Ruliology.CellularAutomata.Rule30WhiteMasks
