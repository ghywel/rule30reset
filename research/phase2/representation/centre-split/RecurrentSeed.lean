import Recurrent
import Ruliology.CellularAutomata.Rule30LateForks

/-!
# Recurrent departures for the single seed

Kurtuluş's late forks supply the input. The west excludes the pin. Only
ages in a set with bounded waits are needed, e.g. any one prescribed
residue class, and progressively more finite colours can be held fixed.
-/

namespace SplitForecast.Recurrent
open Ruliology.CellularAutomata Rule30Jen

def west (t : Nat) : Word := fun j => cell t (-(j:Int)-1)

/-- The kit's split counts the centre in the prefix. Dropping that common
bit decreases the split depth by one. -/
theorem west_splits : LateSplits west := by
  intro n
  obtain ⟨d,hd,h⟩ := Rule30LateForks.unbounded_widths 0 (n+1)
  refine ⟨d-1,by omega,fun T => ?_⟩
  obtain ⟨a,b,ha,hb,⟨p,v⟩,_⟩ := h T
  refine ⟨a,ha,b,hb,?_,?_⟩
  · intro j hj
    unfold west
    rw [show -(j:Int)-1 = -(↑(j+1):Int) by omega]
    exact p (j+1) (by omega)
  unfold west
  rw [show -(↑(d-1):Int)-1 = -(d:Int) by omega]
  exact v

private def step (pin : Bool) (X : Word) : Word := fun j =>
  X (j+1) ^^ (X j || (if j = 0 then pin else X (j-1)))

private theorem advance (t : Nat) : west (t+1) = step (cell t 0) (west t) := by
  funext j
  unfold west step
  rw [cell, show -(j:Int)-1-1 = -(↑(j+1):Int)-1 by omega]
  by_cases e : j = 0
  · subst j; rfl
  rw [ite_eq_right e]
  have v : -(j:Int)-1+1 = -(↑(j-1):Int)-1 := by omega
  rw [v]
  rfl

private theorem step_prefix (b : Bool) {X Y : Word} {n : Nat} (h : Prefix X Y (n+1)) :
    Prefix (step b X) (step b Y) n := by
  intro j hj
  unfold step
  rw [h j (by omega),h (j+1) (by omega),h (j-1) (by omega)]

variable {P : Nat → Prop}

private theorem next_small (s : Small west P) :
    Small west (fun t => ∃ a, t = a+1 ∧ P a) := by
  obtain ⟨S,p⟩ := s
  refine ⟨S.map (step false) ++ S.map (step true),fun n => ?_⟩
  obtain ⟨T,h⟩ := p (n+1)
  refine ⟨T+1,fun t ht ⟨a,e,g⟩ => ?_⟩
  obtain ⟨X,hx,v⟩ := h a (by omega) g
  subst t
  rw [advance]
  refine ⟨step (cell a 0) X,?_,step_prefix _ v⟩
  cases cell a 0
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨X,hx,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨X,hx,rfl⟩)

private theorem small_interval (s : Small west P) (k : Nat) :
    Small west (fun t => ∃ a, P a ∧ a ≤ t ∧ t ≤ a+k) := by
  induction k with
  | zero =>
    obtain ⟨S,c⟩ := s
    refine ⟨S,fun n => ?_⟩
    obtain ⟨T,h⟩ := c n
    refine ⟨T,fun t ht ⟨a,p,v,w⟩ => h t ht ?_⟩
    rwa [show t = a by omega]
  | succ k ih =>
    apply small_union _ s (next_small ih)
    rintro t ⟨a,p,v,w⟩
    by_cases e : t = a
    · exact Or.inl (e.symm ▸ p)
    exact Or.inr ⟨t-1,by omega,a,p,by omega,by omega⟩

def BoundedWait (P : Nat → Prop) : Prop :=
  ∃ k A, ∀ t ≥ A, ∃ a, P a ∧ a ≤ t ∧ t ≤ a+k

theorem no_west_cover (wait : BoundedWait P) : ¬ Small west P := by
  intro h
  obtain ⟨k,A,u⟩ := wait
  obtain ⟨S,c⟩ := small_interval h k
  apply no_cover west_splits
  refine ⟨S,fun n => ?_⟩
  obtain ⟨T,v⟩ := c n
  exact ⟨max A T,fun t ht _ => v t (by omega) (u t (by omega))⟩

theorem west_branch (wait : BoundedWait P) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch west tag R q P :=
  branch_of_no_cover (no_west_cover wait) tag bounded

theorem seed_branch :
    ∃ R b, ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, Departure (west t) R d ∧ cell (t+d) 0 = b := by
  obtain ⟨R,q,h⟩ := recurrent_branch west_splits (fun _ _ => 0) (fun _ => ⟨1,fun _ => by decide⟩)
  obtain ⟨b,hb⟩ := branch_colour h (fun d t => cell (t+d) 0)
  refine ⟨R,b,fun n => ?_⟩
  obtain ⟨d,hd,u⟩ := hb n
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,_,v,_,c⟩ := u T
  exact ⟨t,ht,v,c⟩


theorem wait_mod {r m : Nat} (hr : r < m) :
    BoundedWait (fun a => a % m = r) := by
  refine ⟨m,r,fun t ht => ?_⟩
  let a := r + m * ((t-r)/m)
  have ha : a % m = r := by
    unfold a
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have e := Nat.mod_add_div (t-r) m
  have l := Nat.mod_lt (t-r) (show 0 < m by omega)
  exact ⟨a,ha,by unfold a; omega,by unfold a; omega⟩

/-- The residue class is prescribed. R, the coherent finite observation
choices and the common colour b at the arrival are selected once.
Every requested prefix of future centre bits and every finite list of
modular conditions can then be kept along cofinally recurring departures. -/
theorem recurrent_residue {r m : Nat} (hr : r < m) :
    ∃ (R : Word) (u : Nat → Nat) (c : Word) (b : Bool), ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T,
      t % m = r ∧ Departure (west t) R d ∧ cell (t+d) 0 = b ∧
        ∀ j < n, t % (j+1) = u j ∧ cell (t+j) 0 = c j := by
  let tag := fun j t => 2*(t%(j+1)) + (cell (t+j) 0).toNat
  have cap : ∀ j, ∃ b, ∀ t, tag j t < b := by
    intro j
    refine ⟨2*(j+1),fun t => ?_⟩
    unfold tag
    have h := Nat.mod_lt t (show 0 < j+1 by omega)
    cases cell (t+j) 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  obtain ⟨R,q,h⟩ := west_branch (wait_mod hr) tag cap
  obtain ⟨b,f⟩ := branch_colour h (fun d t => cell (t+d) 0)
  refine ⟨R,fun j => q j / 2,fun j => decide (q j % 2 = 1),b,fun n => ?_⟩
  obtain ⟨d,hd,g⟩ := f n
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,p,v,s,k⟩ := g T
  refine ⟨t,ht,p,v,k,fun j hj => ?_⟩
  dsimp only
  rw [← s j hj]
  unfold tag
  cases cell (t+j) 0 <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · exact ⟨by omega,(decide_eq_false (by omega)).symm⟩
  · exact ⟨by omega,(decide_eq_true (by omega)).symm⟩

end SplitForecast.Recurrent
