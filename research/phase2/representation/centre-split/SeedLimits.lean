import SeedFamilies

/-!
# Recurring words and a common arrival phase

Every prescribed residue class has a limit word approached by other
limit words with a fixed arrival colour. Under a hypothetical period,
there is one arrival residue allowing actual hidden splits at every
depth. Different depths may use different western prefixes.
-/
namespace SplitForecast.SeedLimits
open Ruliology.CellularAutomata Rule30Jen
open Recurrent Families SeedFamilies

theorem infinite_limits {P : Nat → Prop} (wait : BoundedWait P) :
    ¬ ∃ S : List Word, ∀ R, Limit west P R → R ∈ S :=
  fun h => no_west_cover wait (small_iff_finite_limits.mpr h)

/-- Each sibling can itself be followed arbitrarily far, arbitrarily late,
with the same arrival colour. One fixed reference serves all depths. -/
theorem recurring_siblings {r m : Nat} (hr : r < m) :
    ∃ R b, Limit west (fun t => t%m = r) R ∧
      ∀ n, ∃ d ≥ n, ∃ S, Departure S R d ∧
        Limit west (fun t => t%m = r ∧ cell (t+d) 0 = b) S := by
  obtain ⟨R,_,_,b,h⟩ := recurrent_residue hr
  refine ⟨R,b,?_,?_⟩
  · intro n A
    obtain ⟨d,hd,u⟩ := h n
    obtain ⟨t,ht,p,w,_⟩ := u A
    exact ⟨t,ht,p,fun j hj => w.1 j (by omega)⟩
  intro n
  obtain ⟨d,hd,u⟩ := h n
  have late : Often (fun t => (t%m = r ∧ cell (t+d) 0 = b) ∧ Departure (west t) R d) := by
    intro A
    obtain ⟨t,ht,p,w,c,_⟩ := u A
    exact ⟨t,ht,⟨p,c⟩,w⟩
  obtain ⟨S,l,v⟩ := sibling_iff.mp late
  exact ⟨d,hd,S,v,l⟩

private theorem frequent_residue {p : Nat} (hp : 0 < p) (D : Nat → Prop)
    (h : ∀ n, ∃ d ≥ n, D d) :
    ∃ b < p, ∀ n, ∃ d ≥ n, D d ∧ d%p=b := by
  apply Classical.byContradiction
  intro absent
  have bound (b : Nat) : ∃ n, b<p → ∀ d ≥ n, D d → d%p ≠ b := by
    by_cases lb : b<p
    · obtain ⟨k,hk⟩ := Classical.not_forall.mp
        (show ¬∀ n, ∃ d ≥ n, D d ∧ d%p=b from fun u => absent ⟨b,lb,u⟩)
      exact ⟨k,fun _ d hd v e => hk ⟨d,hd,v,e⟩⟩
    exact ⟨0,fun h' => False.elim (lb h')⟩
  obtain ⟨f,s⟩ := Classical.axiomOfChoice bound
  obtain ⟨n,u⟩ := finite_bound (List.range p) f
  obtain ⟨d,hd,v⟩ := h n
  have l := Nat.mod_lt d hp
  exact s _ l d (Nat.le_trans (u _ (List.mem_range.mpr l)) hd) v rfl

/-- Moving two rows forward together shortens a split without changing
its arrival time. The intervening centre readings must agree. -/
theorem shorten {s t d k : Nat} (v : Departure (west s) (west t) (k+d))
    (c : ∀ j, cell (s+j) 0 = cell (t+j) 0) :
    Departure (west (s+k)) (west (t+k)) d := by
  have f := Visibility.front (shift_rule physical s) (shift_rule physical t) v.1
    (fun j _ => c j) k (by omega)
  constructor
  · intro i hi
    exact f.1 (-(i:Int)-1) (by omega) (by omega)
  have e := mt f.2.mp v.2
  rw [show -(↑(k+d):Int)+k-1 = -↑d-1 by omega] at e
  exact e

/-- Fix the phase of the *arrival*, not the launch. All depths occur,
with both ages in the corresponding launch phase, beyond every cutoff. -/
theorem one_arrival_phase {T p : Nat} (hp : 0 < p) (per : Period cell T p) :
    ∃ b < p, ∀ d A, ∃ s ≥ A, ∃ t ≥ A,
      (s+d)%p = b ∧ (t+d)%p = b ∧ Departure (west s) (west t) d ∧
      (∀ j, cell (s+j) 0 = cell (t+j) 0) ∧
      cell (s+d) 0 = false ∧ cell (t+d) 0 = false ∧ cell (s+d) 1 ≠ cell (t+d) 1 ∧
      ¬ Visibility.Visible (shift cell s) d ∧ ¬ Visibility.Visible (shift cell t) d := by
  obtain ⟨R,h⟩ := hidden_in_every_phase hp per
  let D := fun i => ∀ A, ∃ s ≥ A, ∃ t ≥ A,
    s%p=0 ∧ t%p=0 ∧ Departure (west s) (west t) i ∧
      ∀ j, cell (s+j) 0 = cell (t+j) 0
  have deep (n : Nat) : ∃ i ≥ n, D i := by
    obtain ⟨i,hi,u⟩ := h n
    refine ⟨i,hi,fun A => ?_⟩
    obtain ⟨s,hs,t,ht,l,r,q,v,c,_⟩ := u A
    exact ⟨s,hs,t,ht,l,r,earlier (a:=shift cell s) (b:=shift cell t) q v,c⟩
  obtain ⟨b,hb,g⟩ := frequent_residue hp D deep
  refine ⟨b,hb,fun d A => ?_⟩
  obtain ⟨i,hi,l,e⟩ := g d
  obtain ⟨s,hs,t,ht,ps,pt,v,c⟩ := l A
  let k := i-d
  have split := shorten (k:=k) (d:=d) (by rwa [show k+d=i by omega]) (s:=s) (t:=t) c
  have eq (j : Nat) : cell (s+k+j) 0 = cell (t+k+j) 0 := by
    rw [Nat.add_assoc,Nat.add_assoc,c]
  obtain ⟨a,z,_,w,y,u⟩ :=
    hidden_split (shift_rule physical (s+k)) (shift_rule physical (t+k)) eq split
  have phase (s : Nat) (r : s%p=0) : (s+k+d)%p=b := by
    rw [Nat.add_assoc,show k+d=i by omega,Nat.add_mod,r,e,Nat.zero_add,Nat.mod_eq_of_lt hb]
  exact ⟨s+k,by omega,t+k,by omega,phase s ps,phase t pt,split,eq,w,y,u,a,z⟩

end SplitForecast.SeedLimits
