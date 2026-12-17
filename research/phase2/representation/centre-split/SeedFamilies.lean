import Families
import RecurrentSeed
import Ruliology.CellularAutomata.Rule30Prize

/-!
# What is unconditional at the named centre?

A period would require a single recurrent branch of genuine gate
ambiguities in *each* phase. Both rows of each split are real singleton
ages. No arbitrary alternative row is used in that assertion.
-/
namespace SplitForecast.SeedFamilies
open Ruliology.CellularAutomata Rule30Jen
open Recurrent Families

theorem physical : Rule cell := by intro t i; rfl

theorem problem1_of_batches
    (many : ∀ n, ∃ ages, n < ages.length ∧ Batch cell ages) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact many_batches physical many T P hp per

theorem problem1_of_visible {R : Word}
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west t) R d ∧ Visibility.Visible (shift cell t) d) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact one_reference (R:=R) physical h T P hp per

theorem problem1_of_black {R : Word}
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west t) R d ∧ cell (t+d) 0 = true) :
    Rule30Prize.Problem1 := by
  apply problem1_of_visible (R:=R)
  intro n
  obtain ⟨d,hd,t,v,a⟩ := h n
  exact ⟨d,hd,t,v,Visibility.visible_of_forced (shift_rule physical t) (Visibility.black a)⟩

/-- The phase is prescribed, the reference is fixed once, and at each
selected depth the two sorts of encounters recur after every cutoff. -/
theorem hidden_in_every_phase {T P r : Nat} (hr : r < P) (per : Period cell T P) :
    ∃ R, ∀ n, ∃ d ≥ n, ∀ A, ∃ t ≥ A, ∃ u ≥ A,
      t%P = r ∧ u%P = r ∧ Departure (west t) R d ∧ Prefix (west u) R (d+1) ∧
      (∀ k, cell (t+k) 0 = cell (u+k) 0) ∧
      (∀ k < d, Visibility.gate (shift cell t) k = Visibility.gate (shift cell u) k) ∧
      cell (t+d) 0 = false ∧ cell (u+d) 0 = false ∧ cell (t+d) 1 ≠ cell (u+d) 1 ∧
      ¬ Visibility.Visible (shift cell t) d ∧ ¬ Visibility.Visible (shift cell u) d := by
  obtain ⟨R,_,_,_,h⟩ := recurrent_residue hr
  refine ⟨R,fun n => ?_⟩
  obtain ⟨d,hd,q⟩ := h n
  obtain ⟨e,he,z⟩ := h (d+1)
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,p,v,_⟩ := q (A+T)
  obtain ⟨u,hu,p',v',_⟩ := z (A+T)
  have g : Prefix (west u) R (d+1) := fun j hj => v'.1 j (by omega)
  have eq := equal_mod per (s:=t) (t:=u) (by omega) (by omega) (p.trans p'.symm)
  have a := earlier (a:=shift cell t) (b:=shift cell u) v g
  obtain ⟨a,b,c,f,i,l⟩ :=
    hidden_split (shift_rule physical t) (shift_rule physical u) eq a
  exact ⟨t,by omega,u,by omega,p,p',v,g,eq,c,f,i,l,a,b⟩

end SplitForecast.SeedFamilies
