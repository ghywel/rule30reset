import Columns
import Rows
import Held
import Exact

/-! The main results again in plain terms, without the definitions of these modules, and their axioms. -/
open Ruliology.CellularAutomata
open Rule30Realization

/-- Column `i` repeats in time from some tick on. -/
abbrev Rep (y : Int → Bool) (i : Int) : Prop := ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → evol y (t+P) i = evol y t i

theorem list (n : Nat) (hn : n ∈ [1,2,3,4,5,6,8,10]) : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Nothing is left out: these eight numbers are all the divisors of 6, 8 and 10. -/
example (n : Nat) (h : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) : n ∈ [1,2,3,4,5,6,8,10] := by
  have le : n ≤ 10 := by rcases h with h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have all : ∀ n, n ≤ 10 → (n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) → n ∈ [1,2,3,4,5,6,8,10] := by decide
  exact all n le h

example (y : Int → Bool) : (∀ i, ¬ Rep y i) ∨ (∃ c, ∀ i, Rep y i ↔ i = c) ∨ (∃ c, ∀ i, Rep y i ↔ i ≤ c) ∨ ∀ i, Rep y i :=
  Rule30TwoColumns.repeating_columns y

example (y : Int → Bool) : (∃ c d : Int, c ≠ d ∧ Rep y c ∧ Rep y d) ↔
    ∃ (e : Int → Bool) (c : Int) (S n : Nat), 0 < n ∧ (∀ i, e (i+n) = e i) ∧ ∀ t i, i ≤ c → evol y (S+t) i = evol e t i := by
  refine Rule30TwoColumns.two_repeat_iff.trans ⟨?_,?_⟩
  · rintro ⟨e,c,S,⟨n,pos,per⟩,h⟩; exact ⟨e,c,S,n,pos,per,h⟩
  · rintro ⟨e,c,S,n,pos,per,h⟩; exact ⟨e,c,S,⟨n,pos,per⟩,h⟩

example (n : Nat) (hn : n ∈ [1,2,3,4,5,6,8,10]) (y e : Int → Bool) (per : ∀ i, e (i+n) = e i) (b : Int)
    (west : ∀ i, i < b → y i = e i) (two : ∃ c d : Int, c ≠ d ∧ Rep y c ∧ Rep y d) :
    (∀ i, Rep y i) ∧ ∀ c : Int, ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i :=
  Rule30Fronts.two_columns (list n hn) per west two

example (n : Nat) (hn : n ∈ [1,2,3,4,5,6,8,10]) (y e : Int → Bool) (per : ∀ i, e (i+n) = e i) (l r : Int)
    (west : ∀ i, i < l → y i = e i) (east : ∀ i, r < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ((∀ T, ∃ i, evol e T (i+1) = evol e T i) → ∀ c d : Int, Rep y c → Rep y d → c = d) ∧
    ((∃ T, ∀ i, evol e T (i+1) = !evol e T i) → ∀ i, ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c) := by
  have := Rule30Fronts.one_column (list n hn) per west east ne
  exact ⟨fun free c d hc hd => Classical.byContradiction fun h => this.1 free ⟨c,d,h,hc,hd⟩,this.2⟩

example (n : Nat) (hn : n ∈ [1,2,3,4,5,6,8,10]) (y e : Int → Bool) (per : ∀ i, e (i+n) = e i) (l r : Int)
    (west : ∀ i, i < l → y i = e i) (east : ∀ i, r < i → y i = e i) (ne : ∃ i, y i ≠ e i)
    (free : ∀ T, ∃ i, evol e T (i+1) = evol e T i) : ¬ ∃ W : Nat, ∀ t, ∃ a : Int, ∀ i,
      evol y t i ≠ evol e t i → a ≤ i ∧ i ≤ a+W := by
  rintro ⟨W,h⟩
  obtain ⟨S,hS⟩ := Rule30Fronts.spreads (list n hn) per west east ne free (W+1)
  obtain ⟨a,b,ha,hb,le⟩ := hS S (Nat.le_refl _)
  obtain ⟨c,hc⟩ := h S
  have := hc a ha; have := hc b hb
  omega

example (n : Nat) (hn : n%7 = 0 ∨ n%11 = 0) : ∃ y e : Int → Bool, (∀ i, e (i+n) = e i) ∧ (∀ i, i < 5 → y i = e i) ∧
    (∀ i, 8 < i → y i = e i) ∧ y 5 ≠ e 5 ∧ (∃ c d : Int, c ≠ d ∧ Rep y c ∧ Rep y d) ∧
      ¬ ∀ i, ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c :=
  Rule30Fronts.seven_eleven (hn.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero)

#print axioms Rule30TwoColumns.repeating_columns
#print axioms Rule30TwoColumns.two_repeat_iff
#print axioms Rule30TwoColumns.background_iff
#print axioms Rule30Fronts.east_or_west
#print axioms Rule30Fronts.nine_two
#print axioms Rule30Fronts.nine_finite
#print axioms Rule30Fronts.two_columns
#print axioms Rule30Fronts.one_column
#print axioms Rule30Fronts.all_constant
#print axioms Rule30Fronts.spreads
#print axioms Rule30Fronts.at_most_one
#print axioms Rule30Fronts.white_four
#print axioms Rule30Fronts.held
#print axioms Rule30Fronts.seven_eleven
#print axioms Rule30ShortPair.three_ways
