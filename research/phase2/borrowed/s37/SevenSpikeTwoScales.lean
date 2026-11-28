module

public import SevenSpacedExcess

@[expose] public section

namespace SevenSpacedCutoffs

open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass

/-- Any extension that passes all checks through tick 17 after the first omitted spike has a black
bit among the first 18 suffix cells, regardless of the seed beyond those cells. With
`two_black_bits_of_survival`, this is a mass floor at two scales on every tail. -/
theorem black_bit_of_survival (n q : Nat) (hn : 0<n)
    (word : GWord (tr (Suffix.row n q)) (cut n+18)) :
    ∃ i : Fin 18, q.testBit i.val=true := by
  apply Classical.byContradiction
  intro missing
  have white : q%2^18=0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases ht : t<18
    · cases h : q.testBit t
      · simp
      · exact False.elim (missing ⟨⟨t,ht⟩,h⟩)
    · simp [ht]
  obtain ⟨i,hi,bad⟩ := SevenSpikeWindows.eighteen_white n q hn white
  have good := word (cut n+i) (by omega)
  rw [bad] at good
  contradiction

end SevenSpacedCutoffs
