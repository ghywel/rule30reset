import Rule30Equivalents.Mixing
import Ruliology.CellularAutomata.Rule30HealingBound

namespace FrontierReadAudit

open Ruliology.CellularAutomata Rule30Realization Rule30HealingBound
open Rule30Equivalents Rule30Equivalents.RandomConfigurations Rule30Equivalents.Mixing

/-- The recruitment diagonal reconstructed from a prescribed read word. -/
def prescribed (w : ℕ → Bool) : ℕ → ℤ
  | 0 => -1
  | t + 1 => if w t then prescribed w t + 1 else prescribed w t

def readBit (x : ℤ → Bool) (t : ℕ) : Bool :=
  evol x t (K (evol x) t - t)

private theorem actual_eq (x : ℤ → Bool) (w : ℕ → Bool) (n : ℕ)
    (h : ∀ t < n, readBit x t = w t) :
    K (evol x) n = prescribed w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih fun t ht => h t (by omega)
    change (if readBit x n then K (evol x) n + 1 else K (evol x) n) = _
    rw [prescribed, h n (by omega), hp]

private theorem fixed_eq (x : ℤ → Bool) (w : ℕ → Bool) (n : ℕ)
    (h : ∀ t < n, evol x t (prescribed w t - t) = w t) :
    K (evol x) n = prescribed w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih fun t ht => h t (by omega)
    rw [K, prescribed, hp, h n (by omega)]

/-- Every prescribed prefix of actual background reads has its uniform fair-coin probability. -/
theorem measure_frontier_word (w : ℕ → Bool) (L : ℕ) :
    coins ℤ {x | ∀ t < L, readBit x t = w t} = 2⁻¹ ^ L := by
  let cell : ℕ → ℕ × ℤ := fun t => (t, prescribed w t - t)
  have hinj : Function.Injective (fun t => foot (cell t)) :=
    (strictAnti_nat_of_succ_lt fun t => by
      simp only [cell, foot, prescribed, Nat.cast_add, Nat.cast_one]
      split <;> omega).injective
  have he : {x | ∀ t < L, readBit x t = w t} =
      {x | ∀ t ∈ Finset.range L, evol x (cell t).1 (cell t).2 = w t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · intro h t ht
      have hp := actual_eq x w t fun i hi => h i (by omega)
      exact (show evol x t (prescribed w t - t) = w t by simpa [readBit, hp] using h t ht)
    · intro h t ht
      have hf : ∀ i < L, evol x i (prescribed w i - i) = w i := h
      have hp := fixed_eq x w t fun i hi => hf i (by omega)
      simpa [readBit, hp] using hf t ht
  rw [he, measure_cells cell w _ hinj.injOn, Finset.card_range]

#print axioms measure_frontier_word

end FrontierReadAudit
