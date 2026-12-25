import Rule30Equivalents.OneTapeRegular
import Rule30Equivalents.OfflineGap

/-! Prototype (claudeM5, Direction 5): a sequence whose binary slices no finite list covers has no
one-tape digit decider in time `o(ℓ log ℓ)` (Hennie–Trakhtenbrot, from the kit's `OneTapeRegular`). -/

namespace D5Machines

open Filter Rule30Equivalents OneTapeGap OneTapeRegular

/-- The kit's `FiniteListCoversRadixSlices 2 f`, written out. -/
def Covers (f : ℕ → Bool) : Prop :=
  ∃ S : List (ℕ → Bool), ∀ k r : ℕ, r < 2 ^ k → ∃ g ∈ S, ∀ n, f (2 ^ k * n + r) = g n

theorem covers_of_isAutomatic {f : ℕ → Bool} (hf : Automatic.IsAutomatic 2 f) : Covers f := by
  have hk : (Automatic.kernel 2 f).Finite := hf
  exact ⟨hk.toFinset.toList, fun k r hr => ⟨fun n => f (2 ^ k * n + r),
    by rw [Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨k, r, hr, rfl⟩, fun _ => rfl⟩⟩

theorem no_fast_digit_decider {f : ℕ → Bool} (hf : ¬ Covers f) :
    ¬ ∃ (M : TM) (enc : Fin 2 → M.Γ) (T : ℕ → ℕ),
      (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ) * Real.log n) ∧
        DecidesLang M.toMachine enc (digitLang 2 f) T := by
  rw [← isRegular_iff_exists_fast_decider, isRegular_digitLang_iff le_rfl]
  exact fun h => hf (covers_of_isAutomatic h)

/-- Nor does an offline machine decide it in space `o(log log n)` (Stearns–Hartmanis–Lewis). -/
theorem no_small_space_digit_decider {f : ℕ → Bool} (hf : ¬ Covers f) :
    ¬ ∃ (M : OfflineGap.OTM (Fin 2)) (s : ℕ → ℕ),
      (fun n => (s n : ℝ)) =o[atTop] (fun n => Real.log (Real.log n)) ∧
        M.DecidesInSpace (digitLang 2 f) s := by
  rw [← OfflineGap.isRegular_iff_exists_small_space_decider, isRegular_digitLang_iff le_rfl]
  exact fun h => hf (covers_of_isAutomatic h)

end D5Machines
