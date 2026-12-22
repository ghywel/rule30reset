module
public import Ruliology.CellularAutomata.Rule30WindowPeriods
public import Ruliology.CellularAutomata.Rule30Orbit.Returns

/-!
# A single threshold for every lag

The joint observation already has a uniform repeat deficit in
`Rule30Orbit.Rule30BinaryReturn.joint_early`. Its threshold is expressed
in terms of the length of the repeated word. Here we restate it using
the later start and allow the earlier occurrence to begin at the seed.
The overlap theorem then supplies consecutive windows with an arbitrarily
large fixed saving in the deadline, uniformly in the period cap.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WindowPeriods

open Rule30Jen Rule30EdgeLocation Rule30Orbit.Rule30BinaryReturn

/-- Reindex the kit's `joint_early`. Drop the first letter so both
occurrences begin at positive ages. Short matches satisfy the bound
as soon as the later start is large enough. -/
theorem observed_repeat_uniform (D : Nat) :
    ∃ A, ∀ u v n : Nat, A ≤ v → u < v →
      (∀ k < n, observed (u+k) = observed (v+k)) → n+D ≤ v := by
  obtain ⟨N,early⟩ := joint_early (A:=1) (by decide) D
  refine ⟨N+D+1, fun u v n late lt same => ?_⟩
  apply Nat.le_of_not_lt
  intro short
  apply early (n-1) (by omega) u v lt (by omega)
  intro k hk
  change observed (1+(u+k)) = observed (1+(v+k))
  rw [show 1+(u+k) = u+(k+1) by omega, show 1+(v+k) = v+(k+1) by omega]
  exact same (k+1) (by omega)

/-- Any fixed saving from 2a+L is eventually available, simultaneously
for every period cap and run length. Only a+L needs to be large. -/
theorem observed_run_uniform (D : Nat) :
    ∃ A, ∀ a Q L : Nat, A ≤ a+L → 2 ≤ Q → 0 < L →
      ∃ s, a ≤ s ∧ s+D ≤ 2*a+L ∧
        ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
          ¬ Fits observed j (2*Q-2+L) p := by
  obtain ⟨A,save⟩ := observed_repeat_uniform (D+1)
  refine ⟨A+D+1, fun a Q L late pos len => ?_⟩
  obtain ⟨s,lo,hi,reject⟩ := observed_run_of_margin observed (a:=a) (D:=D+1)
    pos len (by omega) (fun p d _ _ _ eq => save _ _ d (by omega) (by omega) eq)
  exact ⟨s,lo,by omega,reject⟩

/-- A fixed saving in physical ticks works eventually for all clock
strides, period caps and run lengths. Only the indicated finite
interval must agree with the clock. -/
theorem eastern_run_uniform (D : Nat) :
    ∃ A, ∀ T r a Q L : Nat, A ≤ T+r*(a+L) → 0 < r → 2 ≤ Q → 0 < L →
    (∀ t, T+r*a ≤ t → t+D ≤ 2*(T+r*(a+L-1)+r*Q)+r*(L-1) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) →
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+D ≤ 2*(T+r*(a+L)) ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+r*k) 1) j (2*Q-2+L) p := by
  obtain ⟨A,save⟩ := observed_repeat_uniform (D+2)
  refine ⟨A+D+1, fun T r a Q L late stride pos len run => ?_⟩
  have w : Witness (D+1) 1 A := by
    intro u v wk old lt same
    apply Classical.byContradiction
    intro no
    have rep : ∀ k < v-D-1, observed (u+k) = observed (v+k) := by
      intro k hk
      have c := same k (by omega)
      have m : mask (u+k) 0 = mask (v+k) 0 := by
        unfold mask
        rw [c]
        cases white : cell (u+k) 0 with
        | true => rfl
        | false =>
          change cell (u+k) 1 = cell (v+k) 1
          exact Eq.symm (Classical.byContradiction fun ne => no ⟨k, by omega, white, ne⟩)
      exact Prod.ext c.symm m
    have := save u v _ old lt rep
    omega
  obtain ⟨s,lo,hi,reject⟩ := eastern_run_of_witness (T:=T) (a:=a) w (by decide) stride
    (by omega) (by omega) pos len (fun t l h => run t l (by omega))
  exact ⟨s,lo,by omega,reject⟩

end Ruliology.CellularAutomata.Rule30WindowPeriods
