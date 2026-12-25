import WestTransfer

/-! Arithmetic of the positive-prefix test. The hypothesis ten_test
is the exact obligation discharged by the external graph enumeration.
It has not been certified by the Lean kernel. -/
namespace Ruliology.CellularAutomata.Rule30WestTransfer
open Rule30ResetDensity Rule30EveryKStatement

def PrefixTest (q cap B : Nat) : Prop := ∀ (s : Stream) (t n : Nat), n ≤ cap →
  (∀ j, 0 < j → j ≤ n → j < q * misses s.row t j) →
  n < cap ∧ q * misses s.row t n ≤ n + B

private theorem append (s : Stream) (t a b : Nat) :
    misses s.row t (a+b) = misses s.row t a + misses s.row (t+a) b := by
  classical
  induction b with
  | zero => rfl
  | succ b ih =>
    change misses s.row t (a+b) + (if Dry (s.row (t+(a+b))) then 1 else 0) =
      misses s.row t a + (misses s.row (t+a) b + (if Dry (s.row (t+a+b)) then 1 else 0))
    rw [ih,Nat.add_assoc,Nat.add_assoc t]

theorem restart_bound {q cap B : Nat} (h : PrefixTest q cap B) (s : Stream) (t n : Nat) :
    q * misses s.row t n ≤ n+B := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases cut : ∃ j, 0 < j ∧ j ≤ n ∧ q * misses s.row t j ≤ j
    · obtain ⟨j,hj,lo,small⟩ := cut
      have tail := ih (n-j) (by omega) (t+j)
      have eq := append s t j (n-j)
      rw [show j+(n-j)=n by omega] at eq
      rw [eq,Nat.mul_add]; omega
    · have positive (j : Nat) (hj : 0 < j) (le : j ≤ min cap n) : j < q * misses s.row t j :=
        Nat.lt_of_not_ge (fun e => cut ⟨j,hj,by omega,e⟩)
      obtain ⟨lt,bound⟩ := h s t (min cap n) (by omega) positive
      rwa [show min cap n=n by omega] at bound

abbrev ten_test := PrefixTest 10 60 45

theorem ten_west (h : ten_test) {d : Nat → Nat → Bool}
    (hd : Rule30AgedLeftDiagonals.Recurrence d) (h0 : d 0 0 = true)
    (clocks : Rule30RelaxedWindows.PrefixClocks d) (s n : Nat) :
    10 * misses (fun t i => d i t) s n ≤ n+45 :=
  transfer_bound hd h0 clocks s n 10 (n+45) (fun z => restart_bound h z 0 n)

/-- At least one phase in every 406 has room for nine scans, conditional
only on the 60-date right-stream test. -/
theorem nine_in_406 (h : ten_test) :
    ∃ u ≥ 9, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ t < 406, 9 ≤ phaseCapacity w (bandAt w v t) p := by
  obtain ⟨u,hu,H⟩ := capacity_bound_of 406 10 (406+45) (fun z => restart_bound h z 0 406) 9
  refine ⟨u,hu,fun w v p hw hv hp hc => ?_⟩
  have many := H w v p hw hv hp hc
  have must (P : Nat → Prop) (few : 10 * failures P 406 ≤ 9*(406+45)) :
      ∃ t < 406, P t := by
    classical
    apply Classical.byContradiction
    intro none
    have full (n : Nat) (hn : n ≤ 406) : failures P n = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have no : ¬ P n := fun e => none ⟨n,hn,e⟩
        change failures P n + (if P n then 0 else 1) = n+1
        simp [no,ih (by omega)]
    have := full 406 (by omega)
    omega
  exact must _ many
end Ruliology.CellularAutomata.Rule30WestTransfer

namespace Ruliology.CellularAutomata.Rule30WestTransfer
open Rule30ResetDensity Rule30EveryKStatement

/-- A chain starts at a dry date. Each added dry date is at most k ticks later. -/
inductive Chain (z : Stream) (k a : Nat) : Nat → Prop
  | first (h : Dry (z.row a)) : Chain z k a a
  | next {b c : Nat} (prior : Chain z k a b) (later : b < c)
      (near : c ≤ b+k) (h : Dry (z.row c)) : Chain z k a c

/-- Externally checked by the two bounded-gap searches. -/
def ChainTest (k span : Nat) : Prop :=
  ∀ z : Stream, ∀ a b, Chain z k a b → b+1 ≤ a+span

theorem runs_of_chains {k span : Nat} (hk : 0 < k) (test : ChainTest k span) (z : Stream) :
    ∃ t < span+k, ∀ i < k, ¬ Dry (z.row (t+i)) := by
  classical
  apply Classical.byContradiction
  intro bad
  have dry (t : Nat) (ht : t < span+k) : ∃ i < k, Dry (z.row (t+i)) := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨t,ht,fun i hi h => none ⟨i,hi,h⟩⟩
  obtain ⟨a,ha,h⟩ := dry 0 (by omega)
  rw [Nat.zero_add] at h
  have reach (n : Nat) : ∃ b ≥ n, Chain z k a b := by
    induction n with
    | zero => exact ⟨a,by omega,Chain.first h⟩
    | succ n ih =>
      obtain ⟨b,hb,hc⟩ := ih
      have bound := test z a b hc
      obtain ⟨i,hi,fresh⟩ := dry (b+1) (by omega)
      exact ⟨b+1+i,by omega,hc.next (by omega) (by omega) fresh⟩
  obtain ⟨b,hb,hc⟩ := reach (a+span)
  have := test z a b hc
  omega

theorem eleven_in_45 (h : ChainTest 11 34) :
    ∃ u ≥ 11, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ t < 45, 11 ≤ phaseCapacity w (bandAt w v t) p :=
  run_capacity_of (k:=11) (by decide) (runs_of_chains (by decide) h)
end Ruliology.CellularAutomata.Rule30WestTransfer
