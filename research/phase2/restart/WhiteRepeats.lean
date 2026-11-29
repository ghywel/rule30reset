import Ruliology.CellularAutomata.Rule30StripCertificates
import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! If three adjacent sites all avoid a second consecutive white, their readings
settle onto a five-cycle after at most one tick. The cell just east of them
evolves normally and can repeat either colour. Jen excludes the cycle on the singleton. -/

namespace PhaseTwo.WhiteRepeats

open Ruliology.CellularAutomata Rule30Jen Rule30StripCertificates

/-- One Rule 30 strip step with both boundary bits free, visiting a black
cell on at least one of the two rows at each of the first k sites. Bit zero is the west end. -/
def Step (w k : Nat) (r s : Fin (2^w)) : Prop :=
  (∃ a z : Bool, stripStep w a z r.val = s.val) ∧
  ∀ j : Fin k, (r.val.testBit j.val || s.val.testBit j.val) = true

instance (w k : Nat) (r s : Fin (2^w)) : Decidable (Step w k r s) := by
  unfold Step
  infer_instance

/-- States with rank below two have at most one further step. Every state of
rank two reaches the recurrent component on its first step along an infinite run. -/
private def rank (r : Fin 16) : Nat :=
  if r.val ∈ [2, 3, 4, 6, 7, 9, 12, 14] then 2 else if r.val=15 then 1 else 0

private def stable (r : Fin 16) : Prop := r.val ∈ [3, 4, 7, 9, 12, 14]

private instance (r : Fin 16) : Decidable (stable r) := by unfold stable; infer_instance

private theorem edge_rank : ∀ r s : Fin 16, Step 4 3 r s →
    rank r = 2 ∨ rank s < rank r := by decide +kernel

private theorem enter : ∀ r s : Fin 16, Step 4 3 r s →
    rank r = 2 → rank s = 2 → stable s := by decide +kernel

/-- The three observed bits evolve through the states 3, 4, 7, 1 and 6. -/
private def wave (r : Nat) : Nat :=
  match r with
  | 3 => 4 | 4 => 7 | 7 => 1 | 1 => 6 | _ => 3

private theorem wave_edge : ∀ r s : Fin 16, Step 4 3 r s →
    stable r → stable s → s.val % 8 = wave (r.val % 8) := by decide +kernel

private theorem wave_five : ∀ r : Fin 16, stable r →
    wave (wave (wave (wave (wave (r.val % 8))))) = r.val % 8 := by decide +kernel

/-- The one-tick allowance is sharp on a free four-strip. Start in state two
and then run forever around the indicated cycle from state seven. After five
steps the projected state is four, different from the starting value two. -/
theorem onset_control :
    Step 4 3 2 7 ∧ Step 4 3 7 9 ∧ Step 4 3 9 14 ∧ Step 4 3 14 3 ∧
    Step 4 3 3 12 ∧ Step 4 3 12 7 ∧ (2 : Nat) % 8 ≠ 12 % 8 := by decide +kernel

private theorem full_rank {x : Nat → Fin 16} (edge : ∀ t, Step 4 3 (x t) (x (t+1))) (t : Nat) :
    rank (x t) = 2 := by
  have cap : ∀ r : Fin 16, rank r ≤ 2 := by decide +kernel
  have h0 := edge_rank _ _ (edge t)
  have h1 := edge_rank _ _ (edge (t+1))
  have h := cap (x t)
  omega

/-- Starting one tick after white repeats cease on the three western sites,
their joint trace has period five. The fourth site can still vary. -/
theorem three_strip_wave {x : Nat → Fin 16} (edge : ∀ t, Step 4 3 (x t) (x (t+1))) (t : Nat) :
    (x (t+1+5)).val % 8 = (x (t+1)).val % 8 := by
  have inWave (n : Nat) : stable (x (n+1)) :=
    enter _ _ (edge n) (full_rank edge n) (full_rank edge (n+1))
  have next (n : Nat) : (x (n+1+1)).val % 8 = wave ((x (n+1)).val % 8) :=
    wave_edge _ _ (edge (n+1)) (inWave _) (inWave _)
  rw [next (t+4), next (t+3), next (t+2), next (t+1), next t, wave_five _ (inWave t)]

/-- At width three, a two-step cycle and a five-step cycle share state 1.
The choices of the two distinguished first steps are both repeatable. -/
theorem branching_at_three :
    Step 3 3 1 7 ∧ Step 3 3 7 1 ∧
    Step 3 3 1 6 ∧ Step 3 3 6 3 ∧ Step 3 3 3 4 ∧ Step 3 3 4 7 := by decide +kernel

private def physical (t : Nat) (i : Int) : Fin 16 :=
  ⟨encRow t (i-1) 4, (enc_encRow 4 t (i-1)).1⟩

private theorem physical_bit (t : Nat) (i : Int) (j : Fin 4) :
    (physical t i).val.testBit j.val = cell t (i+j.val) := by
  simpa [physical] using (enc_encRow 4 t (i-1)).2 j.val j.isLt

private theorem physical_step (t : Nat) (i : Int)
    (avoid : ∀ j : Fin 3, (cell t (i+j.val) || cell (t+1) (i+j.val)) = true) :
    Step 4 3 (physical t i) (physical (t+1) i) := by
  refine ⟨⟨cell t (i-1), cell t (i+4), ?_⟩, fun j => ?_⟩
  · have enc := enc_step (enc_encRow 4 t (i-1))
    simp only [Int.sub_add_cancel] at enc
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 4
    · have val := enc.2 k hk
      simp only [Int.sub_add_cancel] at val
      exact val.trans (physical_bit (t+1) i ⟨k,hk⟩).symm
    · have bound : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤k)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le enc.1 bound)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (physical (t+1) i).isLt bound)).symm
  · let a : Fin 4 := ⟨j.val,by have := j.isLt; omega⟩
    have atJ := avoid j
    rw [show (physical t i).val.testBit j.val = _ from physical_bit t i a,
      show (physical (t+1) i).val.testBit j.val = _ from physical_bit (t+1) i a]
    exact atJ

/-- Eight successive transitions without a repeated white at the three sites
force the physical rows at offsets one and six to agree on all three. -/
theorem eight_steps (T : Nat) (i : Int)
    (avoid : ∀ n, n<8 → ∀ j : Fin 3,
      (cell (T+n) (i+j.val) || cell (T+n+1) (i+j.val)) = true)
    (j : Fin 3) : cell (T+6) (i+j.val) = cell (T+1) (i+j.val) := by
  let x (n : Nat) := physical (T+n) i
  have legal (n : Nat) (hn : n<8) : Step 4 3 (x n) (x (n+1)) :=
    physical_step _ _ (avoid n hn)
  have can (n : Nat) (hn : n≤6) : rank (x n)=2 := by
    have cap : ∀ r : Fin 16, rank r ≤ 2 := by decide +kernel
    have h0 := edge_rank _ _ (legal n (by omega))
    have h1 := edge_rank _ _ (legal (n+1) (by omega))
    have h := cap (x n)
    omega
  have inWave (n : Nat) (hn : n<6) : stable (x (n+1)) :=
    enter _ _ (legal n (by omega)) (can n (by omega)) (can (n+1) (by omega))
  have next (n : Nat) (hn : n<5) : (x (n+1+1)).val % 8 = wave ((x (n+1)).val % 8) :=
    wave_edge _ _ (legal (n+1) (by omega)) (inWave n (by omega)) (inWave (n+1) (by omega))
  have eq : (x 6).val % 8 = (x 1).val % 8 := by
    rw [next 4 (by decide),next 3 (by decide),next 2 (by decide),next 1 (by decide),
      next 0 (by decide),wave_five _ (inWave 0 (by decide))]
  have low (n : Nat) : ((x n).val % 8).testBit j.val = cell (T+n) (i+j.val) := by
    change ((x n).val % 2^3).testBit j.val = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
    exact physical_bit _ _ ⟨j.val,by have := j.isLt; omega⟩
  rw [←low 6, ←low 1, eq]

/-- Some site in every three-cell interval of the singleton has a temporal white
pair after every cutoff. -/
theorem cofinal_white_pair_in_three (i : Int) :
    ∃ j : Fin 3, ∀ B, ∃ t, B≤t ∧ cell t (i+j.val)=false ∧ cell (t+1) (i+j.val)=false := by
  classical
  apply Classical.byContradiction
  intro absent
  have limits (j : Fin 3) : ∃ B, ∀ t, B≤t →
      (cell t (i+j.val) || cell (t+1) (i+j.val))=true := by
    have no : ¬ ∀ B, ∃ t, B≤t ∧ cell t (i+j.val)=false ∧ cell (t+1) (i+j.val)=false :=
      fun h => absent ⟨j,h⟩
    obtain ⟨B,h⟩ := Classical.not_forall.mp no
    refine ⟨B,fun t ht => ?_⟩
    cases a : cell t (i+j.val) <;> cases b : cell (t+1) (i+j.val) <;> try rfl
    exact (h ⟨t,ht,a,b⟩).elim
  let stop (j : Fin 3) := Classical.choose (limits j)
  let T := stop 0 + stop 1 + stop 2
  have late (j : Fin 3) : stop j ≤ T := by
    have three : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases three j with rfl|rfl|rfl <;> dsimp only [T] <;> omega
  let x (n : Nat) := physical (T+n) i
  have steps (n : Nat) : Step 4 3 (x n) (x (n+1)) := by
    apply physical_step
    intro j
    exact (Classical.choose_spec (limits j)) _ (Nat.le_trans (late j) (by omega))
  have periodic (j : Fin 3) : EventuallyPeriodic (fun t => cell t (i+j.val)) := by
    refine ⟨T+1,5,by decide,fun t ht => ?_⟩
    let n := t-(T+1)
    have time : T+(n+1)=t := by dsimp [n]; omega
    have eq := congrArg (fun r : Nat => r.testBit j.val) (three_strip_wave steps n)
    have low (s : Nat) : ((x s).val % 8).testBit j.val = cell (T+s) (i+j.val) := by
      change ((x s).val % 2^3).testBit j.val = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
      exact physical_bit (T+s) i ⟨j.val,by have := j.isLt; omega⟩
    change ((x (n+1+5)).val % 8).testBit j.val = ((x (n+1)).val % 8).testBit j.val at eq
    rw [low,low,time,show T+(n+1+5)=t+5 by omega] at eq
    exact eq
  exact not_adjacent i (by simpa using periodic 0) (by simpa using periodic 1)

/-- Locate the black at the start of a white run of length at least two. -/
private theorem start_of_white_run (f : Nat → Bool) (s : Nat) (black : f s=true) (n : Nat)
    (last : f (s+n)=false) (after : f (s+n+1)=false) :
    ∃ t, s≤t ∧ f t=true ∧ f (t+1)=false ∧ f (t+2)=false := by
  induction n with
  | zero => simp [black] at last
  | succ n ih =>
    cases h : f (s+n) with
    | false => exact ih h last
    | true => exact ⟨s+n,by omega,h,last,after⟩

/-- Thus, on a fixed site in every three, infinitely many black restarts first
break their proposed clock at precisely depth two. -/
theorem cofinal_depth_two_in_three (i : Int) :
    ∃ j : Fin 3, ∀ B, ∃ t, B≤t ∧ cell t (i+j.val)=true ∧
      cell (t+1) (i+j.val)=false ∧ cell (t+2) (i+j.val)=false := by
  obtain ⟨j, often⟩ := cofinal_white_pair_in_three i
  refine ⟨j, fun B => ?_⟩
  have black : ∃ s, B≤s ∧ cell s (i+j.val)=true := by
    apply Classical.byContradiction
    intro none
    apply Rule30FiniteConfigs.no_column_eventually_constant (x:=Rule30Realization.seed) (lo:=0)
      rfl (fun p hp => by simp [Rule30Realization.seed]; omega) (i+j.val)
    refine ⟨B,false,fun s hs => ?_⟩
    rw [Rule30Realization.evol_seed]
    cases h : cell s (i+j.val)
    · rfl
    · exact (none ⟨s,hs,h⟩).elim
  obtain ⟨s, late, hb⟩ := black
  obtain ⟨v, hv, atV, atNext⟩ := often s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨t, ht, hit⟩ := start_of_white_run (fun t => cell t (i+j.val)) s hb n atV atNext
  exact ⟨t,by omega,hit⟩

end PhaseTwo.WhiteRepeats
