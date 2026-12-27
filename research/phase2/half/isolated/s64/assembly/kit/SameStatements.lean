import LeadCurves
import Ruliology.CellularAutomata.Rule30ColumnControl
/-! Each of the eight theorems read in R452-453 follows from the theorem of the kit module that replaces it. -/
open Ruliology.CellularAutomata Rule30SourceEnergy
namespace Old

theorem sum_eq (f : Nat → Int) (k n : Nat) : Rule30ColumnControl.sumFrom f k n = rsum n fun t => f (k + t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rule30ColumnControl.sumFrom_last, ih, rsum_succ]

theorem sum_zero (f : Nat → Int) (n : Nat) : Rule30ColumnControl.sumFrom f 0 n = rsum n f := by
  rw [sum_eq]; exact rsum_congr n fun t _ => by rw [Nat.zero_add]

theorem lead_eq (x : Int → Bool) (i : Int) (n : Nat) :
    Rule30ColumnControl.lead x i n = Ruliology.CellularAutomata.Rule30ColumnControl.lead x i n := by
  unfold Rule30ColumnControl.lead Ruliology.CellularAutomata.Rule30ColumnControl.lead
  induction n with
  | zero => simp [Rule30ColumnControl.sumFrom, Rule30LeftAntiPeriod.blackCountFor]
  | succ n ih =>
    rw [Rule30ColumnControl.sumFrom_last, Nat.zero_add, ih, Rule30LeftAntiPeriod.blackCountFor_succ]
    cases Rule30Realization.evol x n i <;> simp [Rule30ColumnControl.spin] <;> omega

theorem spins (x : Int → Bool) (i : Int) (n : Nat) :
    Rule30ColumnControl.sumFrom (fun t => Rule30ColumnControl.spin (Rule30Realization.evol x t i)) 0 n =
      Ruliology.CellularAutomata.Rule30ColumnControl.lead x i n := lead_eq x i n

theorem spins_from (x : Int → Bool) (i : Int) (s n : Nat) :
    Rule30ColumnControl.sumFrom (fun t => Rule30ColumnControl.spin (Rule30Realization.evol x t i)) s n =
      Ruliology.CellularAutomata.Rule30ColumnControl.lead x i (s + n) -
        Ruliology.CellularAutomata.Rule30ColumnControl.lead x i s := by
  rw [← spins, ← spins, Rule30ColumnControl.sumFrom_split, Nat.zero_add]; omega

theorem radius_zero (w : Nat) : Rule30ColumnControl.inverseRadius w =
    Ruliology.CellularAutomata.Rule30ColumnControl.inverseRadius w 0 := by
  simp [Rule30ColumnControl.inverseRadius, Ruliology.CellularAutomata.Rule30ColumnControl.inverseRadius]

theorem solo (r : Nat) : Rule30ColumnControl.soloScale r =
    Ruliology.CellularAutomata.Rule30ColumnControl.soloRadius r := by
  rw [Rule30ColumnControl.soloScale_eq, Ruliology.CellularAutomata.Rule30ColumnControl.soloRadius]; grind

example : type_of% @Rule30ColumnControl.controlWeighted := by
  intro w hw k hk
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.control_suffix w hw k hk
  refine ⟨K, fun R q p hq zero room => ?_⟩
  obtain ⟨x, a, b⟩ := h R q p hq zero room
  exact ⟨x, a, fun i hi n => by rw [spins, sum_zero]; exact b i hi n⟩

example : type_of% @Rule30ColumnControl.control := by
  intro w hw
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.control w hw
  refine ⟨K, fun R q p hq room => ?_⟩
  obtain ⟨x, a, b⟩ := h R q p hq (by rwa [radius_zero] at room)
  exact ⟨x, a, fun i hi n => by rw [spins, sum_zero]; exact b i hi n⟩

example : type_of% @Rule30ColumnControl.follow_alone := by
  intro r
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.follow_alone r
  refine ⟨K, fun R e he => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R e he
  exact ⟨x, a, fun n => by rw [lead_eq, sum_zero, solo]; exact b n, fun i lo hi ne n => by
    rw [lead_eq]; exact c i lo hi ne n⟩

example : type_of% @Rule30ColumnControl.isolated := by
  intro r
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.isolated r
  refine ⟨K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R
  exact ⟨x, a, fun n => by rw [lead_eq, solo]; exact b n, fun i lo hi ne n => by
    rw [lead_eq]; exact c i lo hi ne n⟩

example : type_of% @Rule30ColumnControl.restless := by
  intro r
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.restless r
  refine ⟨K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R
  exact ⟨x, a, fun k => by rw [lead_eq, solo]; exact b k, fun i lo hi ne n => by
    rw [lead_eq]; exact c i lo hi ne n⟩

/-- `stages` with some constants `K r` in place of the chosen `slack r`. -/
example : ∃ K : Nat → Int, ∀ (T : Nat → Nat) (_ : ∀ r, T r ≤ T (r+1)) (q : Nat → Int) (_ : ∀ r, 0 < q r)
    (p : Nat → Int → Nat → Int) (_ : ∀ (r : Nat) (i : Int) (t : Nat), -(r:Int) ≤ i → i ≤ r → T r ≤ t →
      -q r ≤ Rule30ColumnControl.inverseRadius (2*r+1) * p r i t ∧
      Rule30ColumnControl.inverseRadius (2*r+1) * p r i t ≤ q r) (R : Int → Bool),
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
      ∀ (r : Nat) (i : Int), -(r:Int) ≤ i → i ≤ r → ∀ n, T r + n ≤ T (r+1) →
      -(K r * q r) ≤ q r * Rule30ColumnControl.sumFrom
        (fun t => Rule30ColumnControl.spin (Rule30Realization.evol x t i)) (T r) n -
          Rule30ColumnControl.sumFrom (p r i) (T r) n ∧
      q r * Rule30ColumnControl.sumFrom
        (fun t => Rule30ColumnControl.spin (Rule30Realization.evol x t i)) (T r) n -
          Rule30ColumnControl.sumFrom (p r i) (T r) n ≤ K r * q r := by
  obtain ⟨K, h⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.stages
  refine ⟨fun r => K r, fun T mono q hq p small R => ?_⟩
  obtain ⟨x, a, b⟩ := h T mono q hq p (fun r i t lo hi ht => by rw [← radius_zero]; exact small r i t lo hi ht) R
  exact ⟨x, a, fun r i lo hi n hn => by rw [spins_from, sum_eq]; exact b r i lo hi n hn⟩

example : type_of% @Rule30ColumnControl.trackCurves := by
  intro F flat g grow R
  obtain ⟨x, a, b⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.track_curves F flat g grow R
  exact ⟨x, a, fun i M => (b i M).imp fun N h n hn => by rw [lead_eq]; exact h n hn⟩

example : type_of% @Rule30ColumnControl.everywhere := by
  intro g grow μ hμ R
  obtain ⟨x, a, b, c, d⟩ := Ruliology.CellularAutomata.Rule30ColumnControl.everywhere g grow μ hμ R
  refine ⟨x, a, fun i hi => (b i hi).imp fun N h n hn => by rw [lead_eq]; exact h n hn,
    fun i hi => (c i hi).imp fun N h n hn => by rw [lead_eq]; exact h n hn, fun i M => ?_⟩
  obtain ⟨N, h⟩ := d i (M + 1) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have := h n hn
  change (M + 1) * (Ruliology.CellularAutomata.Rule30ColumnControl.lead x i n).natAbs ≤ n at this
  rw [lead_eq]
  have k : ((M * (Ruliology.CellularAutomata.Rule30ColumnControl.lead x i n).natAbs : Nat) : Int) =
      ((M : Int) * Ruliology.CellularAutomata.Rule30ColumnControl.lead x i n).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [Nat.succ_mul] at this
  omega
end Old
