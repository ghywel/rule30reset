import Ruliology.CellularAutomata.Rule30SettledBarrier
import Ruliology.CellularAutomata.Rule30AperiodicBand
import Ruliology.CellularAutomata.Rule30SeedLeftSide
open Ruliology.CellularAutomata Rule30Prize Rule30Diagonals
/-- What kit main already gives at the centre, from the single-pair obstruction at depth 87,866. -/
theorem kit_already {a L : Nat} (ha : 177578 ≤ a) (run : ∀ i, i < L → center (a+i) = false) : L + 87864 ≤ a := by
  have w (t : Nat) (ht : 177578 ≤ t) : D 87866 t = false :=
    (Rule30SeedLeftSide.seed_white_black_176968 (by omega)).1.2.2.2.2.2.2
  have h := Rule30SettledBarrier.white_run_bound_single_pair 87866 a L (by omega) (w a ha)
    (Rule30AperiodicBand.seed_D87868_early a ha) (w (a+1) (by omega))
    (Rule30AperiodicBand.seed_D87868_early (a+1) (by omega)) run
  omega
#print axioms kit_already
