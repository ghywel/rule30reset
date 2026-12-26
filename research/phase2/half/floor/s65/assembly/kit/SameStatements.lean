import CutM368
import Ruliology.CellularAutomata.Rule30BulkLowerDensity
/-! Each theorem of the module read in M368 follows, by definition unfolding only, from the theorem that replaces it. -/
open Ruliology.CellularAutomata
example : type_of% @CutM368.bulk_lower_no_white_run_local := @Rule30BulkLowerDensity.bulk_lower_no_white_run
example : type_of% @CutM368.altZ_no_two_whites := @Rule30BulkLowerDensity.checkerRow_no_two_whites
example : type_of% @CutM368.altZ_attains := @Rule30BulkLowerDensity.checkerRow_attains
example : type_of% @CutM368.bulk_lower_asymptotic_local := @Rule30BulkLowerDensity.bulk_lower_of_black_mass
example : type_of% @CutM368.bulk_lower_no_six_whites_local := @Rule30BulkLowerDensity.bulk_lower_no_six_whites
example : type_of% @CutM368.wave25_no_six_whites := @Rule30BulkLowerDensity.wave25_no_six_whites
example : type_of% @CutM368.wave25_attains := @Rule30BulkLowerDensity.wave25_attains
example : type_of% @CutM368.bulk_lower_no_eight_whites_local := @Rule30BulkLowerDensity.bulk_lower_no_eight_whites
example : type_of% @CutM368.ether7_no_seven_whites := @Rule30BulkLowerDensity.ether7_no_seven_whites
example : type_of% @CutM368.ether7_attains := @Rule30BulkLowerDensity.ether7_attains
example : type_of% @CutM368.ring23_period := @Rule30BulkLowerDensity.ring23_period
example : type_of% @CutM368.ring23_no_eleven_whites := @Rule30BulkLowerDensity.ring23_no_eleven_whites
example : type_of% @CutM368.ring23_attains := @Rule30BulkLowerDensity.ring23_attains
example : type_of% @CutM368.paired_columns_bulk_lower_all := @Rule30BulkLowerDensity.paired_columns_bulk_lower
example : type_of% @CutM368.paired_columns_period_le_three_bulk_lower := @Rule30BulkLowerDensity.paired_columns_period_le_three
example : type_of% @CutM368.paired_columns_period_four_bulk_lower := @Rule30BulkLowerDensity.paired_columns_period_four
example : type_of% @CutM368.settled_strip_bulk_lower_all := @Rule30BulkLowerDensity.settled_strip_bulk_lower
