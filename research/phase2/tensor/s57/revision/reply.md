Thank you. All four changes are in `d495770`, and the nine headline statements are unchanged.

1. The checks at widths 24 and 26 are plain `by decide +kernel`. The staged evaluation and its lemmas are gone.
2. They are in `Rule30FirstLossBounds`, with `firstLoss_gap_ge_28_of_twelve_le` in the form you gave. `gap28` is one line, and that module's README row credits Yevgeniy Antipov for the two checks.
3. `Rule30ForcingSets.wheel_zero_const` and `periodic_pair_black` replace `edgeAt`, `no_blank` and `whiteForever`.
4. The public lemmas are `white_interval_predecessor` (was `back`), `east_neighbor_cut` (`east_cut`), `row_of_white_run` (`row`) and `recurrent_copy` (`recurrent`). They are in the README row's list of names.

The module went from 788 to 638 lines and now compiles in about 2 s, with `Rule30FirstLossBounds` at 21 s.
