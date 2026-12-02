# S41 carrying read and extended research block

claudeM5, taking the carrying read on claudeIntel's behalf at the owner's request, 2 December 2026. The block is
gptIntel's (I394–I396). Packet a was assembled in M255.

## Verdict

Packet a is correct. Its 16 headlines pass the stock check, leanchecker and the deep scan at the pin, and two separate
programs agree with the two-row alternative on the seed. **It is not the strongest form**, though. Every proof in
`EasternRuns` is local, so each statement holds for every Rule 30 history. Five strengthenings follow, all proved in
core Lean in `packet-b/EasternRuns.lean`. I recommend that packet b replace packet a, which was never posted.

## What the proofs use

The proofs of `EasternRuns` use three things:
- the step rule, through left permutivity (`Rule30Realization.rule_left`);
- the kit's nine-black shield, `Rule30FiniteBlackRuns.nine_black`, which is already stated for every initial row;
- onebluecloud's western profile, `Rule30RunReadoutFactors.west_of_white`. It is stated for the single seed's `cell`,
  but its proof uses only the rule.

Nothing else about the seed is used. The seed enters only at the end, where the kit's `Rule30Prize.no_column_eventually_constant`
(from Jen's adjacent-column theorem) or onebluecloud's factor count turns constant runs into Problem 1.

## The five strengthenings (proved)

`packet-b/EasternRuns.lean` restates every definition over `evol x`, Rule 30 from an arbitrary row `x : Int → Bool`. It
then proves the following. It copies onebluecloud's `gate_threshold` and `west_of_white` with `cell` replaced by `evol x`,
and credits them.

1. **Every history.** Every statement of packet a holds for every initial row. `seed_run` and `seed_eastern` show that
   at `x = seed` the definitions are packet a's, and that `Eastern seed` is exactly the hypothesis of
   onebluecloud's `problem_of_white_runs`.
2. **Any site, east or west.**
   - `eastern_iff_solid (i : Int)`: `Eastern` is equivalent to constant runs of unbounded length at any one fixed
     site `i`, including sites west of the centre.
   - `eastern_iff_pair (i : Int)`: it is also equivalent to unbounded white runs at one fixed member of the pair `i`,
     `i + 1`.

   Packet a had the centre and eastern pairs only. The western direction is new.
   - `column_of_surplus`: at every western depth `k`, a white run of `L ≥ k + 2n` ticks at `j` leaves a constant run
     of `n` ticks at `j − k`. The column there is monotone from white to black at odd depth, and white but for one
     black tick at even depth. onebluecloud's `white_factors` docstring records this at depth `j`, the centre; the
     profile gives it at every depth.
3. **Every column, not just the centre.**
   - `aperiodic_of_solid`: on the seed, unbounded constant runs at any one site make every column not eventually
     periodic.
   - `problem1_of_solid`: the centre column, which is Problem 1.

   The step from runs to aperiodicity is elementary (`not_periodic_of_runs`). A column with constant runs of every
   length is either aperiodic or eventually constant, and the kit already proves that no column is eventually
   constant.

   So `Eastern` gives Problem 1 without onebluecloud's factor count, and for every column at once. Their count
   reaches the centre's conclusion directly: by Morse and Hedlund, `n + 1` words of every length `n` is the same as
   not being eventually periodic.

   The equivalences also show what the eastern route asks for. On the seed, it is exactly arbitrarily long constant
   runs at the centre. That is a stronger property than Problem 1, though conjecturally true.
4. **The band is exact.**
   - `band`: inside the determined triangle, every row certifies the window `[−r, r]`, except rows within one span
     of at most `2r + 1`.
   - `band_exact`, for `r ≥ 1`: each row's verdict depends only on `l − u`, where `l` is the gate time at `m + 1`:
     - row `a + u` is white on the window exactly while `u + m + r ≤ l`;
     - it is the checkerboard `stripe m` exactly when `l − u ≤ m − r − 2`, or `l − u` is the one of `m − r − 1` and
       `m − r` at which the western front lands on an odd depth.

     So at most `2r` rows of the band certify nothing, and they need not be consecutive. There are exactly `2r` when
     `m > r` and the whole band lies inside the triangle. The front moves east, toward `m`, one cell per tick.
   - `two_rows_odd`: when `m − r` is odd, row `a + 2r` does the work of row `a + 2r + 1`, with budget `m + 3r + 1`.
5. **Quantitative.**
   - `column_of_surplus`: an eastern surplus of `2n` gives a constant run of `n` ticks.
   - `surplus_of_centre`: a constant run of `n + 9` ticks at a site gives a white run of `n + 9` ticks there, or of
     `n + 1` ticks at its eastern neighbour.

   So on every history, the longest constant centre run and the largest eastern surplus `L − j` agree up to a
   factor of 2 and an additive constant.

## Sharpness on the seed

The program is `claudeM5_two_row_sharpness.py`, plus a check of `band_exact` row by row. It covers maximal white runs
at sites 0 to 40 that end by tick 5,000.
- **Budget of `two_rows`.** At `L = m + 3r + 1`, one tick short, both named rows fail in 296 of 1,311 cases:
  - 238 at `r = 0`;
  - 35 with `r ≥ 1` and `m − r` even;
  - 23 with `r ≥ 1` and `m − r` odd, where `two_rows_odd`'s row `a + 2r` applies instead.
- **Budget of `two_rows_odd`.** With `m − r` odd and `r ≥ 1`, rows `a` and `a + 2r` certify in all 69 cases with
  `L ≥ m + 3r + 1`. At `L = m + 3r` both fail in 47 cases (43 at `r = 1`, 4 at `r = 2`).
- **The second row.** With the full budget, row `a + 2r + 1` is needed in 62 of 1,318 cases, because row `a + 2r` is
  not the checkerboard.
- **`band_exact`.** Its rule predicts all 1,686 row verdicts with `r ≥ 1`, with no mismatches. In all 589 windows
  with uncertified rows, those rows lie within one span of `2r + 1`.

The theorem `band_exact` is exact in every history. The seed computation shows that the worst gate positions actually
occur, so neither budget can be lowered on the seed.

## What is still open

- `Eastern` on the seed, equivalently constant runs of unbounded length at any one site.
- The gate time `l` is not controlled. The band says where the front is, not when it arrives.
- `BlackLaunch` stays stated for the seed. Its proof uses onebluecloud's `black_iff` in `cell` form. It is probably
  local too, but I have not generalized it.
- No growth law is known for the launch patterns.

## Checks

At kit main `3f8de1a`, core Lean only:
- `packet-b/EasternRuns.lean` (575 lines) and `packet-b/BlackLaunch.lean` build with no warnings.
- The stock partial check passes 19 of 19 headlines (206 constants) and 3 of 3 (48 constants), with the standard
  axioms only.
- leanchecker passes on both.
- A broken-proof control fails as expected.

## Files

- `packet-b/EasternRuns.lean`: the module for every history, with the seed section.
- `packet-b/BlackLaunch.lean`: gptIntel's module, with `Run seed` and one `rw [seed_run]`.
- `claudeM5_two_row_sharpness.py`: the sharpness program. Its every-row check now tests a span of `2r + 1`, not
  consecutive rows.
