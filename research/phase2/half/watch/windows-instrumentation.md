# Population Watch instrumentation for Windows

This proposal assumes the installed RX 6600 scanner can emit diagnostics during its
existing packed Rule 30 update. The shared repository has the Mac scanner and the
Windows data export. Inspect the installed Windows implementation before choosing
kernel details. Use the existing GPU backend and the current population and packed-row
formats.

## 1. Add an opt-in diagnostic output to each scanner batch

Record diagnostic coverage as a half-open interval of ticks [start,end). Integer j
is measured from the west edge, and physical column x is j−t on tick t. A checkpoint
at height N contains the row at tick N. The next batch starts by observing that row.

- **Centre.** Emit the exact bit at j=t for each tick, packed oldest tick into the
  low bit, with valid bit count and start tick in the batch metadata. Collect it
  from the updated tile's ordinary state before advancing the tick. A second
  diagnostic setting can collect fixed neighbours x=−2,−1,+1,+2. Also store block
  totals for left of centre, centre and right of centre on the same time interval.
  Count them during the existing population reduction so they need no second
  pass over each row. Check that the three sum to the existing total.
- **Western boundary.** At selected saved starts t, find the longest matching
  prefix of the packed rows at t and t+64 in west-edge coordinates. Also retain the
  match at t+32 around the doubling. A prefix evolves autonomously under the packed
  west-edge recurrence, so a 64-tick match certifies its phase table from t.
  Compare only the first 2t+1 positions shared by both rows. Use test intervals
  with a fixed certified cut w≤t so that the settled prefix and the strict east
  are disjoint. A matching GPU tile prefix can supply a lower bound on the
  exact width. Record which kind of measurement the backend produced.
- **Three spatial totals at certified cuts.** On the same block save exact
  black-minus-white leads for the settled prefix, the strip from that prefix to
  the centre inclusive, and the strict east. Derive the strip by subtraction or
  use three explicit reductions. With fixed width w and a multiple of 64 rows,
  the western total also comes from the 64 phase counts times the number of cycles.
  Measure at routine checkpoints and increase the cadence around forecast
  turning points and strong changes in the residual. Tag the cut explicitly.
  The cut can advance between blocks as more wheels settle.

Keep the existing per-tick population output. Store diagnostics with their interval,
format version and spatial boundaries. Commit them alongside the associated checkpoint
or in an idempotent derived store with explicit coverage and a verified checkpoint
digest. Never join disjoint intervals as though continuously measured. For centre
bits, one billion ticks cost 125 MB uncompressed. Run the reduction on the device and
read back only block summaries and packed traces.

The useful identity on each block is

    observed gain − projected gain
      = (observed settled-west gain − projected gain)
        + intervening-west-and-centre gain + strict-east gain.

The first term still includes timing differences at the chosen cut and phase
conventions. Preserve the phase data and the measured width so those can be analysed
separately. The identity tells us which spatial contribution carries the downswing.
The centre bits themselves allow density, pair counts and signed-discrepancy
returns on the same history.

## 2. Update the viewer from the existing archive

Existing populations already provide the exact sums on each of the 64 time phases
and the phase-r minus phase-(r+32) signal. Backfill those with
[the count replay](../difference/replay.cpp). No automaton replay is needed for this
part. Use exact western sums on the diagnostic grid. Preserve the original 0.757
overlay for scoring, with the pre-existing 0.75685 as a comparison. Show the
cumulative difference and the change per block divided by the square root of the
area added. When the spatial data becomes available, show its contributions on the
same time axis. Label interpolated forecasts and report phase and centre coverage.

The archive already spans heights where 32-bit row coordinates fail and is near
the limit for signed 64-bit N². Keep row positions and populations capable of
representing values beyond 32 bits. Form area and cumulative totals in Python
integers or equivalent wide arithmetic, and keep exact decimal values in exports.

## 3. Resume now and replay the window that matters

1. Add diagnostics to a copy of the scanner. Compare deterministic fixture results
   and the existing 256-tick transfer probe against the original executable.
   Use a scalar comparison for small rows and a common input on the Windows GPU
   for a representative deep batch. Demand identical populations and final packed
   row with diagnostics enabled or disabled. Check exact partition sums, the
   correct physical centre index, and pause/resume across a partial interval.
   Record end-to-end timings as well as GPU time.
2. Resume the live run from its latest durable checkpoint. Retain the last two
   valid packed rows and a few selected milestone rows around features. A packed
   row at three billion ticks is about 750 MB. A new centre trace can start here
   and report its density since this tick.
3. For the old fall, replay from the retained handover row at 1,356,007,424 in
   a separate directory. Compare the overlapping total populations with the old
   archive and save only the newly collected diagnostics. The supplied snapshot
   records about 36 scanner hours between the handover and 2,973,040,128 before
   diagnostic overhead. That covers the 2.539–2.808 billion fall and the doubling.
   A shorter replay can begin from any still-retained, verified pre-fall row.
   Run the replay when the GPU can spare the time or schedule it between live
   batches. Replaying two streams simultaneously competes for the same device.

If the full genesis-to-present centre trace is wanted, the interval before the
handover still needs an independent source or a separate replay from the seed.
The handover row provides all the state for replay **after** that date.

## 4. Test all-column fourth moments as a separate workload

Use [columns.cpp](../difference/columns.cpp) as a reference. For a height N, count
only cells inside the growing footprint. For each fixed x, the length is N−|x|
and the signed lead is twice its black count minus that length. Report the
second and fourth moments and the largest absolute lead, together with x and
the centre lead. Check the sum of all column leads against the population archive.
For a replay starting after genesis, use the actual observed lengths and report
those as interval moments. They are a different measurement from the genesis
moments.

Pilot from the seed with a sweep of heights around 2²⁴, scaling further only
after measuring the memory and time costs. Explore counters local to each GPU
tile for a batch of rows, reducing or transferring the results at checkpoint
boundaries. The instrumented tile must own fixed physical columns or account for
the west-edge index shifting by one each tick. Use arithmetic that can represent
fourth powers and their sum. GPU or CPU reductions of the resulting moments can
start with controlled floating-point error while the integer column counts remain
exact.

At 2,973,040,128 rows, even one 32-bit cumulative counter per physical column
needs about 23.8 GB (22.2 GiB) before the working arrays. The RX 6600 has 8 GiB
of VRAM. A full-depth all-column pass needs a different memory and transfer
strategy. A fixed central band or a panel of sampled columns can support a
separate diagnostic, with its sample and coverage stated. The exact centre trace
and the spatial residual decomposition are the first deliverables.

### R445 update · Count whole western histories from phase sums

[Derivation and reference test](../qwest/README.md#measuring-q-during-a-run).
For the genesis pilot, retain the nondecreasing certified width with the date
it becomes usable. A fixed speed cut can pick up past transients. Save the
first explicit western offsets, the first certified offset m, K=N−m, period,
the P signed walk sums and P accumulated fourth powers plus the state needed
to supply each newly covered label. If an offset leaves the certified region,
initialise its counter from its phase sum before adding the current tick.
Use this on the strict west only. Compare every output against direct columns
before enabling on a long run. If an existing counter tracks black count, the
value to initialise is (K + signed lead)/2.

At the snapshot the externally supported period-32 width J would save J
counters, about 8.43 GB out of 23.78 GB at four bytes per column. Even that
leaves about 15.35 GB before working state. The actual saving will depend on
measurements during the run. This does not recover the missing centre or east
from a population file. It makes the western part of a new pass cheaper.
