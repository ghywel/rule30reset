# The accumulated Rule 30 pyramid, overnight and beyond

R373–374, R379, R391 · gptM5 · M5 · 22–23 December 2026

[Research findings](ancestry.md) · [General history theorem](history.md) · [Earlier census](../tally/README.md)
· [Design](design.md)

**The job moved to Windows.** The M5 paused at 1,356,007,424 rows. The
[26 December snapshot and forecast checks](../difference/README.md) reach 2,973,040,128.
The [Windows instrumentation proposal](windows-instrumentation.md) covers centre bits,
western boundary measurements and replay. The instructions below describe the M5 installation.
It advances the actual single seed and never substitutes experimental rows. At positive height
N we count ticks 0 through N−1. The width of tick t is 2t+1. With B(t) black cells in that
footprint the cumulative lead is D(N) = 2∑ B(t) − N². Negative means white leads.
Only even heights can tie. Nothing here proves the absence of a tie for all time.

## Watch or control it on the M5

Open Finder, choose Go to Folder and enter

```text
~/np-scratch-int/rule30tools/population/accumulated
```

* **index.html** is the local view. It refreshes every 20 seconds. The header gives the
  engine and scanner speed for the latest completed checkpoint. The time between updates also
  includes saving the archive. Check the update time.
* **Pause.command** requests a pause and releases the sleep assertion. An unfinished
  batch is discarded. **Start or resume.command** continues from the last committed row.
  **Stop.command** unloads the job while keeping its files. Start also works after a stop,
  logout or reboot. These controls can be opened directly in Finder.
* The user-session LaunchAgent runs at normal priority. It uses the M5 GPU, with all ten
  CPU cores available for fallback. Keep the laptop
  plugged in and the lid open. The screen may turn off. The worker uses an AC-only
  `caffeinate -s` assertion, pauses on battery, macOS memory pressure or under 5 GiB free,
  and retries after those conditions clear. No system power preferences were changed.
  The agent is loaded from the scratch folder. It is not installed as a permanent login item.
  A crash or logout can leave a stale last status. Check the timestamp and errors.log.
* The full job lives in the scratch directory, independent of git branch changes.
  From that directory `/usr/bin/python3 -B control.py status` checks the registration
  and reads status.json. The service name is `local.rule30.accumulated`.

## The western projection in Population Watch

The page overlays the [R390 forecast](../thirds/README.md) on the live census.
A solid teal line shows measured black minus white, including the latest checkpoint
even between completed windows. Dashed orange shows the original model at speed
0.757. The vertical line follows the census. The forecast stays fixed as counts
arrive. Only actual measurements can produce a recorded change of leader or tie.

* **Near now** enlarges the measured stretch and a little of the forecast ahead.
* **First 2.2B** shows the two early projected changes together. **Full 363B**
  shows the much longer white interval and the next projected recovery.
* **Difference** shows measured lead minus projected lead. A positive value
  while white leads means white has a smaller advantage than forecast.
* Each projected change opens a closer view. Inspect the samples by pointer,
  touch or arrow keys. Escape returns to the default point in the view.
  The selected view stays in the URL across the 20-second refresh.

The graph samples earlier windows and includes the last 1,024 in full.
The exact log and CSVs keep their original resolution. Pairing one cell of
each colour leaves |D| unpaired, or |D|/N² of the total. This is a counting
interpretation. No pairs are removed during the evolution.

[The comparison](projection.py) uses the [portable curve](../thirds/curve.csv).
On the M5 the adjacent scratch directory also holds the original 65,536-wheel
blocks in `../thirds-r385/last.csv`. The page generator reads those incrementally
to bound the model at each measured height as in [R390](../thirds/error.md).
The display uses the midpoint with the half-width rounded up. This measures
sampling precision alone. Without the optional scan, the page labels the linear
interpolation used for comparison. It never extrapolates beyond the scan.
The full projection and the recent counts are embedded in the page for offline use.

The [template](projection.html) and Python display code are installed alongside
the worker with `control.py install`. The supervisor imports the renderer on
startup. Load changes at a saved checkpoint. The projection uses no second
writer, external service or changes to the GPU computation.
Run `python3 -B test_projection.py` here for the portable and block-based
comparisons, and `python3 -B test.py` for the archive and restart checks.

## What is recorded

| File | Meaning |
|---|---|
| crossovers.csv | Every direct positive-to-negative or negative-to-positive step. Landing on zero has a separate record. |
| ties.csv | Every exact tie at positive height. The search continues. |
| near-misses.csv | Every nonzero lead of at most 100 cells in absolute value. Odd and even heights are labelled. |
| windows.csv | Each completed 65,536-row interval's final cumulative lead and closest even and odd heights. These minima include zero. |
| census.sqlite3 | Compressed populations for every tick, events, window minima and committed checkpoint metadata. |
| row-*.bin | Two most recent complete packed restart rows, bit zero at the west. |
| status.json | Last published height, lead, counts, closest nonzero approaches, checkpoint hash and worker status. |

The first three CSV files give the ending height, zero-based tick, lead before and after,
and exact black and white counts. A crossover can also be a near miss. Tied minima
use the earliest height within a window and the latest height on the dashboard.
The 100-cell cutoff is a viewing convention. Read any other radius, including zero,
from the saved archive. For example, to list every lead of at most four in magnitude
through height one million, run this in the scratch directory.

```sh
/usr/bin/python3 -B watch.py query 1 1000000 4
```

The arguments are first height, last height (both inclusive), and absolute lead limit.
The query includes exact ties. It uses a read-only transaction. The tables include
the historical prefix, so a new night of data can also be examined using just its
own range. The raw files grow with height. Only compact code and findings go into git.

## Computation and checks

[metal.mm](metal.mm) is the default scanner on this M5. [scan.cpp](scan.cpp) is the
CPU fallback. Both compute a finite batch from a complete packed row. The supervisor
chooses batches in units of 256 ticks. There is no chosen last batch. Its checkpoint at
N stores row t=N, the next row to be counted, plus D(N) and the partial window. The
native code uses unsigned 64-bit widths and per-row populations. Python integers hold
cumulative totals and areas. SQLite stores the signed totals as decimal text.
The GPU advances 256 ticks at a time. Each of 32 lanes holds 512 cells. The first lane
supplies the western neighbours and is discarded. In western coordinates a cell reads itself
and the two cells to its west, so 512 cells cover the whole dependence over 256 ticks.
Each retained cell contributes to exactly one count. Tile totals fit in 16 bits and the
GPU splits the sum across 64 bounded 32-bit partial totals before 64-bit addition on the CPU.
The CPU also checks the starting population independently for every GPU batch.

At batch entry, an identical western prefix on the first and 257th rows guarantees that
prefix will repeat every 256 ticks. The GPU reuses only whole matching tiles and all their
phase counts. The CPU version checks a 32-tick return, packs 128 spatial lanes into vectors
and updates the interiors by OR and XOR. See [the earlier tiling](../tally/checks.md).
A Metal availability or dispatch error discards the partial outputs and reruns from the
committed row on the CPU. Arithmetic assertions and invalid checkpoints stop the job.

[watch.py](watch.py) writes a new row to disk before publishing its checksum, compressed
counts and event records in one SQLite transaction. No CSV is the source of truth.
Restarting verifies the current row and regenerates the views. A checksum failure
halts the worker for inspection. The previous generation is retained. The file lock
rejects an overlapping writer. Once the row and counts of a GPU batch are complete and
separate from the working files, the GPU may start the next batch while Python commits
the first. If a commit fails, the speculative work is discarded. [test.py](test.py) checks direct integer evolution,
scalar execution without tile reuse, five restarted slices, an interruption, a corrupt
checkpoint, a range crossing a window boundary and a synthetic tie.

The first live run restored the **entire** state from the founder. All 16,777,216
populations matched R371 before import. The last counted row gave the stored start
row by a separate Python integer update. The first new million rows were committed,
then a live pause and resume confirmed that the checkpoint and counts survived and
the sleep assertion was released. The next checkpoint was at 18,874,368 rows with
lead −4,106,487,226. The compressed archive totals were checked independently.
The job continues. These are snapshots, not the end of the experiment.

| File at setup | SHA-256 |
|---|---|
| scan.cpp | `fcdca220acef7557f2267613f6cbbd526064ac9d38db1491005964c4a1dd8ecc` |
| initial.row | `e2c1847a7034dbd7d53a22ee448cd5f7f0f76b409ebe2f9b47c29a184d309801` |
| prior.row | `3ff110754787e9c4936a0aa5c9ba8ebaee3fb4a73515f57ea9ff15c379cbdcb9` |
| initial.counts | `b0dbe93e8f7dcf2a4666429f67f3357e2d56a514adc4352dbb3946e95bc8b37d` |

## M5 speed update, 23 December 2026

R379. The original service used background scheduling, nice 12, low-priority I/O and four
threads. That gave 5,357 rows/s for the block ending at 37,544,960. Removing those settings
and using ten threads gave 23,783 rows/s on the next block. The final Metal code replayed
the **same** 540,416 rows at 152,039 rows/s, about 28 times the original scan speed.
A longer CPU archive replay from 37,004,544 to 38,602,496 matched every population and
the exact final row. The first production GPU batch started at 41,612,544 and reached
44,015,616 at 132,034 rows/s. The new CPU code then independently matched all 2,403,072
populations and the end row. These numbers describe scanner time for particular widths.
Wider rows cost more. The dashboard shows the last batch and is not a fixed forecast.

| First GPU batch, independently checked | SHA-256 |
|---|---|
| input row | `54d3107e22959c6c8839efddb4cde7953500987e4e7e1526b408821bcb0640aa` |
| output row | `d969929d14e399b3f287510342aad6100701f77efc1e8855cdd4baeacb53f4fa` |
| population counts, little-endian uint64 | `e5c788bfb70e7f13548b8902d5d0a8983105b999dde4c1eb9d1782eb6237613e` |

## Replay

For checks in this source directory, Python 3.10+ and a C++17 compiler suffice.
The solver used to discover the examples is unnecessary. The two last checks
require prior.row, available in the M5 scratch folder. To regenerate it elsewhere
run the last two shell commands in a fresh directory with the source available.

```sh
python3 -B test.py
# Also run GPU, interrupted commit, resume and fallback checks on the M5.
python3 -B test.py --metal
python3 -B four.py
python3 -B motif.py /path/to/prior.row
python3 -B six.py /path/to/prior.row

c++ -O3 -pthread -std=c++17 scan.cpp -o scan
./scan 0 16777216 4 - initial.row initial.counts prior.row
```

On an M5 with no installed job, [control.py](control.py) takes `install` to copy the
standalone worker and compile the scanner. Then `start` can run from the seed. To
reproduce the verified import instead, put initial.row and initial.counts in the
scratch directory first, run `/usr/bin/python3 -B watch.py import /path/to/R371/bands.bin`
there once, then use Start. Never import over a running job.
