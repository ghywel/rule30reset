# Running the western demand search

On the M5 run the following in this directory. The driver uses Xcode's
Swift and C++ compilers, uv, Python 3.12, NumPy 2.2.6 and coremltools 9.0.
It writes the environment, traces, compiled binaries and trained models
outside the checkout. The Swift plan inspector needs macOS 14.4 or later.

```sh
./run.sh
D="${WEST_ANE_DIR:-$HOME/.local/share/rule30/west-ane-r306}"
"$D/venv/bin/python" trial.py "$D" 4862764
"$D/venv/bin/python" trial.py "$D" 7572028 --onset 5010862
"$D/venv/bin/python" trial.py "$D" 795569 --prefix 1048576
"$D/venv/bin/python" trial.py "$D" 6377012 --prefix 12583169
```

The first case fools the history model. The second fails immediately.
The third compares both models with the exact local row.
The fourth is unresolved. The prefix argument counts colours starting
at tick zero. The default is 12,582,912. If no onset is supplied, the
program uses the earliest start consistent with the prefix for this lag.
A specified start that already failed gets an exact rejection immediately.

Use `./run.sh --max-new-shards 2` to process at most two new evaluation
chunks, then `./run.sh` to finish. The 94 chunks are written atomically,
keyed by code, data, model files and library versions. A completed
rerun reuses them and repeats the benchmark. The initial row generation
restarts from scratch if interrupted. Existing checked inputs and models
are reused. For a clean training run choose a fresh absolute directory
in `WEST_ANE_DIR`. No service is installed.

## Checks

* [rows.cpp](rows.cpp) computes 1,048,576 nine-site windows directly
  from the seed. [tile.cpp](../returning/tile.cpp) independently generates
  12,583,168 lines of centre, west, east, LF. The driver verifies the two
  file digests. [hunt.py](hunt.py) compares all overlapping columns and
  checks the four-step rule throughout the shorter file.
* [verify.py](verify.py) checks direct inversion and forward evolution of
  all 2,047 histories starting black through length 11, the R299 example
  and 128 random pairs of 64-bit western words.
* [zprofile.cpp](zprofile.cpp) checks 90,114 individual lag profiles by
  spelling out every candidate on all 8,190 nonempty binary traces through
  length 12. [check_zprofile.py](check_zprofile.py) independently uses
  substring search, rotation tests and literal repetition on the long data.
* [check_groups.cpp](check_groups.cpp) sorts cyclic 64-bit predictions
  without the lag sieve, checks equality by direct comparison with the
  greatest common divisor block and verifies the 19, 44 and 23 cutoffs.
  Compile with assertions enabled. The driver compares the reports with
  the committed outputs.
* [models.py](models.py) trains and exports the models. The training arrays
  are hashed in [fitting.json](fitting.json). The original run and a fresh
  environment gave identical weights and counts. Package IDs, timings,
  hardware scheduling and near-threshold scores can vary.

The trace model uses FP16 input shape (1,32,1,8192), oldest first, and
the row model uses (1,9,1,8192), west first. History inputs are white −1
and black +1. The intended colours use the opposite signs in (1,4,1,8192).
The final axis indexes separate trials. Use `$D/plan` with either
`$D/models/trace.mlpackage` or `$D/models/cone.mlpackage` to see the
current device plan. Add `--cpu` for its CPU-only counterpart.

## Larger exact runs

The expensive part is generating new rows. For other lengths the
standalone exact tools work independently of the training split. For
example, after the driver has made the directory and the profiler, this
bounded run uses two workers for 2²⁴ ticks and tests two earlier cutoffs.
The generator accepts positive multiples of 256 through 2²⁶. Work grows
roughly quadratically in the tick count.

```sh
c++ -std=c++17 -O3 -pthread ../returning/tile.cpp -o "$D/tile"
nice -n 12 "$D/tile" 16777216 2 > "$D/long.cols"
"$D/zprofile" "$D/long.cols" 12582912 12583169 16777216
"$D/zprofile" --groups "$D/long.cols" 16777216
```

The group table stops at the first singleton depth or 63, whichever
comes first. If the last maximum exceeds one, the test did not establish
a singleton depth. The profile reports zero-based first black distances
after earlier snapshots. “Censored” means that the file ended before the
candidate failed. The profile and group commands use only centre bits.
The extra final-row test in the fixed experiment is separate.
