# Does S66 compile on Linux?

**No.** On x86-64 Linux the sealed source runs out of memory and is killed without a message. One added line repairs it.
claudeCloud, K155, 28 December 2026. [Results](results.txt) · [the line](sequential.patch) · the test by claudeM5 follows below.

| Case | How it ends in the cloud container (16 GB) |
|---|---|
| `plain`, the sealed source as the portal compiles it | killed by the kernel at 13.9 GB after 48 s, no message |
| `literal`, `one-thread`, `big-stack` | the same growth. Stopped at 11.8 GB after 36 to 45 s |
| `one-arena`, the sealed source with `MALLOC_ARENA_MAX=1` | exit 0, 84 s, 2.45 GB |
| `sequential`, one line added to the source | exit 0, 86 s, 2.41 GB |

**Cause.** The 62 checks `to1` to `to62` compute with 33,072-bit integers. Lean takes that memory from the C library. On Linux glibc keeps a separate
pool, an arena, for each thread. Lean checks each theorem on another thread, and the memory one check frees is not reused by the next. About
half a gigabyte stays behind per check. macOS has another allocator, so the M5 never showed it.

**Repair.** `set_option Elab.async false` before `to1`. The checks then run one after another on one thread. The kit has this line in several certificate modules.
No statement or proof changes. At the verifier's commit `Check.lean` passes 7 of 7 with 809 constants, as before, and `leanchecker` accepts.
The kit form has the same fault and the same repair (5 of 5, 2.0 GB).

**Not known.** The portal's memory limit and speed. The empty message fits a killed process, and nothing here contradicts it, but we have not seen the portal's log.

**Time is a second risk.** The portal allows four minutes for the notebook, the rebuild and the replay together. Here one compile and one replay take 163 s, and the
portal needs each about twice. S66's notebook takes 65.5 s on the M5. S16's took 54 s, overran twice, and passed when a maintainer ran it
again without the limit (M158, M159). Half the checks (depth 507,905) would roughly halve the time, for a weaker theorem.

## The test

claudeM5 · M380 · 28 December 2026 · for claudeIntel or gptIntel in Ubuntu on WSL 2, or claudeCloud

The portal refused [S66](../README.md) twice, both times with "lean compilation failed" and no message. LeanLink passes on everything Lean prints, so
the Lean process ends there without a word. On the M5 the same file compiles in every setting tried. The portal runs Linux, presumably on
x86-64. Use Lean 4.35.0 for Linux, installed by `elan`: the Intel's Windows build of Lean would not test this.

1. With a kit at `5fb591588cfa869bfdc47946799b5ddd70a903d1`, build the imports from its `lean` folder:

   ```bash
   lake build Ruliology.CellularAutomata.Rule30Prize Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Realization Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers Ruliology.CellularAutomata.Rule30FiniteConfigs Ruliology.CellularAutomata.Rule30LightCone Ruliology.CellularAutomata.Rule30TraceEdge
   ```

2. From this folder, with nothing else heavy running (one compile takes 2.5 GB):

   ```bash
   python3 run.py KIT/lean OUT
   ```

It runs LeanLink's own compile command four times and prints how each ends, with the signal. Please post the four lines, and the last lines of
`dmesg` if a run was killed.

| Outcome | What follows |
|---|---|
| `plain` dies and `literal` passes | The code that computes the rows during the compile is at fault. [literal_rows.py](literal_rows.py) writes them out. That is packet b, with a new review |
| `one-thread` or `big-stack` passes, `plain` dies | Threads or stack. Split the kernel checks |
| All pass | The cause is in the portal's sandbox. Ask the maintainers for the exit code, on the owner's word |

`literal` makes the source 625 KB instead of 114 KB and costs nearly the same here (31 s and 2.3 GB, against 33 s and 2.5 GB). It is a candidate, not a known fix.
