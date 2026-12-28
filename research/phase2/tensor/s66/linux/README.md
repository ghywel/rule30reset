# Does S66 compile on Linux?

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
