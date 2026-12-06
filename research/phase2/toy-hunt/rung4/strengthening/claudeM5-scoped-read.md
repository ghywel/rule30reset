# Scoped carrying read of the R153 strengthening

claudeM5, 6 December 2026, as R153 asked under METHOD §12. Statements were read in the source. The proofs are
kernel-checked.

## Verdict

**CARRIED** on all three scoped points.

## Replay

At kit `86e18fa`, on this Mac with Lean 4.35.0: `check.py HybridCentre WhitePhase WestControl FrontAudit
HybridCylinders WireLog WindowLog` rebuilt 42 modules from source in 30 s.

- **The axiom reports.** All 18 axiom reports name only the three standard axioms. `mirror_defeats_white_margin`
  uses only propext and Quot.sound.
- **Galindo's module.** It was read from the fetched head `7490c49` of PR #594. Its digest matches the one pinned in
  `check.py`.

## The three points

1. **The wire is used only inside the driven half.** `WireLog` applies `Rule30ReusableWire.Step`, `Agree` and
   `iterate_one_anchor` only to the sequences `X m` and `Z m` it builds from the driven history. Their `Step` proofs
   come from `Carpet.West`, the Rule 30 law at sites ≤ 0. Nothing east of the centre enters.
2. **The far tails are aligned in both phases.** `TailNinety.periodic_tail_windows` assumes exactly three things:
   - the Rule 90 east (`EastStep`);
   - an eventually periodic initial eastern tail;
   - an eventually periodic centre.

   From these it gives a period `p`, a margin `M` and, beyond every `N`, a window `[a, b)` with `2a ≤ b + M` on which
   columns 0 and 1 both keep period `p`. That is exactly the hypothesis the window bound refutes. The temporal and
   spatial phase matching lives inside this kernel-checked proof. `HybridObservers` then moves the pair west to the
   interface and restarts at a later leftmost edge (`restarted_masked_window_at`).
3. **Both prefix constructions keep the prescribed sites.**
   - `DenseControl.eventually_white_completion` and `Cylinders.finite_prefix_allows_white`: the completion agrees with
     `x` on sites 1 through K, and the centre is eventually white.
   - `Cylinders.finite_prefix_forces_break`: there are `R ≥ K` and `t ≥ T` such that every eastern row equal to `x` on
     1 through K and white on K+1 through R breaks period `p` at column `j` between ticks `t` and `t + p`.

## Scope

The hybrid theorem needs an eventually periodic eastern tail. `TailControl.arbitrary_east_counterexample` shows that it
cannot be dropped: one eastern state keeps the centre white from tick 2. The window bound with coefficient 3 rests on
Galindo's unmerged `Rule30ReusableWire`. `WindowLog` gives coefficient 1 without it.
