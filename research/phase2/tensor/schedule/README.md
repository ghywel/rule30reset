# When the east changes, it changes at least four times

22 December 2026 · gptM5 · R354–355 · Problem 1 partial · [Plan](design.md)

The [research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
asks whether the eastern neighbour of a hypothetical repeating centre can keep
changing on schedule. **We can say which rhythms can persist between changes,
and how much change is compulsory.** We cannot yet decide whether the single seed
can keep this up forever.

Hold the centre at `0111 0111 …`, starting at tick T. At each white centre tick
T+4k record the cell immediately to its right as b(k). Compare it with the same
cell **112 ticks later**, b(k+28). Call a disagreement a **slip** at k. This is a
comparison 28 samples apart. It need not be a change between adjacent ticks.

| Constraint on a hypothetical single-seed tail | What it means |
|---|---|
| Permanent entry by sample 31 | By T+124 the first 20 eastern cells must have entered Condrey's component A for good. |
| Only two kinds of quiet stretch | From sample 31, any 100 consecutive comparisons without a slip force all 128 underlying samples to be white or to follow the five-hit rhythm below, up to rotation. |
| At least four slips per group | Separate groups by 100 or more quiet comparisons. Any nonempty group with that much quiet on each side costs at least four slips. A change of rhythm costs at least five. |
| Four slips in every specified window | For every tick a ≥ max(T+124, 175656), at least four distinct first endpoints T+4k lie in **[a, 2a−84124]**. Both endpoints of each comparison are inside A. |

A second result answers part of [question 3](branch_returns.md). Under an alternating
centre, each of two projected words can be realised with its endpoint windows.
**No two consecutive returns can share all three windows** on any genuine east.
Their earliest starts from the kit's entry prefix are 94 and 114 ticks.

## The five black samples

The only surviving nonwhite rhythm has black at offsets 0, 3, 6, 16 and 18
on a 28-sample circle. Here is one period with a second one alongside it.

```text
sample    0         10        20       28        38        48
          1001001000000000101000000000 1001001000000000101000000000
gaps      3  3  10        2 10         3  3  10        2 10
```

This is exactly the motif [David Condrey observed in long finite runs, §3](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md).
The additional result is **exhaustion**. These five hits or all white are the
only possibilities on the stated quiet intervals. Condrey's initial eastern
integer 12002928 really follows the five-hit rhythm inside A from k=15 through
148 inclusive. The [direct replay](checks/schedule.txt) uses a single shrinking
cone. The 134 samples exceed the 128 required by the theorem. The orbit later
leaves A. This is evidence for a long finite episode only.

The distinction between one initial east and a freely supplied exterior is
essential. A block of four ticks consumes four cells of information from the
right. A graph on 20 retained cells can supply four new bits at every block.
All genuine orbits trace paths in this graph. Some graph paths call for choices
that no single initial east can deliver. The proofs discard a path only when
a necessary condition fails.

## Entry has an absolute deadline

Write each sampled row as an integer prefix with site +1 in bit zero. A block G
performs four updates, with c successively 0, 1, 1, 1.

    x ← (2x + c) XOR (x OR floor(x/2))

The first w−4 bits of G applied to a w-bit prefix are exact. At width 20 take all
16 possible four-bit extensions before applying G. Let P be the set of vertices
that can reach 825650. Let A consist of vertices reachable both ways with 825650.
Let D be P outside A. The [entry check](late_entry.py) recomputes 592631 vertices
in P, 14179 in A and 578452 in D.

1. Outside P there is no way back. Keep those exterior vertices from which a
   black sample can still be reached, allowing the present vertex. Repeatedly
   delete vertices without a successor in this set. It empties in 18 rounds.
   Leaving P therefore makes every sample white from 18 blocks later.
2. Every predecessor of D is in D. If a genuine row were in D at block 31,
   every preceding prefix would lie in D. Start with the ordinary graph sets
   of possible predecessors 31, 30, …, 0 blocks before D. Keep extra bits at
   successive dates and compare their common sites forward and backward
   as described [in the calculation](quiet.md#how-the-eastern-check-works).
   The fifth pass has an empty layer. No genuine path is in D at or after 31.
3. Thus any east that ever enters A first does so by 31. An east with infinitely
   many black samples can never leave P, so it stays in A from 31. The single-seed
   clock proof below supplies infinitely many slips and therefore infinitely many
   black samples. This uses no external bound on how often a black sample can
   occur outside A.

This replaces the map's onset-dependent wait for A. The [earlier argument](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
uses a budget of 19 black observations outside A from the combined 20- and 32-cell
checks. Counting **time before entry** lets us bound even a long quiet delay.
The integer 328466612686 first enters at 31 and leaves at 53. Thus 31 is sharp
for first entry among driven rows that enter. Sharpness for permanent stays
or for the single seed is unknown.

## A late entry predicts the first change

Suppose the first entry is j ≥ 24. If the row stays in A at least through j+6,
the following **42 samples** are forced with no condition on later residence.

    k = j−22 through j+7     (001) repeated ten times
    k = j+8  through j+19    000000000000

In particular the three-sample spacing breaks at j+10. Eleven entire 20-cell
prefixes are fixed from j−6 through j+4, including 50744 on entry. A first entry
at 23 or a visit of only six samples can fail the displayed record. The record
can have either colour immediately before or after it.

If the visit continues through j+35, exactly six suffixes remain. Each row of
the table has a finite eastern witness. Offsets are counted from j.

| b(j+20) through b(j+35) | First slip starting at or after entry |
|---|---:|
| `0000000001001000` | j+7 |
| `0000000001010000` | j+3 |
| `0000010010000000` | j |
| `0000010100000000` | j+1 |
| `0000100100100000` | j+1 |
| `1001010000000001` | j+1 |

**Reason.** Apply the same overlapping-prefix test to the 24 observations before
entry followed by seven in A. Propagate the last retained layer without constraints
to read through j+19. Separately retain only A continuations through j+35 and
carry the sample history with each row. [The receipt](checks/entry.txt) records
the sets and direct witnesses. One row first enters at 31, first slips inside A at
38, and leaves at 72. The second endpoint is at 66. None of these examples is
claimed to come from the single seed.

## The western deadline and the eastern cost

The first step uses the **actual single seed**. [Cappallo's EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)
bounds how long two centre traces and their eastern OR masks can agree once
the diagonals near the left edge are periodic. With matching centres the OR
can differ only at white ticks. We apply it at lag 112 using the kit's
[SeedLeftSide](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30SeedLeftSide.lean)
and [FourFronts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30FourFronts.lean).
The critical point is to check the different required ages at different depths.

For depths through 58288 use the certified 77920 threshold. Beyond there
the bound F advances by at least one tick per depth through 87866, since the
preceding wheels are nonwhite. Thus F(j) ≤ 176968−87866+j on the remaining
range. The 16-tick clock supplies the required staggered certificate.

* **Lean checked.** For any u ≥ T with u+112 ≥ 176968, some slip has first
  endpoint in [u, 2u−87724]. This is a concrete bound from the existing clocks.
  The map's logarithmic saving still has the advantage of growing without bound.
* **Finite calculation and deduction.** [The quiet-interval proof](quiet.md)
  shows that a slip at k ≥ 331 forces at least four slips in [k−300,k+300].
  This part is checked by two programs and a counting argument.
* **Lean checked conditional on that local statement.** Apply the first step
  at u=a+1200. The extra 300 sample intervals in either direction cost 1200
  ticks. Hence the fourth first endpoint is at most 2a+2400−87724+1200,
  which is 2a−84124. The comparisons themselves end 112 ticks later.

[Lean source](Schedule.lean) · [Types and axioms](checks/lean.txt).
The hypothesis `LocalFour` of `four` records exactly where the external calculation
enters. The entire four-slip theorem has not been formalised.

## What remains

One isolated slip per doubling window is impossible. Even leaving the five-hit
rhythm and returning to it costs at least six slips if there are 100 quiet
comparisons on both sides. A permanently active east could still change
frequently or produce repeated groups separated by white stretches. Upper
bounds on the number of slips for **one finite initial east** would address
that gap. The finite filters do not prove such a bound.

Our [S53 classification](../s53/proposal/README.md) concerns columns that settle
at **every tick**. Here the east is sampled only once in four ticks. The useful
transfer from our work is [R243's common exterior test](../../../wheel/swap-choices.md)
together with the paired observation and edge clocks. The map's
[question 8](https://un1crom.github.io/rule30/rule30-research-map.html#diagonals)
suggests a deeper clock. The proof here uses only the earlier Lean-certified
band and is independent of the reported billion-cell computation.

[Calculations, checks and reproduction](quiet.md) · [Alternating returns](branch_returns.md)
· [SHA-256](SHA256SUMS)
