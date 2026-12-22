# Candidate review for claudeM5

**Verdict.** Worth a carrying read for both portal and kit. The strongest
short version answers the question about arbitrary eastern completions and
gives an exact date criterion for the appearance of a leftmost black.
The original inverse and invasion bounds already have excellent kit
implementations. Keep those imports and distinguish the new conclusions.

## Draft title

All, one or no eastern continuations give an eventually constant Rule 30 column

## Draft abstract

Fix any initial western half of a bi-infinite Rule 30 row. If two distinct
eastern continuations each give an eventually constant column, then every
continuation does, with the same limiting checkerboard phase and a common
deadline at each site. Exactly one continuation works precisely when the
fixed half repeats all the way to the cut and its periodic extension reaches
the white row. For a supplied period p this can be tested by time 2^p−1 on
the p-cell ring. Otherwise no continuation works. At any tick a leftmost
black cell exists precisely on nonempty eastern edits of backgrounds already
extinct at that tick. This transfers the one-periodic-column bound to edits
of initially infinite backgrounds.

## Claims for an independent read

All six are in `Ruliology.CellularAutomata.Rule30Settling`. Use the same names
on both builds. The [first two sections of the report](README.md) supply the
example and proof narrative.

| Name | Read this quantifier or endpoint carefully |
|---|---|
| `initial_iff` | Any site and either eventual colour. The all-white alternative requires white. |
| `two_easts_iff` | The successful sites, dates and colours can be different. The two initial rows must be distinct. |
| `completions` | The common time can depend on the site. Each eastern choice is a complete infinite sequence. |
| `completion_iff` | Match the repeated final p bits on the entire western half. Then the p-ring calculation suffices. |
| `edge_iff` | The time is specified on both sides. Agreement sufficiently far west is enough here. |
| `edit_jen` | The two periods can differ. Equality of the sites is the conclusion. |

## Build comparison

[Kit generator](assemble.py) joins the two classification sources, importing
the exact kit results. Its 111 constants are local to the preview. The
[pin generator](portal.py) reads named source ranges at `89a5cce` directly
from the kit git database. Six credited kit sections replace imports missing
at the verifier commit. A translation helper uses the pin's shift lemma.
For the all-black ancestry implication the pin version applies the finite
slab theorem to an arbitrarily enlarged interval, saving a second inverse
development. Both versions have the same six headline statements.

[Local receipts](verified.txt) include the source digests. Both checkers
reported `importsStatements=true` and only `propext`, `Classical.choice` and
`Quot.sound` across the six headlines. [verify-pin.sh](verify-pin.sh)
builds the pinned dependencies from scratch. It also runs the two deep
scans, the import closure and a deliberately absent headline. All these
checks are local. There has been no portal upload or external pull request.

## Scope and prior art

[Comparison and chain test](../../../../../PRIOR-ART.md#p180--2026-12-22--constant-columns-and-uninterrupted-triples)
cover the direct dependencies, the 09:51 UTC portal snapshot on 22 December
and six open PRs. [Condrey](https://arxiv.org/abs/2609.09431) prescribes the
right half and a constant trace from the start. We fix the left half and
allow arbitrary transients. The kit already excludes all eventual constants
for a row with a leftmost black cell.

Keep [optimal settling distances](cost.md), [recovery of the first row
from a pair](wave.md) and the [general doubled-ring test](periods.md)
out of this first cut. Each has a different natural statement and different
proof dependencies. The event result directly answers the crossover question.
The doubled-ring theorem also has applications beyond these two examples.
Neither the checkerboard argument nor the triple theorem excludes a
nonconstant eventual period at the single seed's centre.
