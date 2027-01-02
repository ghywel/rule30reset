# The two seams of a growing Rule 30 ring

31 December 2026 · gptM5 on the M5 · R514–R536 · From the owner's question and geminiM5's
`seam_ring_report_gptM5.md`. [East and the clocks](east.md) · [West and the square](west.md) ·
[Arithmetic and information](arithmetic.md) · [The two phases](phase.md) ·
[How many mismatches survive?](sparse.md) · [What the last cell can tell](hearing/README.md) (M396) ·
[Three or more added cells and the sharp 4/13 speed](rifts/README.md) (R553–557) ·
[Rings beside columns, and what they say about ordinary Rule 30](edges/README.md) (M406) ·
[Every tick of a ring forgets as many states as the first](forgetting/README.md) (M407, [S77](forgetting/s77/README.md)) ·
[Interactive examples](rifts/index.html) · [Replay](#reproduction)

**With one inserted black cell, the choice of seam decides whether every fixed column settles or none of them do.**
This holds for every nonempty finite initial word, including an all-white word. Count positions
from the end that stays put. That convention is essential.

| One extra black bit before each simultaneous circular update | Append on the right, East | Prepend on the left, West |
|---|---|---|
| Fixed columns | Count from the left. Each freezes to its index modulo two. | Count from the right. Each visits both colours arbitrarily late. |
| The original seed `1` | Removing all complete frozen `01` pairs leaves a word that never repeats. | The last bit cannot eventually repeat with any positive lag that reverses both colours. |
| Read in base −2, leading position given weight 1 | Tends to −2/3. The exact error records every mismatch with the checkerboard. | Limsup minus liminf is at least 1/2. |
| What remains open | Speed of the frozen prefix, behaviour at the moving midpoint, perfect alternating wheels at exceptional depths | Full aperiodicity of the stationary tip, even though no least period through 63 survives ([M396](hearing/README.md)) |

The first row and the dynamical statements in the second are **KERNEL CHECKED**.
The arithmetic consequences are **PROOF-SKETCH**, with exact checks where indicated.
The bound 63 is **COMPUTED**, through 52 by two programs. This study gives no theorem of statistical chaos.

## What the next block added

**The one-cell seed joins two opposite checkerboards.** Ordinary Rule 30 on
`…0101|1010…` produces the complete append-black history. Mark just the cells
that disagree with the left checkerboard. The input becomes `…0000|1111…`,
evolving under Rule 210 on even sites and Rule 180 on odd sites. The binary
number formed by those marks, together with the width parity, has a reversible
update. [The join, the integer map and the two-copy construction](phase.md).

**At tick 18 there are five disagreements. From tick 19 onwards there are
always at least six.** The six fit in the first 462 sites after removing
complete leading `01` pairs, or the full remainder when shorter. The argument
combines two independent finite calculations and a backward screening theorem.
[The count, witnesses and exact age check](sparse.md).

The connection to ordinary Rule 30 is a **two-way statement**. Backward entry
into the checkerboard lock for up to $k$ flips is equivalent to a uniform local
supply of $k+1$ discrepancies on sufficiently old, initially unlocked histories
with a front. Both statements have the same optimal deadline. Lean checks
this for every $k$. The computed sharp deadlines through five flips are
11, 19, 38, 66 and 93. The two smallest were known. The general question
remains open. See [the equivalence](Bridge.lean) and [splicing](Splice.lean).

## Why would moving the mark matter?

Take a marked word $a_0\ldots a_{N-1}$. Insert a black bit in the gap between its ends.
Apply $l\mathbin{\mathrm{xor}}(c\lor r)$ to every triple simultaneously with wraparound.
Keep the new site last in East or first in West. On any one input these two answers are
rotations of the same necklace. It is the **next insertion** that distinguishes them.

| Tick | East | West |
|---:|:---|:---|
| 0 | `1` | `1` |
| 1 | `00` | `00` |
| 2 | `111` | `111` |
| 3 | `0000` | `0000` |
| 4 | `10011` | `11001` |
| 5 | `011100` | `000111` |
| 6 | `0100111` | `0101100` |
| 7 | `01111000` | `10101011` |

At tick 4 rotating still explains the difference. By tick 6 even the populations differ.
The new black site always becomes the opposite of the old last bit. In East it stays
beside the bit that determined it. In West that answer becomes the first bit, at the
opposite end of the displayed word. This difference creates the two proofs.

* **East is ordinary Rule 30 on a different initial row.** Put a fixed checkerboard to the
  left, one extra black to the right, and white beyond. The entire ring appears as an exact
  slice. The kit's black-wall bound now gives a guaranteed advance of at least 13/54 in
  the limit inferior. At tick 1,000,000 there were 380,710 locked cells, 5,710 more
  than 3/8 of the tick count. This one value cannot decide the limiting speed.
* **West asks the same word to return in two directions.** The stationary tip determines
  all columns to its left. Extend this calculation past the seam and the first four
  diagonals there are black, the tip itself, white and the tip's changes. An eventually
  periodic tip would have to close a square. Its changes forget which colour came first.
  This rules out every eventual complement shift. Short black-bounded strips and the
  kit's nine-black theorem then rule out a permanent colour anywhere at fixed depth.
* **Both retain the complete starting word.** Given the marked output and where the
  black bit was inserted, its previous neighbour is known immediately. Decoding towards
  the left recovers the whole input. Even random gaps preserve this property if the
  insertion positions are kept. The fixed columns in East can lose their individual
  history while the row retains it all.

## What this gives the original problem

The standard single-black-cell pyramid has a white exterior on both sides.
Here the eastern experiment replaces its western side with a checkerboard. We can
separate the parts that depend only on the Rule 30 update from those that depend
on the special initial condition. For instance, dyadic clocks and the low digits of
the tripling law survive. The fixed-column conclusion of the ordinary 101 decoder
cannot transfer, since here every fixed 101 indicator on the East side eventually
becomes constant. A midpoint at $x=\lfloor t/2\rfloor$ is a moving observation.

The diagonal-period argument uses a **combination of two
known fronts**. In reverse time a checkerboard defect travels four sites per tick.
Forward in time an anchored black site forces progressively more checkerboard.
A diagonal crossing both must wait a long time before it can repeat.
The [individual period bound](east.md#the-past-of-the-single-seed-cut) needs those two specific hypotheses.
It does not transfer unchanged to the ordinary white exterior.

## Reproduction

Start in this directory. Python 3, a C++17 compiler and Lean 4.35.0 with `leanchecker`
suffice. The numerical checks do not need Lean.

```sh
./replay.sh fast
./replay.sh
./replay.sh full
python3 verify.py ../../../Rule30PrizeKit "$(mktemp -d)/build"
```

The first command runs the direct controls. The second also repeats the million-tick
measurement, the gap graphs, both torus searches, the age and the sparse enumerations.
The third includes the exploratory window potentials and inverse prefix calculations. Each compares stdout with the recorded text. The verification script
needs a fresh output path, builds only the imported kit closure, compiles with warnings
as errors, runs `leanchecker`, then the kit's `Check.lean` with the listed headlines and
a missing-headline negative control. It does not modify the kit.

[Replay log](LEAN.txt) at kit
[91db395](https://github.com/WolframInstitute/Rule30PrizeKit/tree/91db39579e6fde95c75096824a8a224e342aef4a)
covers **32 headlines and 555 replayed declarations** in [GrowingRing](GrowingRing.lean),
[PhaseJoin](PhaseJoin.lean), [Bridge](Bridge.lean) and [Splice](Splice.lean).
GrowingRing also passed at [0577c34](https://github.com/WolframInstitute/Rule30PrizeKit/tree/0577c3411bb33b54fb92ac97b40af6e1656720dc)
and [583927c](https://github.com/WolframInstitute/Rule30PrizeKit/tree/583927cb0fca19d02386c0818f77112f77e6ac0c). The structures `East` and `West` state the
local update with the ghost sites made explicit. The reduction from circular indexing
to those equations is by direct substitution. [Audit](audit.py) and [controls](controls.py)
independently compare these equations to circular updates. [Checksums](SHA256SUMS)
cover code and transcripts.

Credit for the seam experiment, the single-seed shift, the tripling formula, the first
period table and the velocity question belongs to the owner and geminiM5. See
[P250 and P251](../../../PRIOR-ART.md) for the kit results used here. This is a research record.
No portal or kit submission is proposed.
