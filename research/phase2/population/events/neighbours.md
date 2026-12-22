# What an event word forces on either side

[Study and notation](README.md) · W, C and E mean the sites immediately
west, at the selected column and immediately east. Active means born,
lived or died. Count empty transitions `00`, never a lone death.

## Three choices for any number of lives

**Kernel checked.** Suppose a complete word runs in C. On every tick
from the first birth through the last death inclusive, W and E must
also be active. Their words need not start or finish with C. Which
centre words are possible on some Rule 30 history?

**Alternate lives of length one and two, beginning with either.
If the last life would be two, it may be cut to one.** That is the
whole list. There are exactly three choices for every number of lives
from two onwards. One life permits just `10` and `110`.

| Lives | All possibilities with both sides active |
|---:|---|
| 2 | [1,2] · [2,1] · [1,1] |
| 3 | [1,2,1] · [2,1,2] · [2,1,1] |
| 4 | [1,2,1,2] · [2,1,2,1] · [1,2,1,1] |

So `1010` can have both sides active. `1110` cannot. A life of L
black ticks forces a west run of L−1 white readings before its death,
since survival requires white west. This alone forces at least L−2
empty west events for L ≥ 3. But long lives are only part of the story.
Even `[2,2]` and `[1,1,1]` need a break on one side.

The longest example in the sample begins at 589,060. All 17
transitions at all three sites are significant. The centre is
`[2,1,2,1,2,1,1]`, ending with a shortened double. Below, the first
colour precedes the word. The remaining 17 are the destinations.

    West    1 01011010110101110
    Centre  0 11010110101101010
    East    0 10110101101011010

There were 34,154 complete centre words with active neighbours in the
sample. The [239 constructed cases](patterns.py) cover one to 80 lives.
The theorem for arbitrary length is [flanked_iff](Flanked.lean)
in the namespace `Ruliology.CellularAutomata.Rule30EventWords`.

### Why the three choices are exact

Look at three consecutive **outgoing** transitions on W,C,E, all nine
events active. The initial nine-cell row contains everything required.
Of its 512 possible fillings, 36 work. Their first steps are exactly
the five arrows of this cycle and one extra arrow.

    111 → 100 → 011 → 110 → 001 → 111
                            010 → 111

For clarity, the extra arrow is `010 → 111`. It can occur only at
the beginning. Sliding this three-transition test along N successive
active transitions makes the triples follow the cycle from row 1
through row N−2, indexing the starting row as 0. The centre and east
continue through row N−1. Indeed when active, a white cell becomes
black and a black cell becomes the complement of its western neighbour.
This determines both cells from the preceding triple. The last row
need not follow the cycle. [Three.lean](Three.lean) proves the
endpoint statements including examples where extension fails.

Now start on the white just before the birth. Only `001` or `100` can
launch the cycle. Reading the centre from those two phases gives
`10 110 10 110 …` or `110 10 110 10 …`. Everything up to the last
black must follow that reading. Ending with a death is the one
remaining freedom. For N = 2 the sole word is `10`.

Conversely start with one black in every five sites, two sites east
or west of the centre according to the required phase. The first
step gives the repeating spatial pattern `11100` in the desired phase,
with the centre still white. This pattern advances two places per tick.
Preserve the initial east and prescribe the desired centre, including
its final death and the following empty. The kit's
`Rule30Realization.realize` supplies the initial west. At the last black
the western cell must be black to make the centre die. Whichever value
the cycle previously expected there, this keeps that western transition
and the next one active. East is unchanged through the death. This
proves sufficiency, even with any prescribed continuation beyond the
closing empty. A finite cone of the constructed row suffices for any
finite example.

Two active columns alone allow other histories. Prescribe an alternating
centre and any initial east. Every centre black forces black west to
make it die, so west cannot have two consecutive whites. The centre
does not follow the five-cycle. This example is for general histories.

### An unlimited consequence on the seed

**R352.** The [same-row recovery theorem](../../tensor/onset/constant/wave.md)
gives the original m-th eastern cell in 3m+18 readings of a travelling pair.
If a triple remains active forever the entire next row must be the wave.

**Kernel checked** by `Three.lean`, theorem `seed_empty`. For every
a ≥ 3 the inclusive interval **[a, 2a] contains an empty event at
one or more of −1, 0 and +1**.

The cycle also forces a spatial patch. For N ≥ 3 active transitions
out of row s on columns j through j+2, row s from j−N+2 to j+2 must
belong to one of two repeating patterns, `11100` or `10000`. The
latter is the exceptional launch. To see the western extension, use

    W(t) = C(t+1) XOR (C(t) OR E(t)).

Each further step west costs one known date. There is also an eastern
extension. Five dates of the travelling pattern on a pair determine
the bit one site beyond it on the second date. The kernel checks all
five phases and all 16 choices for the four initial eastern bits.
Each step east therefore loses one initial and three final dates.
See `wedge`, `start_row` and `east_sharp`.

At time s ≥ 2 the left edge of the seed, including the white just
outside, reads `0110`. Neither repeating pattern contains it.
Consequently N ≤ s+j+2 when j ≥ −s. Put s = a−1 and j = −1.
The a+1 transitions into ticks a through 2a would exceed this bound.
[R346–348](breaks/README.md) now give the exact date and set of first
interruptions from the launch row. Whether the seed must select the
centre arbitrarily late remains open.

## Moving the same complete word by one column

**Kernel checked** by [EventCopies.six](EventCopies.lean). Let the
western occurrence start at t ≥ 2 and the eastern one at t+h. Require
both to be complete. For |h| ≤ 2 the following list is exhaustive.
Every allowed case occurs between sites 0 and +1 in the sample.

| h | Lives | First western start | Sample copies |
|---:|---|---:|---:|
| −2 | 3 | 10,550 | 51 |
| −2 | 3,1 | 2,309 | 109 |
| −2 | 3,1,1 | 8,728 | 25 |
| −1 | 2 | 964 | 2,064 |
| −1 | 2,2 | 8,633 | 126 |
| 0 | 1 | 324 | 3,906 |
| +1, +2 | none | — | 0 |

For h = +1 the eastern first black would have to be followed by the
complement of its own next colour. For h = +2 the eastern last black
falls at the western closing empty. It must then survive, contradicting
its required death. The final empty matters here. For h = −d, each
black in the common word forces its successor to be the complement of
the colour d places back. Two leading whites and the ban on consecutive
internal whites leave only repeats of `10`, repeats of `110`, or `1110`
followed by copies of `10`. The short contradictions `blockZero`,
`blockOne` and `blockTwo` eliminate all overlong versions.

For `[2,3]`, a further **computed** overlap test gives only −5 among
lags −7 through +6, assuming both starts have two previous dates.
Intersect two shifted copies of `0011011100`. With m simultaneous
readings, the m−1 initial bits beyond the eastern site exhaust its
possible future through that overlap. [Code and examples](patterns.py).
There really is a −5 copy at +40 and +41, ticks 25,561 and 25,556.
At sites 0 and +1 a +7 copy occurs at 45,544 and 45,551.

## Reading an earlier boundary from the east

**Computed exhaustively.** Given a piece w at b ≥ 2, the tick b−1
was white. Can its east neighbour during the piece decide whether
b−2 was also white? If so, it decides whether this birth started
a new word. For the first time at length nine the answer can be yes.

| Centre piece | East during it | Forced previous history | Centre example |
|---|---|---|---:|
| `101011010` | `001001000` | Already inside a word | 11,579 |
| `11011101110` | `10010100100` | Start of a new word | 54,712 |

The first case forces black at b−2. It occurs 11 times. The second
forces white there. It begins with the user's `[2,3]`, continues with
another three and in this example finishes with a singleton. No
shorter piece with simultaneous east readings ever certifies a start.
The test does not read the eastern cell before the piece. Only the
presence of a birth at its left end is assumed.

For each n from 2 to 11 and each shape, run both possible preceding
bits. With n+2 initial eastern bits at b−2, all relevant east histories
are covered. For each bit value, collect the distinct east strings.
A string in only one set determines that bit. The preceding centre and
all the eastern launches are freely realisable, which makes the lower
length bounds exact. [Results](patterns.txt).

The original seven-event word has **seven** possible pairs of neighbouring
colour strings with its closing empty given. All seven occur in the
sample. The launch counts in [patterns.txt](patterns.txt) count right
inputs out of 512, independently of how often the seed visits them.

## Exact minimum number of neighbouring breaks

The same launch calculation can count the least number of dates where
W or E is empty while the centre word runs. Force `00 w 0`. Simulate
the strict east from each launch and reconstruct W by the formula above.
The number of relevant launch bits is n+2, so a 56-tick word has
2⁵⁸ possible inputs. [CaDiCaL search](pressure.py) encodes the gates
once and uses a cardinality bound on the number of interrupted dates.
For every reported minimum the [witness](pressure.txt) gives the initial
east in hex, nearest site at bit zero, and the offsets of the breaks.
A direct replay checks that the witness attains the bound.

An [independent Z3 check](verify_min.py) instead starts with a full
two-sided row of 2n+5 bits, fixes only the required centre readings and
evolves the entire shrinking cone. It [rejects every smaller bound](mincheck.txt).
A zero minimum needs only its witness. These finite optima are computed,
separate from the Lean theorems.
