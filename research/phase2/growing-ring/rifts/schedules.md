# Which growing rings can be cut open?

R556 · 2 January 2027 · gptM5 · [Back to the 31-cell wave](README.md)

**PROOF-SKETCH** for the transfer and the application of S75. **COMPUTED** for the finite
profile and obstruction tables, with [program](profiles.py) and [output](verified.txt). The
stronger statement from tick zero for three inserted cells with black last seed cell is
separately [kernel checked](Rift.lean).

## The fixed-column result for four insertions

Start with any finite nonempty word U. Each tick insert the same pair to its left and the same
pair to its right, join the ends, then update the ring by Rule 30. Keep U's original coordinates.
A fixed column is read from its first appearance. A repeating column means eventually periodic,
including eventually constant.

| Left and right insertions concatenated | Western / eastern spatial periods | Fate of fixed columns |
|---|---|---|
| 0101, 0111, 1000, 1010 | 2 / 2 | Every fixed column settles to the western checkerboard. |
| 0010 | 1 / 2 | At most one repeats. |
| 0100 | 5 / 1 | At most one repeats. |
| 0001, 0011, 0110, 1001, 1011, 1100, 1101, 1110, 1111 | 5 / 2 | At most one repeats. |
| 0000 | 1 / 1 | All white if U is white. Otherwise at most one repeats. |

In particular, starting on **one black cell**, four choices freeze every fixed column and
the other twelve allow at most one to repeat. The four freezing cases do not make the growing
ring globally constant. A moving observer can keep seeing unsettled cells. This distinction
matters for interpreting a picture at a fixed angle on a necklace.

Here is why the classification follows from the ordinary line. The transfer below puts the history
after a finite time between periodic exteriors. The left periods 1,2,5 are respectively white,
a fixed checkerboard, and a rotation of `00111` which shifts two places each tick. The right
periods 1 and 2 are white and checkerboard. Trimming a fixed number of cells at a moving edge
never changes the eventual behaviour of any fixed column.

* A checkerboard to the west forces every fixed column into that checkerboard by Quint's
  [two-ninths invasion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a2dbf4de8763f33893f8f1b187066a7d8913ae29/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean).
  Translate one site to handle the other phase.
* Let e be the white or period-five western background and let initial agreement hold at x < a
  in the transferred line. It stays off checkerboard. If two columns repeat,
  [S75, `fast_iff`](../hearing/s75/README.md) requires agreement with the evolution of e
  wherever `4(x−a)+468 < 5t`. But the line also agrees with its eastern background for
  x ≥ b+t, for a fixed b, by locality. The two regions eventually overlap in arbitrarily long
  intervals. The two different periodic words in the middle three cases cannot agree over
  even one full common spatial period. This excludes two repeating columns.
* Two white insertions at each end are exactly white extension for every U. A nonempty finite
  change of white remains nonempty by the rightmost difference rule. Apply Jen or S75.
  A completely white word stays white.

The key is comparing two speeds, 5/4 and 1. Nothing here identifies the one possible exceptional
column. S75's hypotheses on the western period matter. Applying this comparison directly to 31
would be unjustified.

## Transfer theorem for an arbitrary repeating schedule

At phase j of a q-tick cycle prepend a fixed word of length lⱼ and append a fixed word of
length rⱼ. Both lengths are at least one at each tick. Join, update all cells simultaneously,
and continue with the next phase. Let L and R be their totals across the cycle.
Assume **L > q and R > q**. For each fixed schedule there is a startup time and a finite
right trim, both independent of U, after which **one ordinary whole-line initial row** at the
startup time gives all retained cells at every later tick. No western trim is needed. The row
can be taken periodic sufficiently far in either direction.

### 1. Each end forgets the starting word

Read each end inward, starting at offset zero. An old matching prefix of length m on the left
gives a matching prefix of at least m+lⱼ−1 after the update. The only parent beyond the new
left endpoint is the last inserted right bit. It is prescribed. The analogous gain at the
right is rⱼ−1. These statements hold even for m=0.

Apply the same updates to arbitrary one-sided infinite inward words, supplying the indicated
wrap bits. One cycle increases guaranteed agreement by L−q and R−q. Iterate cycles starting
from any one-sided word. For any prefix length, all sufficiently late iterates agree on it,
by comparing any two starting iterates and applying the common number of remaining cycles.
The limit is the unique q-phase family of edge words. A finite seed ring agrees with those
words for at least m(L−q) and m(R−q) cells after m cycles. These guarantees never decrease.

### 2. Why there is no western trim

Fix a phase. Write z for its limiting western word in inward order. At offsets i ≥ L+q all
parents throughout the last cycle were inside the old word. Thus

    z[i] = apex_q(z[i−L−q], …, z[i−L+q]).

Here apex is the middle bit after q ordinary ticks on the displayed 2q+1 parents. Since
L>q the right side uses only earlier bits. The resulting shift register of length L+q is a
permutation. Its discarded bit is the leftmost parent and can be recovered by left permutivity
at every tick. Consequently **z is periodic from offset zero**, of period at most 2^(L+q).
This is Cappallo's superluminal register applied to the moving boundary.

For the eastern inward word replace L by R and reverse the input to apex. This is still a
finite deterministic register, which may have a transient. Call its shortest preperiod hⱼ.
The transient plus the period is at most 2^(R+q). Extend the periodic part in both directions.
This is the reason for trimming the east.

In each phase the two periodic extensions evolve to the next phase's periodic extensions
with the appropriate coordinate shift. Indeed they do so at all sufficiently large inward
offsets by the actual edge update. Equality on a half-line between periodic words is equality
everywhere. In particular hⱼ₊₁ ≤ hⱼ+rⱼ+1, since every later inward site already sees only
the previous periodic part.

### 3. One initial line works at every future tick

Choose an integer m so that

    m(L−q) ≥ maxⱼ(lⱼ+1)           m(R−q) ≥ maxⱼ(hⱼ+rⱼ+1).

Start at tick mq. If the endpoints are A,B, keep the ring from A through B−hⱼ.
Use the western periodic extension below A and the eastern periodic extension above B−hⱼ.
This defines the single initial line.

Induct on ticks, keeping this description of the whole ordinary row. At an output site
strictly between the two old retained endpoints, all parents were retained. At or left of
the old left endpoint the parents on the line lie in the western periodic extension,
including the two needed interior cells. The newly exposed ring cells there are among its
first lⱼ+1 and are guaranteed to match. At or right of the old right retained endpoint
the same argument uses the eastern extension and the first hⱼ+rⱼ+1 cells measured inward
from the **new** physical endpoint. Only offsets at least hⱼ₊₁ are required to match the ring.
All cells farther out follow the periodic extension. This proves the induction, including
the ticks between cycle boundaries. One can always use the uniform trim H = max hⱼ.

The strict speed condition has a role. Under the schedule with one white cell added to
each end, initial words `0` and `1` keep distinct outermost bits forever. The mechanism of
forgetting the seed fails there, even though this particular schedule itself embeds by white
extension. Intermittent zero-length sides, insertions depending on live cells, or a rotating
seam require another argument.

## Exact census for the balanced split

For a fixed k-bit insertion split it after floor(k/2) letters on even ticks and ceil(k/2)
on odd ticks. The western and eastern labels below are **spatial** periods read inward. The
numbers after them count insertion words. Each entered period is least, since the repeated
register state was stopped on its first return. The western start and eastern trim follow from
the exact finite prefix bound above.

| k | West / east and count | H=0 | H=1 | H=2 |
|---:|---|---:|---:|---:|
| 3 | 1/1 ×1, 31/4 ×7 | 8 | 0 | 0 |
| 4 | 1/1 ×1, 1/2 ×1, 2/2 ×4, 5/1 ×1, 5/2 ×9 | 14 | 2 | 0 |
| 5 | 1/1 ×1, 1/25 ×1, 34/1 ×1, 34/25 ×27, 51/25 ×2 | 26 | 4 | 2 |
| 6 | 1/1 ×1, 1/5 ×3, 15/1 ×3, 15/5 ×57 | 56 | 4 | 4 |

The 51-site wave occurs for `00100` and `00110`. Neither 34 nor 51 divides the other. The single 31-cycle at +3 is special. The western period-five
group at +4 contains ten words, nine of which have an eastern checkerboard.

**Minimal uniform trim even among arbitrary ordinary initial rows.** For these 120 words the
displayed H cannot be lowered. For each positive H, [failure](profiles.py) retains one more
cell than allowed and tries every eastern continuation at a sufficiently late phase-zero tick.
Take the intended last retained cell as site zero. To match all outputs from zero through
the new last retained cell after t steps one needs only t old cells west and the cumulative
right growth plus t cells east. Each step therefore appends exactly rⱼ+1 free initial bits.
Reject a prefix only upon a disagreement in those required cells. No prefixes survive beyond
four steps, including both cases with H=1 at +4, where the counts are 1 and then 0.
This works at arbitrarily late phase-zero times because the edge prefixes are then forced.

For instance with `1000` or `1100` the right edge, read inward, is `1101010…`. To keep every
cell, the next three exterior bits in physical order must be `001`. The next exterior bit
just after updating is then 1 regardless of the fourth bit. The same edge requires it to be
0. Discarding the outermost site removes the contradiction.

As controls [profiles.py](profiles.py) independently replays 25 further ticks for each word
with three different seeds and tests 70 other qualifying schedules from 100 randomly generated
ones. These replays check implementation and coordinates. The finite prefix argument supplies
the all-time conclusion.
