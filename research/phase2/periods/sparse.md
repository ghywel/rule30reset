# Four white ticks leave at most 82 ticks in the cycle

If a Rule 30 column eventually repeats a word containing four white ticks,
**the word has length at most 82**. The white ticks can be consecutive,
unevenly spaced, or split across the ends of the written word. The transient
can be arbitrarily long. This applies to the single-seed centre and to
every column of any initial row with a leftmost black cell. The word need
not have least period.

| Whites in one period | Kit upper bound | New Lean upper bound | Width 15, eight cycles, computed |
| ---: | ---: | ---: | ---: |
| 1 | 9 | 9 | 9 |
| 2 | 23 | 23 | 23 |
| 3 | 48 | **47** | 47 |
| 4 | 139 | **82** | 81 |
| 5 | 380 | **223** | |
| 6 | 1,036 | **592** | |

The [Lean results](SparseSpan.lean) are `segmentLimit` and `periodLimit`
in `Ruliology.CellularAutomata.Rule30SparseSpan`, with the stronger
[three-white theorem](ThreeWhites.lean) in
`Ruliology.CellularAutomata.Rule30ThreeWhites.period47`.
For example, the bound rules out every length-83 word with at most four
white ticks. Words of length 83 with five white ticks pass this particular
test. Passing gives no evidence that a word occurs on the actual orbit.

## Why look backwards?

Call the column under study the driver. During a black tick, the OR of
the driver and its immediate eastern neighbour is black no matter what
the neighbour does. At a white tick that OR reads the neighbour directly.
The kit's [finite masked Jen theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)
implies that if the driver repeats with period P, there are arbitrarily
late white ticks v where the eastern neighbour differs at v and v+P.
Choose such a tick at least a full period into the repeating regime.

Bound the length of **any** segment in this regime ending at v, including
v. Write B(k) for the bound when the segment contains k whites. Taking the
last P ticks gives the desired period bound. In particular the proof
works with one chosen mismatch, without requiring a mismatch at every
white phase.

Reading the segment in chronological order, write r for the initial
black run, then take the first white and let d count all remaining ticks
through v. Thus the total length is r+1+d. The driving histories at lag
P agree. The kit's [moving wall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean)
lemmas `moving` and `agreement` say that if 2r ≥ 13j+9, the neighbour must
agree for offsets 0 through 4j−1 from that first white. Taking
j = ⌊d/4⌋+1 would cover v, a contradiction. Therefore

    2r < 13(⌊d/4⌋+1)+9.

The remaining d ticks contain k−1 whites. Substituting d ≤ B(k−1) and
using integer rounding gives the following recurrence.

    B(0), …, B(4) = 0, 9, 23, 48, 82
    B(k+1) = b + ⌊(13(⌊b/4⌋+1)+10)/2⌋,  b = B(k),  k ≥ 4

The local theorem `segmentLimit` needs only the given period and mismatch,
even without a leftmost black cell. [The single-phase argument](SinglePhase.lean)
applies it to two separate arcs of the clock.

The multiplier for large b drops from 27/10 to 21/8. This improvement
uses the moving wall. The gain at four whites also needs the following
strip argument.

## Where 82 comes from

A width-w strip follows the w sites immediately east of the driver.
Allow any initial contents and a fresh, arbitrary bit beyond the eastern
edge every tick. For each fixed driver word, a successful test means
**all** resulting strips have the same nearest bit. Different words may
force different colours.

* Nine black ticks before v would force agreement at v. Thus a segment
  containing only its final white has length at most nine.
* The kit checks that 23 ticks with at most one white force agreement.
  Hence the 23 ticks immediately preceding v, when available, must have
  at least two whites.
* In 48 preceding ticks with at most two whites, both must then occur in
  the final 23. The other 25 ticks are black. The kit checks that 25
  black ticks followed by any such 23-tick history force agreement.
  These tests give B(2) = 23 and B(3) = 48.
* Suppose a segment with four whites has length at least 83. After its
  first white, d ≤ 48. If d ≤ 27, the moving wall gives r ≤ 49, leaving
  length at most 77. Thus 28 ≤ d ≤ 48. Two of the remaining three whites
  are in the last 23 ticks strictly before v, and the third is v. Put
  q = d−24. The q intervening ticks must all be black.

The 82 inputs immediately before v now have exactly this form.

    (58−q) black   white   q black   23 ticks with two whites    | v
           4 ≤ q ≤ 24                                           | white

For each of these 21 possible gaps, Lean computes the width-15 strip
image of the first 59 ticks. Starting from that image, the kit's
`Rule30FivePairRelay.test` checks every 23-tick word with **at most**
two whites. Each forces the nearest bit. Apply it to the two histories
ending at v and v+P, whose driver words agree. This contradicts the
chosen mismatch and proves B(4) ≤ 82. All checks use `decide +kernel`.

## Why three whites improve to 47 for a complete period

The interval bound already gives P ≤ 48. Suppose P = 48, and choose v
at least 96 ticks after the onset. Read the run lengths a, b and c
backwards from v. A full cycle in chronological order has the form

    white   c black   white   b black   white   a black   | v

The one-white suffix has length a+1 ≤ 9, and the two-white suffix has
length a+b+2 ≤ 23. Hence 0 ≤ a ≤ 8, 0 ≤ b ≤ 21−a, and c = 45−a−b.
These inequalities leave 22+21+…+14 = 162 pairs (a,b).

[ThreeWhites.lean](ThreeWhites.lean) drives a width-13 strip through
**two identical copies** of each word. In every case all possible end
states have the same nearest bit. Compare the 96 inputs before v with
the 96 before v+48. The resulting agreement contradicts the marked
mismatch. An arbitrary 48-tick segment need not have a matching copy
immediately before it, so the interval recurrence still uses B(3) = 48.

## What a longer history buys

The separate [Python experiment](sparse.py) reads backwards. At v it
keeps two sets of strips, one for each possible nearest colour. For each
input bit it takes both preimages with free eastern input. Given an
output strip and the two easternmost old bits, recover the older row
from east to west using

    old west = new centre XOR (old centre OR old east).

Keep precisely the rows with the required driver bit. Packed integers
represent sets of rows. A control reconstructs the whole transition
relation independently by the forward Rule 30 table at widths 1–7.

Enumerate black-run lengths going back from v, separated by whites.
Each partial suffix must meet the **prior** kit length bounds and the
five-pair relay bound on its next run. Stop extending a suffix once one
colour becomes impossible. The recorded `count` counts surviving ordered
run tuples at that marked phase, including powers and possible cyclic
duplicates. For a complete period the backwards scan includes the white
at v−P. Repeat the same word up to eight times. A repeated pair of sets
allows an early stop since the next backward step is deterministic on
sets. Only candidates that could tie or exceed the current record need
the longer check.

| Width | Largest ambiguous lengths after one cycle, k = 1 to 4 | After eight cycles |
| ---: | :--- | :--- |
| 9 | 9, 23, 48, 139 | 9, 23, 48, 139 |
| 11 | 9, 23, 48, 121 | 9, 23, 48, 121 |
| 13 | 9, 23, 48, 118 | 9, 23, 47, 118 |
| 15 | 9, 23, 48, 82 | 9, 23, 47, 81 |

At width 15 the surviving four-white runs of length 81 are
(6,10,20,41), (6,12,18,41), (8,8,20,41) and (8,10,18,41), read
backwards. Each tuple sums to 77 black ticks plus four white ticks.
Survival says only that either neighbour colour is possible in this
relaxed strip test. A [recurrent component test](recurrent.md) can
still eliminate a word whose two colours occur on separate periodic
paths. Both 47 and 81 concern **whole** cycles. The first now has a Lean
proof, while 81 here relies on the separate computation. Substituting them for the bounds on arbitrary segments inside
the Lean induction would require a new argument. Even the one-cycle
test already includes the extra leading white at v−P.

## Provenance and replay

Yevgeniy Antipov's [sparse-white recurrence](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-5a1e53)
introduced the backwards count. The kit's
[five-pair relay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FivePairRelay.lean)
and wall potential are due to @jangsa with Codex. This proof reuses the
relay's count, strip soundness and short tests and adapts its segment
induction. The new ingredients are the four-white case and using the
moving-wall estimate at each backwards step. The proof relies on the
masked neighbour condition. It does not assume that diagonal reversal
by itself supplies the inequality.

For the Lean replay use Lean 4.35.0 and build the kit at `336d661` through
`Ruliology.CellularAutomata.Rule30FivePairRelay` and
`Ruliology.CellularAutomata.Rule30WallPotential`. Include their compiled
library on `LEAN_PATH`, including the private modules required by
`import all`. From this directory run

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o "$out/SparseSpan.olean" SparseSpan.lean
lean -j1 -DwarningAsError=true -o "$out/ThreeWhites.olean" ThreeWhites.lean
leanchecker SparseSpan
leanchecker ThreeWhites
python3 sparse.py > "$out/sparse.jsonl"
cmp "$out/sparse.jsonl" data/sparse.jsonl
```

The [recorded output](data/sparse.jsonl) contains the complete set of
maximizers at each width after the longer check. The Python enumeration
is independent of the Lean proof and is not needed to check it.
