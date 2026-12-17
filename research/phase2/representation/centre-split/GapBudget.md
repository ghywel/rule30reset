# How often can late rows leave one western reference?

Read the row westward, starting at the cell beside the centre. Depth `d`
means site `−(d+1)`. A departure at depth `d` agrees with a chosen word
on its first `d` bits and takes the opposite bit next. Count each depth once.
The chosen word can be any infinite sequence, even one that never occurs.

**A four-row test for period two.** Suppose rows of each of these four
kinds occur arbitrarily late. Use one reference within each group of four.
The reference can change between groups.

| First 14 bits | 14 | 15 | 16 | 17 | 18 |
| --- | --- | --- | --- | --- | --- |
| match | differ | any | any | any | any |
| match | match | match | differ | any | any |
| match | match | match | match | match | differ |
| match | match | match | match | match | match |

Then the centre cannot eventually alternate. The test works for any three
departure depths `d, d+2, d+4` with `d ≥ 14` and a match through length
`d+5`. Any deeper departure supplies that match. A finite sighting leaves
open a later onset of alternation. Unbounded departures can be too sparse
to yield the pattern. No such recurrence has been established for the seed.

## Why a western departure needs an eastern choice

Assume the centre alternates. Sample its eastern neighbour at each **white**
centre tick. Call the resulting stream `g` and each 1 a kick. The input
`Legal` says the first kick is at index 0 to 4, the first gap is 2 to 5
samples, and successive gaps obey this table.

| Previous gap | Possible next gaps |
| --- | --- |
| 2 | 2, 4, 5 |
| 3 | 3, 5 |
| 4 | 5 |
| 5 | 2, 3, 5 |

For two rows with the same centre phase, a first western difference at
depth `d` reaches site −1 for the first time at tick `d`. Rule 30 XORs
the left input with the OR of the other two. To preserve the same centre
future, that OR at the centre must differ for the first time at tick `d`.
This requires a white centre and a first split of `g` at sample `⌊d/2⌋`.
Both possible next bits must be legal there (`fork_implies_choice`).

Nine shared western bits already force the same phase (`phase_of_nine`).
At black centre ticks site −1 must be black to give a white centre next.
The west therefore evolves as if the centre were always white. Nine shared
bits give identical readings at −1 through tick eight. Opposite phases
would make them all black, leaving the white-first row with five consecutive
white samples without a kick.

## Why three departures suffice

The three depths require choices on three consecutive white samples,
starting at `⌊d/2⌋ ≥ 7`. In a gap after a previous gap of 2, the next kick
could come at offsets 2, 4 or 5. At offset 5 it is mandatory if still
pending. So the only possible choices are at offsets 2 and 4. Similarly
the previous gaps 3, 4 and 5 give possible choice sets `{3}`, `∅` and
`{2,3}`. The sample immediately after every kick is forced. Three
consecutive choices can therefore occur only at the start of the stream.
Even in the first gap, the only possible triple is offsets 2, 3 and 4
from the first kick. That kick occurs by index 4, placing the triple's
start at or before index 6. This proves the obstruction in
`no_three_samples` and `no_three_departures`.

## Counting larger families

Suppose the single-seed centre eventually alternates. In any interval of
depths `[2a, 2a+2m)` with `a ≥ 5`, let `B` count distinct departure depths
witnessed by arbitrarily late rows. Assume arbitrarily late rows also match
the reference through length `2a+2m`. Then `4 B ≤ 2m + 10`.

[GapBudget.lean](GapBudget.lean) proves the conditional bounds in Lean 4.35
using only [Boundary.lean](Boundary.lean) and core. The state records the
previous gap, or how many kicks have occurred if fewer than two, together
with the number of trailing zeros. The finite table `credit` satisfies

    4 [both next bits legal] + [new bit differs from two samples back]
      + new credit ≤ 2 + old credit.

The kernel checks all state transitions and the two-sample memory.
Summing over `m` samples cancels all intermediate credits. Drop the first
two mismatch charges and retain `D`, the number of lag-two mismatches
entirely inside the block. Initial credit is 17 and after five samples it
is at most 10 because a kick has occurred.

* `west_budget` gives `4 B + D ≤ 2m + 17` on the first `2m` depths of one
  admissible row, comparing only rows of the same phase.
* `reference_block` gives `4 B + D ≤ 2m + 10` in the interval above. Choose
  one admissible matching row to supply `g[a .. a+m)`. All departing rows
  agree with it through at least nine bits, so their phases coincide.
* `reference_budget` permits the first nine depths too, at cost at most
  `4 × 9`, giving `4 B + D ≤ 2m + 53` on a prefix of length `2m`.
  `unbounded_budget` drops `D` and obtains a matching row from a deeper departure.

The factor 1/4 is sharp for choices under this gap table alone. Repeated
gaps of two allow a choice every second sample, since one may delay a kick
to gap four and then use five. Real rows face further constraints, including
[the exclusion of 225](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30PeriodTwoExclusions.lean#L708-L710)
and [nonperiodicity of kicks for a hypothesized alternating seed](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean#L1245-L1249).

**A sharper count by hand (PROOF-SKETCH).** From sample 10 on, two kicks have occurred.
Only a previous gap of five permits adjacent choices at `i,i+1`. The kick
at `i−2` ending that gap was forced, so the preceding choice is at most
`i−3`. The next choice is at least `i+4`. Equality requires a kick at
`i+1` ending a gap of three, so `i+4` cannot start another adjacent pair.
Thus four consecutive samples allow at most two choices, and six allow
at most three (the only candidate spacings `1,3,1` fail). Every even
`m ≥ 4` is a sum of fours and sixes. For `a ≥ 10` this gives `B ≤ m/2`,
for example at most 25 distinct depths in `[20,120)` with a matching row.

## Applying the kit results to the single seed

**KERNEL CHECKED.** [GapTransfer.lean](GapTransfer.lean) proves the state
invariant from the allowed gaps. [SeedBudget.lean](SeedBudget.lean) checks
the transfer and the four-row implication on the actual seed with the kit.
Choose a black-first alternating onset `T`.
For each full Rule 30 row at age `s ≥ T+70` the first white sample falls
at `T+2k+1` with `k ≥ 35`. The right half satisfies the local rule with
that alternating boundary. [Uniform entry, gate_words and nine_pairs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean#L120-L135)
exclude [five zeros](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30AlternatingArrivals.lean#L695-L696)
and give the two next gaps after every kick. Thus `Legal` holds for each
witness chosen past this common cutoff, yielding the test above.

**PROOF-SKETCH.** For a **fixed** actual seed row at age `s`, the prefix penalty satisfies

    D ≥ ⌊log₂(1 + ⌊max(2m−4,0)/(s+4)⌋)⌋.

Use [the all-period defect theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30QuantitativeMaskedJen.lean#L143-L151)
with onset `s`, period 2, multiplier 2 and horizon `max(2m−4,0)`. The OR
at the centre has zero lag-four mismatches at black ticks and exactly the
lag-two gate mismatches at white ticks. If the matching row changes with
the horizon, its age can grow and this lower bound can stay zero.
