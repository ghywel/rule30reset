# Which centre periods can still work?

19 December 2026 · R258–R266 · Problem 1 · single seed, arbitrary transient

**This study excludes no new least period in full.** We can rule out whole
families of words at infinitely many lengths and pinpoint the one white
tick where some remaining words must change behaviour. For the strongest
new result, jump to [two arcs](#two-changing-phases-need-room-for-two-arcs).
For the actual lists see [period totals](data/periods.csv),
[602 excluded words](data/exclusions.csv), [30,438 unresolved words](data/unresolved.txt)
and [two-run cases](data/two-runs.csv).

A word is written in time order. White is 0, black is 1. A repeating
`1010` belongs with `01` because its shortest repeat has length two
and we can start one tick later. We keep complements and time reversals
separate unless they are rotations. Length eight illustrates why this
matters. Of 30 different primitive words, four fail the strip test.
The other 26 leave least period eight open. All our exclusions allow
the clock to start as late as desired.

## Two changing phases need room for two arcs

Imagine the centre has begun repeating every p ticks. Look one cell
to its east. At a **white** centre tick, a change in that neighbour
one period later forces the western neighbour to change too. A black
centre tick fixes the western neighbour from the centre clock alone.
The two neighbours cannot both keep hiding the age of the row. By the
[masked form of Jen's theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)
there must be arbitrarily late white ticks with a change.

For a segment ending at such a change, count its white ticks, including
the endpoint. [The sparse proof](sparse.md) bounds the segment's length
by B(k) for k whites. The key is that a sufficiently long black run
forces agreement across an eastern strip. The agreement lasts long
enough to reach the supposed change.

| Whites k | Earlier kit period ceiling | B(k) for any such segment | Lean period ceiling here | Computed period ceiling | One changing phase forced for |
|---:|---:|---:|---:|---:|---|
| 1 | 9 | 9 | 9 | 9 | every p |
| 2 | 23 | 23 | 23 | 23 | p ≥ 19 |
| 3 | 48 | 48 | **47** | 47 | p ≥ 33 |
| 4 | 139 | 82 | **82** | **80** | p ≥ 58 |
| 5 | 380 | 223 | **223** | — | p ≥ 92 |
| 6 | 1,036 | 592 | **592** | — | p ≥ 233 |

The first column of bounds uses the
[kit's five-pair relay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FivePairRelay.lean).
The Lean ceilings and the segment argument work at any site with a
leftmost initial black cell. The last column concerns the single-seed
centre. The periods in this table need not be least periods. At three
whites the extra step to 47 uses the wrap around the cycle twice.
Replacing 48 by 47 inside the recurrence would be unjustified.

Now cut the clock at **two different changing phases**. Each arc omits
its start and includes its end. The two changes can occur on entirely
different turns. Transport only the centre colours around the circle.
The white counts on the two arcs are i and k−i, both positive. Applying
the bound at each separate occurrence gives

$$
p \le B(i)+B(k-i) \le B(1)+B(k-1)=9+B(k-1).
$$

The second inequality follows because successive increments of B never
decrease. This works for arbitrarily many whites. More generally, cutting
at m changing phases gives $p\le 9(m-1)+B(k-m+1)$ by merging pairs of
counts toward the extreme split. This last iteration is a hand corollary.

Above the two-arc threshold, **all changes are confined to one phase**.
From T+p on, every other phase of the western neighbour is fixed.
At each prescribed positive multiple h of p, arbitrarily late comparisons
of dates t and t+h must reverse the eastern bit and the western diagonal
all the way through depth 2p. This is [SinglePhase.lean](SinglePhase.lean),
theorems `single`, `threshold` and `forced`, using [Small.lean](Small.lean).
The [coordinate formula and proof](small.md) explain how a
matched tick followed by a first difference supplies so much depth.

**Example at the edge of the computation.** After a white, write the
number of blacks up to the next white, and continue in time. Only
`8 8 39 21` and `8 8 40 20` remain at length 80 with four whites in
[the strip search](data/extremes.csv). In both, the changing white must
be tick **18** counting from zero. The two long runs prohibit a change
at their ends. At tick 9 the previous two gaps total more than 23.
Tick 18 follows two nine-tick gaps. Thus either word requires reversals
through **160 western cells at that one phase**, for every lag 80, 160,
240, and so on. The candidates are computational. The conditional
requirement follows from the proved bounds.

## Periods two through four

| Word | Every positive multiple of p | Stronger requirement |
|---|---:|---|
| `01` | depth 4 | For each positive a, depth 6 at a fixed lag of 2a or 4a |
| `001` | depth 6 | Depth 12 at lag 3 and 9 at lag 6 |
| `011` | depth 9 | Depth 15 at lag 3 and 12 at lag 6 |
| `0001`, `0011`, `0111` | depth 8 | The kit skeleton or the single white fixes the phase |

Each requirement holds arbitrarily late under the indicated clock.
[The proofs](small.md) also improve the general diagonal argument.
With at most K possible western histories at a chosen phase for a window
of length w ≥ p, any K distinct cycle offsets contain a difference that
works through depth w+1. The previous argument used K+1. The result
leaves Q01 and both period-three alternatives open.

## A second route to exclusions

Give the eastern strip its most generous possible input. Any initial
contents and either exterior bit at each tick are allowed. A path
through this finite graph eventually stays inside a single strongly
connected component. Record the eastern neighbour on white dates and
a fixed 1 on black dates. If every recurrent component forces that
record to repeat, a real eventually periodic centre is impossible.
Each component may force a different period. The original
[diagonal reversal theorem](../tensor/diagonal.md) gives the contradiction
by taking a common lag. Masked Jen already suffices for this particular
readout.

The computational gain comes from extending **only components that
can still vary** one cell to the east at a time. Every true path with
aperiodic output survives each deletion after some finite prefix.
[Proof, prior work and independent checks](recurrent.md) explain why
this handles widths far beyond a full strip graph.

### One black run and one white run

[Dyer's theorem](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd)
leaves 81 pairs. Six had separate earlier exclusions. We find five
additional computational exclusions relative to those sources.

| Black ticks | White ticks | Least period | First decisive width |
|---:|---:|---:|---:|
| 7 | 4 | 11 | 45 |
| 7 | 8 | 15 | 37 |
| 7 | 9 | 16 | 59 |
| 3 | 14 | 17 | 50 |
| 7 | 11 | 18 | 33 |

The remaining **70** pairs fit in eight lines.

| Black ticks | White ticks left by these results |
|---:|---|
| 1 | 1–6, 8 |
| 2 | 1–5, 7 |
| 3 | 1–13 |
| 4 | 1–6 |
| 5 | 1–7 |
| 6 | 1, 3–13 |
| 7 | 2, 3, 5–7, 10 |
| 8 | 1, 3, 5–15 |

Seven blacks followed by **ten** whites remains open even though nine
and eleven both fail. Interpolating between excluded words would be unsafe.

## Scope of the census and how to check a word

* **Short periods.** The [primitive census](data/periods.csv) covers every
  length 2 through 18, one representative per rotation. Of 31,040 words,
  602 close, including all 30 words in the kit's
  [certificate table](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30StripCertificateTable.lean).
  That figure includes earlier results. It is a count for this test, with
  no claim to priority. A second implementation reproduced both component
  counts and vertex counts on all 6,619 levels of the 602 exclusions.
* **Sparse periods.** [The other census](data/sparse.csv) starts from a
  necessary vocabulary of 138,691 words with one to four whites.
  It allows powers. At a changed white, scan backwards. If the preceding
  run of r blacks ends at distance d from the change, the kit's
  [relay proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FivePairRelay.lean#L299-L392)
  requires r < need(⌊d/4⌋+1). Each arc so far, ending at the change,
  also satisfies the original span ceilings 9, 23, 48, 139. A chunk
  consumes a white and the blacks before it. The enumerator prints a
  cyclic rotation starting one white earlier. [shortlist.py](shortlist.py)
  tries all allowed run lengths at each step. Each word needs just
  **one** viable placement of the changed white. The wider strip
  computation leaves 24,525 words. The largest surviving lengths by white
  count are 9, 23, 47, 80. The last figure, unlike 82, is computational.
* **Which phases?** Applying only the spacing, relay and moving-wall
  conditions leaves exactly one possible changing phase in
  [54 short](data/phases.csv) and [11,384 sparse](data/phase-sparse.csv)
  candidates. These two lists overlap. The spacing pass alone excludes
  no further clock. Independent kit skeletons can pin more phases.
* **Limits.** A line in a lift file starts with the word, then lists
  `variable_vertices:variable_components` for successive widths.
  Only `0:0` certifies exclusion. The initial short run uses width 32
  or 16,000 vertices. Later passes use different budgets. The rows in
  [exclusions.csv](data/exclusions.csv) point to the decisive traces.
  In a capped run the last nonzero count is inconclusive. The free
  exterior can support paths a finite seed never produces. Even the
  alternating clock still has 3,997,256 variable vertices in three
  components at width 32. The actual single-seed orbit would have to
  sustain the specified reversals inside such a component at every
  width. The remaining obstacle is compatibility with the finite left
  edge and the actual right half.

### Reproduction

From this directory, with Python 3, C++17 and Lean 4.35.0, run the desired check.

```sh
python3 phases.py 11111110000    # seven blacks, four whites
python3 phases.py 1010           # reduced to the alternating clock
python3 report.py                # reconstruct the lists from the raw data
python3 phases.py                # reconstruct the two phase summaries
python3 replay.py                # independent check of every short exclusion
bash reproduce.sh                # regenerate raw searches and compare counts
python3 check.py                 # build dependencies and kernel-check local results
```

The word tool uses the supplied starting phase, removes repeated copies
and checks the recorded tables and local inequalities. A remaining word
can still be ruled out by a different result. Import CSV words as text
to preserve leading zeros.

For a prebuilt kit use `python3 check.py --kit-olean PATH`, where PATH
contains the `Ruliology` directory. Local replay used cached dependencies
with the two new wall-potential modules compiled from the
[pinned kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/README.md).
The nine local modules, including the two diagonal dependencies, passed
compilation with warnings treated as errors and `leanchecker`. Budget
about 6 GB for the largest strip proof. No large SCC table has been
certified in Lean. [The technical audit](recurrent.md) gives independent
commands for full graphs and selected physical histories.
