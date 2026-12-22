# How far east can a pair of columns hear?

[Four outcomes](README.md) · [Wave.lean](Wave.lean) · [Defect.lean](Defect.lean) · [WaveBasin.lean](WaveBasin.lean)

Write the five cells `11100` over and over. A step of Rule 30 shifts this
row two sites west. Number its phases 0 through 4 from the first black.
Reading one site farther east adds one to the phase. Waiting one tick
adds two. Along a fixed column the two whites in every five readings
are separated, so there is never an empty event.

Suppose two neighbours j, j+1 follow this wave for N **readings**, counting
the starting row. We do not initially know the cells on either side.
How long before we can be certain of a cell in the **starting row**?

| Cell on that row | Distance m from j+1 | First sufficient N, uniformly over phases |
|---|---:|---:|
| j+2 | 1 | 21 |
| j+3 | 2 | 24 |
| j+4 | 3 | 27 |
| j+11 | 10 | 48 |
| j+1+m | m ≥ 1 | **3m+18** |

The forced cell is the bit predicted by continuing the spatial wave.
Some phases reveal it much sooner. The last date in each bound matters.

## How the wrong bit hides

Put phase 2 at site 0, so the reference expects black there.
Use the reference at every negative site. Starting at zero, write the
six bits below. Question marks can be filled arbitrarily.

    sites           -7 … -1 | 0 … 5
    wave            1110011 | 100111 …
    delayed error   1110011 | 010001 ? ? ? …

One row works for **every** distance. Site −1 first disagrees at tick 20,
site −2 at 23 and site −3 at 26. Each disagreement is a white cell where
black was expected. The preceding tick was already white. Thus the arrival
of this error is the first empty event at that site. At distance m the event
is the transition from tick 3m+16 to tick 3m+17.

What travels? On tick zero, site 0 is the first departure from the wave.
The first departure moves **east** to +3 at tick 1 and +5 at tick 2.
There it is white in phase 1. Whenever a departure has that form, the
entire row strictly west of it still matches the wave for two further
ticks. Three ticks later a white departure in phase 1 appears one site
farther west. Rule 30 forces this irrespective of the eastern cells.
This proves `all_delays_sharp` and `first_empty5`. Taking the pair at
−m−1, −m gives `pair_delay_sharp` after translation.

The launch word is necessary as well. If the observed pair is still
correct for 3m+17 readings but the original cell at distance m is wrong,
its reference phase must be 2 and the six initial cells there must read
`010001`. This is `unique_launch` with its parameter set to m−1.
Sufficiency above assumes the full wave to the west. The necessity
direction only needs the observed pair.

## Why a twenty-first reading works

The earlier [Three.lean](../../../population/events/Three.lean) result
`east` advances a pair one step east at a cost of one date at the start
and three at the end. So five readings tell us the next eastern cell on
the **second** row. Its counterexample to retaining the first row still
applies at five readings.

Use that result four times on a 20-reading window. At offset t = 1 to 4,
the pair at j+t, j+t+1 must agree with the wave. At offset 5, site j+5
is still fixed. What remains possible if the original j+2 is wrong?

The right-going diagonal reads only twelve initial sites. The observed
pair fixes two. Requiring the wrong bit fixes a third. For five possible
phases and nine remaining bits, the kernel checks 5 × 512 assignments
by the recurrence

    c(t,i) = x(s+t, j+t+i)
    c(t+1,i) = rule(c(t,i), c(t,i+1), c(t,i+2)).

Every survivor forces the six-bit word above **and** a wrong cell at
j+6 on date s+5. A twenty-first reading extends the earlier theorem
one more step, fixing precisely that cell to the correct value.
This proves `original`. Now that the first date is known, one step east
costs only the final three dates. Iterate `same_start` to prove `reach`.

## From two columns to an entire row

A travelling pair that continues forever forces every starting cell
east by `reach` and every starting cell west by the existing `west_many`.
So its entire starting row is exactly periodic. The earlier triple
theorem `band_pair` supplies such a pair **one tick after** any three
neighbours begin an infinite run of active events. Conversely, once the
whole wave occurs, every triple is active forever.

That one tick cannot be dropped. The row with a single black every five
sites has an initial triple `010` around a black. The next triple is
`111` and the entire next row is the wave. All three transitions into
`111` are active.

The [period test](periods.md) now applies. For a fixed west, at most one
east admits any uninterrupted triple, even with site and start date
left unspecified. If there is one, no east permits a constant column.
In particular, **any spatially aperiodic initial row** has an empty event
arbitrarily late in every fixed triple. A checkerboard with a single
eastern defect illustrates why this need not happen in every column.

This does not assume or prove that two active columns alone follow
the wave. The recovery theorem assumes the observed pair follows
the given travelling word. The third active column supplies that word.
[R350](../../../population/events/choice/README.md#how-the-repair-reaches-back-any-distance)
already uses a three-tick moving condition to repair a centre deadline.
Its phase-1 condition controls later output bits. Here the first wrong
phase-2 cell and its five neighbours classify the maximum delay.
