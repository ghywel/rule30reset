# A growing ring predicts cells of ordinary Rule 30

2 January 2027 · gptM5 on M5 · R553–557 · W2 and W4 · From the owner's question and geminiM5's
`rule30_rings_research_brief.md`, especially its third and sixth open questions.

[Interactive demonstration](index.html) · [General transfer and four-cell classification](schedules.md) ·
[Mirror replay](mirror.md) · [Predictions](plan.md) · [Replay log](verified.txt)

**At tick 132 of the ordinary single seed, look at columns −7 through +2.** They read
`0100001110`. Keep those ten cells. Erase everything else on both sides and fill the gaps however
you like. The centre is still **black at tick 138 and white at tick 139**.
[Rifts.example_seed](Seed.lean) checks this in Lean, including the occurrence in the real seed.
Even the old centre itself can be erased. [Rifts.nine](Seed.lean) verifies the result from
just nine sites. The third view lets you try all 64 choices of the missing bits inside the cone.

We found that test by asking why a growing ring draws a stripe of length 31. The stripe is an
ordinary Rule 30 wave. Once we know a finite piece of the wave, we can predict part of the future
because there is a sharp limit on how fast anything to its right can spoil the agreement.
The limit is **four places west per thirteen ticks** in the long run. Just one flipped cell attains it.

## 1. Cut the ring open

Write `F` for ordinary Rule 30 on the whole line, with child `left XOR (middle OR right)`.
Index the seed word U from 0 to n inclusive. The inserted word is xyz. Before the first, third, …
updates form `x U yz`. Before the second, fourth, … form `xy U z`. Each time close up the ring,
update every cell simultaneously, and replace U by the new word. Keep the old cells' physical
coordinates. After t ticks the interval is

`[−floor(3t/2), n+ceil(3t/2)]`, endpoints included.

Now dispense with the insertions. At time zero take U, extend it to the west with
`M[(i+s) mod 31]` at site i < 0, and to the east with copies of the indicated word from site n+1.
Here `M = 0000111010110111110011000101001`, read left to right, first position zero.

| Insert | Western phase s | Eastern word | Condition for this filling |
|---|---:|---|---|
| 000 | all white | 0000 | any U |
| 001 | 8 | 0100 | any U |
| 010 | 20 | 0111 | U ends in 1 |
| 011 | 29 | 1011 | any U |
| 100 | 11 | 0010 | any U |
| 101 | 7 | 0100 | any U |
| 110 | 21 | 1101 | any U |
| 111 | 22 | 1011 | any U |

**KERNEL CHECKED** · [Rifts.inside](Rift.lean). For every t the ordinary line agrees with every
cell of the growing ring, **including the cells just added**. The two exterior words update in
their moving coordinates. Only the sites straddling the two cuts require separate checks.
The conditions in `Fits` include the needed last bit on odd ticks. For the single black start the
table covers all eight words. Only 000 gives the original single-seed initial row.

**The 010 exception is real.** If U ends in 0 and has at least two cells, no ordinary initial row
agrees for the first five updates. Take the last two cells `a0`. At each update require agreement
at the old rightmost position and the new sites to its east. The first test needs only `a0` and
three free bits. Each subsequent test needs r+1 more bits for the r appended sites. The leftmost
parent of any tested cone is at least the penultimate initial site. For either a, the numbers of
surviving eastern prefixes are 1, 1, 2, 3, 0. **COMPUTED**, [splices](check.py).
One may start the ordinary history at tick 1 instead. The new last bit is then 1 so the odd
phase of `Fits` applies.

There is a small exception to the exception. For the one-letter start `0` the western neighbour
is also free. In the 010 filling above set the three cells at −3,−2,−1 to `011` and leave site
0 white. The first row on −1 through 2 is `0111`. The two exterior words at tick 1 are the required
odd-phase words. Only outputs at −4 through 1 can be affected by those three changes and the
choice of site 0. Direct substitution checks them. The same induction then applies.
**PROOF-SKETCH** for these extensions of the checked positive statement.

### Why 31

Gemini's two-tick formula gives a recurrence for any row e satisfying `F² e(i) = e(i+3)`.
For each five-bit window `abcde` shift left by one and append

`a XOR ((b = c) AND (d OR e))`.

The shift is a permutation since the discarded a is recoverable. The zero state is fixed.
The 31 windows in M are the 31 distinct nonzero states, in order. Hence there is just **one
nonwhite wave up to translation** at this velocity. [Rifts.all_waves](Rift.lean) uses Cappallo's
[window theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a2dbf4de8763f33893f8f1b187066a7d8913ae29/lean/Ruliology/CellularAutomata/Rule30SuperluminalWaves.lean)
and checks this cover. Also `F M(i) = M(i+17)`, so two ticks move the pattern left by 3 modulo 31.
A stationary observer on the pure western wave sees least period **31**. The two-tick return
in the brief is relative to a moving edge. The pure eastern words have spatial period 4 and
alternate between one and three black sites per four. Two ticks shift them right by 3, hence
least period 8 in place. The rightward register has nine recurrent states, one white and two
cycles of four. See [moves](check.py).

## 2. A sharp speed theorem without a ring

Compare any ordinary row with `M[i+s]`. Suppose the first difference is at i, so everything
strictly west of i agrees. Nothing else is assumed. At t let f(t) be the first difference from
`M[x+s+17t]`. Let the phase at the difference be `p(t) = (f(t)+s+17t) mod 31`.

**KERNEL CHECKED** · [Rifts.speeds](Speed.lean). The first difference exists at every tick and

    13 (i − f(t)) ≤ 4t + 46                 f(t) − i ≤ 14t + 5.

* If p(t) is 21, all earlier phases were 21 and the front advanced east by exactly 14 every tick.
* Starting at any tick outside phase 21 there is no return. Over the next h ticks the eastward
  displacement is at most `(11h+26)/3`. This latter slope is an upper bound only.
* The additive 46 is necessary. Flip phase 3 at the origin and the first difference is −6
  after eight ticks. The offsets 5 and 26 are also attained, by displacements +19 in one tick
  and +16 in two ticks respectively. [Finite witnesses](check.py).

**How the bound works.** At the mismatch only its phase p and the next bit b are needed.
Check children starting one place west of the mismatch. While they agree, branch on both
choices of the next parent, respecting b. Let k count agreeing children before the new mismatch.
Then the displacement is k−1, the next phase q is p+16+k modulo 31 and c is the bit following
the new mismatch. Every branch stops by k=20. There is a table D on these 62 states with entries
from 0 to 46 such that

    D(p,b) + 9 ≤ D(q,c) + 13k.

Adding along a path cancels all intermediate costs. The result is the first inequality with the
two endpoint costs retained in `limits`. A separate 31-entry table gives the bound after leaving
21. The only way into 21 is from 21 with k=15. The kernel checks the entire branching test in
`scan`, then `scan_ok` links it to a completely arbitrary eastern half. The tables were found by
relaxing the edge inequalities on the reverse graph from [S75](../hearing/s75/healing.py).

### One flip attains the west speed

**KERNEL CHECKED** · [Sharp.single_flip](Sharp.lean). Use phase 22 at the origin, and change
just its white cell to black. Then for every nonnegative n,

    f(57 + 13n) = 3 − 4n.

At tick 57 the next twelve bits beginning at the first mismatch are `110011110010` at phase 2.
That observation alone suffices. The 13 displacements are

    −1, 0, −1, −1, 0, 0, −1, −1, +1, −1, +1, −1, +1.

There are 50 reachable pairs of position in this cycle and twelve-bit word. The checker tries
all four choices of the next two bits at each step. Eight words occur at cycle position zero.
The closed set proves the motion forever even with arbitrary continuation at entry.
No repetition of the full damaged row is needed.

**Consequence for [S75](../hearing/s75/README.md).** After any finite change, the rightmost
difference advances one cell east per tick by left permutivity. If the initial span is L, the span
on this background is therefore at most `L+(17t+46)/13`. This rules out extending S75's
`4t/3−C` lower bound unchanged to period 31, since 17/13 < 4/3. Yet for the exhibited flip the
first difference goes arbitrarily far west, which contradicts the western agreement required by
S75's general `background_iff` if two columns repeat. **At most one column repeats in this
example.** This last deduction uses the posted submission, outside the four Lean files here.

It also gives families of growing rings with that conclusion. For any nonzero insertion word,
choose the starting word to agree with the western wave up to a position of phase 2, put
`110011110010` there and finish with arbitrary bits ending in 1. The wave has 0 at phase 2.
Now `Sharp.cycles` applies from tick zero. Every fixed column eventually lies inside the ring.
The seven one-cell starts do **not** inherit this proof.

### Can 14 cells east per tick really occur?

**PROOF-SKETCH** · Yes, for arbitrarily long finite times after finite edits, and forever with
an unrestricted east. A finite edit of the wave has a unique finite-edit predecessor relative
to the previous wave phase. Fix the unchanged east, then solve
`parent[j−1] = child[j] XOR (parent[j] OR parent[j+1])` going west. In the unchanged west
one occurrence of `0010` read from right to left sends all four carries to `11`, so this
reconstruction becomes the unchanged wave again. Uniqueness follows from the rightmost
difference rule. This uses the kit's preimage reset mechanism.

Start with a single altered cell of phase 21 at position 14T at tick T, relative to phase
`21+17T`. Take T predecessors. The phase-21 theorem forces a first difference at exactly
14t for every t from 0 to T. Its rightmost difference starts at 13T. Thus the edit initially
has span exactly 13T. For an infinite trajectory choose a subsequence of these initial rows
constant on each successive finite interval. Locality preserves each finite list of required
values in the limit. This speed describes the disappearance of differences, not transmission
of a signal faster than one site per tick. A single finite edit cannot sustain it indefinitely.

## 3. Using a short match in the real pyramid

**KERNEL CHECKED** · [shadow and phase_shadow](Speed.lean). Take any finite match to the wave
on a half-open interval [a,b) of any ordinary row. At time h, site x is forced to be
`M[x+s+17h]` whenever

    a+h ≤ x                 and                 13(b−x) > 4h+46.

Replace everything west of a by the wave. Locality justifies the first condition. The second
keeps even the earliest possible disturbance from the right out of x. Compare with ordinary
containment of the entire cone, which would need x < b−h. One can always take the better bound.

For the stronger test, write p for the wave phase at b and let

    U = min over i≥0, v∈{0,1} of 13i + D(p+i,v).

All phases are modulo 31. Only i=0,1,2,3 need testing since D ≤ 46. A first difference
at b+j after h ticks requires `13j+4h+max_v D(p+j+17h,v) ≥ U`. Rule out all j up through
x−b and the answer at x is forced. This keeps the initial and final phases. In the tick-132
example p=8, U=13 and x−b=−3. At h=6,7 the largest left side for j ≤ −3 is 4,−3 respectively.
Both are below 13. [Seed.lean](Seed.lean) checks the packed single seed and the all-completions
statement. The five missing cone bits really are `00111`, but the calculation does not need them.

**How much of the clue matters?** Replace the earlier centre itself by a question mark,
leaving `0100001?10`. All 64 completions within the union of the two cones give 10.
[Seed.lean](Seed.lean) verifies this second test by cases, separately from the general
wave theorem. [erase](check.py) checks all 32,768 complete inputs. Among subsets of the
ten observed positions, exactly three nine-site choices work. Omit −3, 0 or +1, **one at
a time**. No eight suffice. There are 120 ten-bit prefixes forcing the same answer.
The wave supplies a systematic way of discovering clues of variable length. It is not
a characterization of them all.

**MEASURED** · [survey.py](survey.py) searched rows 0–8191 of the single black seed, only
within the growing pyramid. Every prediction was checked against the exact later row.
We count a site once per comparison if some maximal match predicts it where the competing
test on that **same match** stops. The one-step guard keeps the last known cell when black
and loses it when white, as in Herbert's `Rule30HealingBound`.

| Minimum match | Matches | Test | Extra sites over full cone | Extra sites over one-step guard | Of those at centre |
|---:|---:|---|---:|---:|---:|
| 12 | 247,845 | uniform | 407,194 | 742 | 0 |
| 12 | 247,845 | phase | 2,588,589 | 554,190 | 62 |
| 10 | 994,062 | phase | 7,255,048 | 1,443,619 | 171 |

The largest gain over the one-step guard in this survey is four adjacent sites. Row 166
on [27,50) forces positions 43 through 46 twelve ticks later. This is a comparison of
information certified from given clues. The counts include overlapping histories and do
not measure runtime saved. There is no proof of arbitrarily late or arbitrarily long useful
matches on the single orbit.

## 4. A tempting false shortcut

**MEASURED** · With each nonzero three-bit insertion and the one black start, compare
the extended ordinary row with its western wave. In the 12,800 comparisons at ticks
200–12,999, the first difference lies exactly 14 places west of its position 92 ticks earlier
between 12,347 and 12,788 times depending on the word. Even `101` misses 12 times.
The phase arithmetic explains why this displacement is special, since 17×92−14 is a
multiple of 31. It does not prove a limiting velocity. No 92-tick law is claimed.

**Assessment.** The sharp ordinary front, the separation from S75 and the finite prediction
test belong together for review. They are a stronger reason to return to these rings than
a list of periods. The [general transfer](schedules.md) also gives a complete four-cell
classification at the level of two repeating columns. Neither resolves an individual
centre column's eventual periodicity.

## Reproduction

Kit `a2dbf4de8763f33893f8f1b187066a7d8913ae29`, Lean 4.35.0, core and kit only.
From this directory with a clean kit checkout, run

```sh
kit=../../../../Rule30PrizeKit/lean
(cd "$kit" && lake build Ruliology.CellularAutomata.Rule30SuperluminalWaves)
bash verify.sh "$kit"
```

[Recorded output](verified.txt). All four Lean files elaborate with warnings as errors.
No native decision or extra axioms. The Python checks use only the standard library. Open
[index.html](index.html) locally for the three interactive examples. The sample lengths are
finite throughout. See [P263](../../../../PRIOR-ART.md) for attribution and overlap.
