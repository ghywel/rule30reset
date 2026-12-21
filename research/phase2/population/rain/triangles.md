# Every interior birth comes from a run of deaths

**PROOF-SKETCH.** Compare two successive rows at fixed sites. Mark
births B, survivors L, deaths D and unchanged whites ·. A run means a
maximal consecutive interval. The basic white triangles are familiar
from [Wolfram's notes on Rule 30](https://www.wolframscience.com/nks/notes-2-1--rule-30/).
Here the question is which deaths account for which later births
and how long the newborns live.

## Follow one run

Let q consecutive deaths occur at sites i,…,i+q−1 on tick t. Their
parent black run was exactly q+1 sites, starting at i−1. That first
black survived. Everything else in its run died. Look immediately east
of the parent run.

* If there was exactly one white before another black, it stays white
  and the black survives. Take c = 1. This is precisely a disappearing
  `101`, with parent ending `1101`.
* Otherwise the first white is born. Take c = 0.

The deaths therefore create a bounded white gap of width **w = q+c**
starting at i. Each h from 1 to floor(w/2) predicts two births at tick
t+h, at sites i+h−1 and i+w−h. The tips have three forms.

| Width | Fate | Parent at the decisive step |
|---|---|---|
| 1 | Immediate new `101`, with history L D B | `01100` |
| 2m, m ≥ 1 | Adjacent births on tick t+m | `1001` |
| 2m+1, m ≥ 1 | Twins on tick t+m, forming a new `101` | `10001` |

**Proof of completeness.** A gap of size at least two has births
at both ends and stays white strictly inside. The old gap either
disappears or has a unique child gap two sites narrower with both
boundaries born. An old one-white gap persists with two survivors or
is incorporated into a death run's gap. All other new bounded gaps
come from deaths, with a survivor on the west. To recover a particular
interior birth, follow its parent gap back. When both bounding blacks
were born, pass to the unique wider gap. Otherwise a gap able to give
births must have a death run at its start. The seed has no initial
gap. Dates strictly descend, so the origin is unique. For an arbitrary
finite start, also include all initial gaps.

The full future slate for a run includes the [lifetimes on both slopes](clocks.md).
Even an odd gap's last white has a known first birth date. **Attribution
stops at the tip.** That middle birth belongs to the fresh gap created
when the western black of its `101` dies. Counting it against the old
triangle as well would duplicate it.

Let W(s) be the multiset of widths launched on date s. The single
seed's total number of births on date t ≥ 1 therefore obeys

    B(t) = 2 + 2 sum over 1 ≤ s < t of #{ w in W(s) with w ≥ 2(t−s) }.

The leading two are the expanding edges. This is a count of active
triangles. A present row specifies many future contributions, leaving
births due to gaps yet to open undetermined by this list alone.

**MEASURED.** [Bitwise replay](triangles.py) through tick 16,384
matched [67,080,030 interior births](triangles.txt) by time and site
without missing or duplicating one. The 33,561,491 runs launched by
then split into 8,375,483 direct starts, 16,781,329 adjacent tips
and 8,404,679 twin tips, including pending tips. All 10,936 outstanding
births were checked through tick 16,402.

For comparison, sample the start of a death run in the child of an
independent fair parent. The run starts over the second black of
`011`. Subsequent bits give Pr(q = n) = 2^(−n), n ≥ 1, and c is an
independent fair bit. Hence Pr(w = 1) = 1/4, Pr(w = n) = 3/2^(n+1)
for n ≥ 2. The three tip probabilities are 1/4, 1/2 and 1/4, and a
run schedules two births on average. This comparison assumes no
fairness of the single seed.

## The nine runs at tick 32

| Death sites | Extra white | Width | End of the triangle |
|---|---:|---:|---|
| −30 | 1 | 2 | Adjacent at 33 |
| −27…−25 | 0 | 3 | Twins at 33 |
| −21 | 1 | 2 | Adjacent at 33 |
| −15…−14 | 1 | 3 | Twins at 33 |
| −6…−4 | 0 | 3 | Twins at 33 |
| 3…5 | 0 | 3 | Twins at 33 |
| 12…14 | 1 | 4 | Adjacent at 34 |
| 17 | 1 | 2 | Adjacent at 33 |
| 24…31 | 0 | 8 | Adjacent at 36 |

All nine give two births at 33. Two older width-five gaps from 31
give the other four interior births at 33. With the two edges, that
is 24. The [independent age calculation](rebound.md) gets the same
answer. The final run accounts for births at (24,31), (25,30),
(26,29) and (27,28) on ticks 33 through 36.

## The eight deaths repeat forever, with four phases of lifetimes

For a positive date t write t = 2^k u with u odd. Let R(j,t) read
the row at depth j from the moving eastern edge. By the kit's
[rows_at_powers_of_two](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L764-L779),
depths 1 through J(k) are white and the next is black, with J(k) ≥ k.
For every such u the whites are **all deaths**. Indeed,

    R(j,t) = R(j,t−1) XOR (R(j−1,t−1) OR R(j−2,t−1)).

Starting from depth zero black, the zeros force parent depths 1
through J black in order, then depth J+1 white. The physical sites
of the deaths correspond to parent depths 0 through J−1. The parent
at depth J survives. Thus arbitrarily long runs of deaths and
arbitrarily long alternating sequences of western slope lifetimes
are guaranteed in the seed. For k = 0 the gap is empty.

The first widths for k = 0,1,… are 0, 2, 3, 5, 6, 8, 14, 15, 23.
For k = 5 we can say exactly which lifetimes recur. Here are the
[eighteen eastern sites](flips.txt), west to east, computed by the
recurrence above from R(0,0) = 1 and all other depths white.

| t mod 256 | Depths 17 through 0 | Extra ticks at depth 9 | Western newborns | Eastern newborns |
|---:|---|---:|---|---|
| 32 | `010010101000000001` | 5 | 0, 5, 0, 5 | 1, 1, 1, 0 |
| 96 | `001010101000000001` | 7 | 0, 7, 0, 7 | 1, 1, 1, 0 |
| 160 | `000010101000000001` | 5 | 0, 5, 0, 5 | 1, 1, 1, 0 |
| 224 | `111010101000000001` | 6 | 0, 6, 0, 6 | 1, 1, 1, 0 |

The kit's [per_23](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L676-L690)
and [period inheritance](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L342)
give period 256 for these depths. Every required alternating suffix
and its first break fit inside the table. Thus these four rows
exhaust the possibilities at odd multiples of 32. The lifetime list
has least period four when sampled every 64 ticks.

### When does the western slope carry overlapping lives?

For J ≥ 2, call the positive value in the two-cycle a. It exceeds
one precisely when the parent at depth J+3 is **white**. Write b for
the parent at J+2 and c for the parent at J+3. The three child bits
at depths J+1,J+2,J+3 are 1, NOT b, c XOR b. For b = 1 the first
has two extra ticks or more precisely when c = 0. For b = 0 the first
has none, and the next western birth has two or more precisely when
the second bit survives, again c = 0.

If J(k+1)−J(k) ≥ 3, the tested bit repeats at every odd multiple
by its period dividing 2^(k+1). It can have **either** fixed value.
If the difference equals two, the tested depth is the first of
exponent k+2. Its [half-period complement](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L387-L394)
makes these two cases alternate on successive odd multiples.
[Direct verification](slopes.txt) followed 1,647,060 such births on
both sides through 2²⁰. This argument leaves open whether the
overlapping case occurs for unbounded k. Arbitrarily long sequences
of births with alternating lifetimes need no such extra hypothesis.
