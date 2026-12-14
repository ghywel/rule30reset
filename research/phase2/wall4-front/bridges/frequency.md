# How many phases can miss a reset?

R172–R174 · 14 December 2026 · **COMPUTED** finite certificates and **PROOF-SKETCH** for their application to strips

A reset is a black run of length 1, 4, 7, … bounded by white cells. The first
two examples are `010` and `011110`. A tick **catches** if the whole word fits
inside the specified window. Otherwise it **misses**.

On a recurrent strip with a black left edge, **at least three fifths** of the
ticks in a whole clock cycle catch inside the two white intervals of Wall 3.
A different window, straddling the first clock loss, catches **at least three
quarters**. The distinction matters. The second window may reach left of both
intervals. Neither result decides the fate of one chosen phase.

## A time word tests both sides of a divider

Number cells from the advancing left edge. A wheel is one fixed index in
these coordinates. Suppose wheel $B$ stays white and $B+2$ stays black.
Write $Z(t)$ for the first child, wheel $B+1$, and $S(t)$ for the source,
wheel $B-1$. Rule 30 gives $S(t)=Z(t)\oplus Z(t+1)$.

At tick $t$, record $H$ readings of $Z$ ending at $t$ and $L$ more after it.
The resulting word gives two tests.

* **Left.** The last $L+1$ child readings give $L$ source bits. They determine
  all $2L$ cells immediately before $B$ on the marked tick. To see this,
  let $P_j(s)$ be wheel $B-j$ at tick $s$. Start with $P_0=0$, $P_1=S$ and use
  $P_{j+2}(s)=P_j(s+1)\oplus(P_j(s)\lor P_{j+1}(s))$. Each pair of steps
  costs one future reading. Reject if this row through $B$ contains a reset.
* **Right.** Start at tick $t-H+1$ with arbitrary bits on wheels $B+3$ through
  $B+w$. Evolve them forward using the recorded child, with $B$ white and
  $B+2$ black. Keep the history if **some** initial assignment avoids a reset
  between $B$ and $B+w$ on tick $t$. For a pinned endpoint require $B+w$
  white at every recorded tick. An open endpoint may have either colour.

Let $m$ be one if both tests pass, zero otherwise. A real miss requires $m=1$.
The tests allow extra histories, since successive right tests may choose
different initial assignments. This only raises the upper bound on misses.

## Why finitely many inequalities cover every clock

Each word is a directed edge from its prefix to its suffix, both one bit
shorter. Successive ticks follow consecutive edges. Assign a nonnegative
integer $V$ to each vertex and check on every edge $x\to y$ that

$$qg-p\le V(x)-V(y).$$

For ordinary readings $g=m$. For paired readings add the two values of $m$
for the word and its bitwise complement. The source differences are the same
in both. Starting at zero, increase $V(x)$ whenever an edge requires it.
The checker then verifies every inequality again. Summing over $N$ ticks
cancels all intermediate values, giving $q\sum g\le pN+\max V$. On a closed
walk the final term vanishes.

| $H,L$ | Left | Right $w$ | $g$ | $p/q$ | Edges per check | Largest $V$ |
|---|---:|---|---|---:|---:|---:|
| 9, 10 | 20 | 5–17 pinned, 18 open | ordinary | 2/5 | 524,288 | 18 |
| 10, 11 | 22 | 20 open | paired | 8/15 | 2,097,152 | 93 |
| 10, 12 | 24 | 20 open | paired | 1/2 | 4,194,304 | 13 |
| 9, 14 | 28 | 18 open | paired | 1/2 | 8,388,608 | 13 |

Each right width has its own potential and stays fixed throughout a walk.
At slope $2/5$ the maxima in order from 5 to 18 are
$6,0,10,15,3,0,10,6,12,13,18,18,10,18$.

## Which window is guaranteed?

Assume every finite prefix repeats from tick zero. To test early ticks,
translate them by a common period of the observed prefix until all $H$
past readings exist. If a left window reaches beyond wheel zero, pad with
white. The recurrence still holds there and the recurrent strip begins
`110`, so the only added positive run closed by a new white has length two.
It creates no extra catch.

1. **Wall 3.** Let $A,B,C$ be the three successive permanent whites, with
   the clock first failing just after $A$. For $B-A\ge20$, centre the
   ordinary test at $B$. Use $w=C-B$ when this is below 18 and crop to 18
   otherwise. The gap is at least five and $B+2$ is black by
   [geometry](Opposition.lean). The tested window lies inside $[A,C]$.
   Hence $5M\le2N+18$ for the number $M$ of misses in any $N$ ticks,
   and $5M\le2N$ over a common clock. The kit's
   [gap theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean)
   gives $B-A\ge21$ for positive exponents. At exponent zero the
   [small-clock theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30DoublingLanes.lean)
   already catches every phase in $[A,B]$.
2. **A window around the loss.** Centre the paired test at $A$. If $P$
   is the old clock, then the child $Z$ at $A+1$ has $Z(t+P)=1-Z(t)$.
   The two tests now bound actual
   misses at $t$ and $t+P$. For either $[A-24,A+20]$ or $[A-28,A+18]$,
   two $N$-tick windows displaced by $P$ have at most $(N+13)/2$ misses
   combined, counting overlaps twice. Over $2P$ ticks the child word returns
   to its starting vertex. The sum of $g$ is at most $P$. It counts each
   eligible child word twice, at its own tick and at the opposite phase.
   Thus at most $P/2$ of those $2P$
   ticks miss, even if deeper wheels have a longer period.
3. **Arbitrarily deep resets.** Of any $N$ fixed consecutive ticks, at
   least $(3N-18)/5$ have resets arbitrarily far along the strip. For each
   tick without that property there is a last possible reset depth. Choose
   a permanent white so far out that even its 20-wheel left window lies
   beyond all those finitely many cutoffs. Such whites exist by the kit's
   [unbounded anchors](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean).
   The ordinary open test forces the stated number of catching ticks.
   This gives lower density $3/5$. The paired estimate compares *different*
   ticks as the old clock grows, so this argument does not give $3/4$ here.

**A limit of the ordinary test.** The [eight-cell ring](misses.md#why-a-whole-family-of-ring-lengths-cannot-survive)
repeats in five ticks. The first two rows avoid resets everywhere. The last
three each have one per spatial period or more. Repeating the ring in space
therefore attains the three-fifths bound for the ordinary open window.
It has no rooted black edge and its clock is not dyadic. Sharpness for the
rooted strips does not follow.

## Reproduction

[frequency.py](frequency.py), [limits.py](limits.py) and
[quarters.py](quarters.py) build the original certificates. The separate
[C++ checker](frequency_check.cpp) enumerates initial rows on **both** sides,
checks that each source word comes from exactly one left row, and uses
in-place integer updates for the potential. It requires no input files.

```sh
c++ -std=c++17 -O3 frequency_check.cpp -o /tmp/frequency_check
/tmp/frequency_check
```
