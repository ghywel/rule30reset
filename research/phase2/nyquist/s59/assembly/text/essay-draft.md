---
Template: ComputationalEssay
Name: Period doublings cut the settled left side of Rule 30 out of every column's balance
Author: {AUTHORS}
Date: 2026-12-24
Description: What the settled western diagonals of Rule 30 leave of a column's balance and of its periods, and where a bias or a period of the centre would have to come from.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, Problem 1, cellular automata, left diagonals, period doubling, density]
Sources: ["[G. P. J. W. Quint and Gemini, Additive Null Green's Functions, Western-Cone Defect Equivalences, and Tauberian Moment-Ray Laws](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)", "[G. P. J. W. Quint and Gemini, Left-Diagonal Anti-Periodicity](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-5da074)", "[Rule30RootedWhiteReturns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean)", "[Eric S. Rowland, Local Nested Structure in Rule 30](https://www.complex-systems.com/abstracts/v16_i03_a04/)"]
---

## Biased western wheels and the balance of the centre

Start Rule 30 from one black cell and follow the picture's left edge.
Number the cells of each row eastward from the edge, starting at 0. Cell
number $j$ of every row together form a moving diagonal, which we call
wheel $j$ because it soon repeats. Many wheels are heavily biased. Wheel 7
settles to white for good, and wheel 9 to black.

The centre column reads wheel $t$ at tick $t$. Problem 2 asks whether the
fraction of black cells in this column tends to one half. What contribution
do the settled western wheels make to that fraction?

This essay computes it exactly. Most of it cancels by itself. What
survives is one number for each pair of neighbouring wheels, and that
number is zero wherever the period doubles with an even clock. The same
calculation then says where a period of the centre would have to come from.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 400];
wheel[j_, t_] := rows[[t + 1, 401 - t + j]];
Column[Table[Row[{"wheel ", j, "  ", Row[Table[wheel[j, t], {t, 300, 331}]]}], {j, 6, 11}]]
```

## A signed count along a ray

Write $\sigma = +1$ for black and $\sigma = -1$ for white. One tick of
Rule 30 satisfies

$$\sigma(t+1,p) + \sigma(t,p-1) = 2\,d(t,p),$$

where $d$ is $+1$ if row $t$ reads `100` around site $p$, $-1$ if it reads
`000`, and $0$ otherwise. All eight neighbourhoods are checked at once.
Quint and Gemini proved this identity and applied it repeatedly along a
backward ray. After $m$ steps down and west,

$$\sigma(t,p) = (-1)^m\,\sigma(t-m,p-m) + 2\sum_{i<m} (-1)^i\, d(t-1-i,\,p-i).$$

They ran the ray out of the picture, where every cell is white. We stop it
earlier. Each step moves two wheels west. So for $t \ge J$ a ray from the
centre at tick $t$ meets wheel $J$ or wheel $J+1$, whichever has the parity of $t$, after
$\lfloor (t-J)/2 \rfloor$ steps. The sum then holds exactly the count on
wheels after $J$. The one cell left over is the total contribution of all
the wheels up to $J$.

At tick 12 with $J = 7$ the ray takes two steps. It counts $d$ at tick 11
on wheel 11 and at tick 10 on wheel 9, and stops on wheel 8 at tick 10.

```wl
s[t_, p_] := 2 rows[[t + 1, 401 + p]] - 1;
d[t_, p_] := With[{a = 401 + p}, (2 rows[[t + 1, a - 1]] - 1) (1 - rows[[t + 1, a]]) (1 - rows[[t + 1, a + 1]])];
ray[t_, m_] := Sum[(-1)^i d[t - 1 - i, -i], {i, 0, m - 1}];
steps[cut_, t_] := Max[0, Floor[(t - cut)/2]];
{s[12, 0], (-1)^2 s[10, -2] + 2 ray[12, 2], steps[7, 12]}
```

## The drift of a cut

Add this over many ticks. Successive even ticks stop on the same wheel at
successive times, and the sign $(-1)^m$ flips each time. So the wheel
enters through its **alternating sum**

$$A_j = \sum_{\tau=S}^{S+P-1} (-1)^\tau\, w_j(\tau),$$

taken over one period $P$. We take $P$ even so that the signs repeat too.
A wheel of one solid colour has $A_j = 0$, however biased it is. That is
where the bias goes: a constant colour is counted with a plus and a minus
in turn. Only a pattern that keeps step with the alternation survives.

Call what the wheels up to $J$ leave of the column at each tick its *rest*. The theorem
`prefix_drift` says that in the centre column every $2P$ ticks add exactly

$$(-1)^J\,(A_J - A_{J+1})$$

to the accumulated rest, from an explicit tick onward. The same holds in every column
of every row in which these two wheels repeat, with the sign fixed by
$J$ and the column's distance from the edge. By `rest_bounded_iff` the
accumulated rest is bounded exactly when $A_J = A_{J+1}$.

For the first cuts of the single seed, the average drift per tick after settling is:

* 0 at cuts 0, 1, 5, 7, 8, 9 and 14;
* 1/2 at cuts 2, 3 and 4;
* −1/4 at cuts 10 and 13;
* −1/2 at cuts 6, 11 and 12.

The rest at cut 2 gains half a unit per tick on average once settled.
If the centre has limiting density one half, twice the charge beyond
that cut must average minus half a unit per tick. The law was compared with
directly summed charges at all 401 cuts from 0 to 400 and agrees exactly.
Here are the first fifteen: the cut, the rest gained over 16 ticks, and the
same number from the two alternating sums.

```wl
rest[cut_, t_] := s[t, 0] - 2 ray[t, steps[cut, t]];
alt[j_] := Sum[(-1)^t s[t, j - t], {t, 200, 207}];
Grid[Table[{cut, Sum[rest[cut, t], {t, 200, 215}], (-1)^cut (alt[cut] - alt[cut + 1])}, {cut, 0, 14}]]
```

## Three balanced cuts at every doubling

The zeros at 7, 8 and 9 are no accident, and neither are those at 28, 29
and 30 or at 399, 400 and 401. Suppose wheel $J$ settles to white, and
the bit on wheel $J+1$ at each later tick is complemented $p$ ticks
afterwards. The period doubling of the left side goes back to Rowland.
Three things follow.

* Wheel $J$ is constant, so $A_J = 0$.
* Wheel $J+1$ reverses after $p$ ticks. If $p$ is even the signs do not, so
  the two halves of its double period cancel and $A_{J+1} = 0$.
* The rule now makes wheel $J+2$ black for good, and wheel $J+3$ the
  opposite colour to wheel $J+1$ one tick earlier. Both sums are zero again.

So the cuts at $J$, $J+1$ and $J+2$ are all balanced. The theorem
`doubling_window` gives more than a zero average: over *every* later
window, of any length and in any column, the rests add up to at most $p+1$ in
size. If the doubling holds from tick $S$ and the column is $D$ sites from
the reference edge, any window from tick $2(S+p+3)+J+D$ on will do. In
direct simulation the largest sum is exactly 3 at the doubling with
$p = 2$ and exactly 5 at the one with $p = 4$, in each of seven columns
tried, so the bound cannot be lowered in general. At $p = 8$ it is 5
against a bound of 9.

The clock must be even. The first doubling of the single seed is at wheel
2 with $p = 1$, and there the accumulated rest grows by half a unit per tick
on average.

```wl
total[cut_] := total[cut] = Accumulate[Table[rest[cut, t], {t, 0, 399}]];
cuts = {2, 6, 7, 28}; colours = {Blue, Orange, Darker[Green], Red};
Graphics[MapThread[{#2, Line[Transpose[{Range[400], total[#1]}]], Text[Row[{"cut ", #1}], {#3, #4}]} &,
   {cuts, colours, {300, 300, 60, 340}, {120, -110, 22, 22}}],
  Frame -> True, FrameLabel -> {"ticks", "accumulated rest"}, AspectRatio -> 1/2, ImageSize -> 480]
```

The cuts at 2 and 6 drift. Those at 7 and 28 stay near zero. Over the
windows that start at tick 30 or later the largest sum at cuts 7, 8 and 9
is 3, and from tick 110 it is 5 at cuts 28, 29 and 30.

```wl
spread[cut_, a_] := With[{acc = total[cut][[a ;;]]}, Max[acc] - Min[acc]];
{Table[spread[c, 30], {c, 7, 9}], Table[spread[c, 110], {c, 28, 30}]}
```

## From the first tick, and beyond any depth

The window bound starts at an explicit tick. Before it, the sum can change
by at most a fixed amount per tick, so the whole history has a bound too.
Let the doubling hold from tick $S$, and let the column be $D$ sites from
the edge the wheels are counted from. For every $n$ and all three cuts, `doubling_total` gives

$$|\,2B(n) - n - 2C(n)\,| \le 2S + 3p + J + 7 + D + 2D^2,$$

where $B(n)$ counts the column's black cells before tick $n$ and $C(n)$ is
the signed count beyond the cut.

Every row with a leftmost black cell has doublings at even clocks beyond
any wheel (`exists_doubling`). The reason is a counting argument in the kit:
a settled strip can be run backwards from two neighbouring wheels, so only
finitely many wheels can share one period. The first wheel to break a period
comes straight after a white one.

A doubling also dates itself. Suppose that from some tick on wheel $J$ is
white and wheel $J+1$ is complemented every $p$ ticks. Run backwards, the rule
gives every wheel up to $J$ the period $p$. Run forwards, each of these wheels
takes up that period within $p$ ticks of the one before. So the doubling holds
from tick $J\cdot p$ at the latest (`doubling_early`), on every row that is white to
the left of the reference edge. A reviewer of the first version of this entry
suggested the argument. For the centre of the single seed $D = 0$, and the
bound is at most $2Jp + 3p + J + 7$.

The cut may therefore move as $n$ grows. Choose doublings $J(n)$ with even
clocks $p(n)$ in any way with $J(n)\,p(n) = o(n)$. A column has density one half
exactly when its count beyond the cut is $o(n)$ (`balance_slow`). A fixed $J$
is allowed. So is the deepest doubling with $(Jp)^2 \le n$, or $J = 7$ while $n$
is too small for one, and this choice grows without limit. For the
centre column of the single seed the left side of this equivalence is
Problem 2 (`problem2_iff_beyond`). `balance_along` is the same statement with
the dates and clocks left free, so an earlier date for a doubling lets the cut go deeper.

The two doublings at wheels 7 and 28 hold from ticks 2 and 31, within the
dates 14 and 112 that $J\cdot p$ gives. The list gives the largest
value of the left side for $n \le 400$ at each cut, and the bound at $J$.

```wl
largest[J_, S_, p_] := {Table[Max[Abs[total[J + i]]], {i, 0, 2}], 2 S + 3 p + J + 7};
{largest[7, 2, 2], largest[28, 31, 4]}
```

## Between two doublings

Take two doublings, with clocks $p$ and $q$. Each cut leaves little over a
late window, so the wheels between them count for little too. By
`strip_window` their signed count over any later window of any column is at
most $(p+q+2)/2$ in size. The distance between the doublings does not matter.
For wheels 8 to 28 the bound is 4. For the centre, over windows between
ticks 110 and 400, the largest sum is 3.

```wl
strip = (total[28] - total[7])/2;
Max[strip[[110 ;;]]] - Min[strip[[110 ;;]]]
```

So each doubling settles one more block of wheels, up to a few units. What
stays unknown always lies beyond the last cut.

## Periods, after any wheel

The rest at a single tick is one reading of wheel $J$ or $J+1$, with a sign.
After $2P$ more ticks the ray stops on the same wheel $P$ ticks later, and the
sign is the same because $P$ is even. So the rest itself repeats every $2P$
ticks (`rest_period`), at every cut, whether it drifts or not.

Let $q_J(t)$ be the signed count on the ray from tick $t$, on wheels after
$J$ only. A cell's $\sigma$ is the rest plus $2q_J(t)$. From a late tick on, the
column therefore has a period divisible by $2P$ exactly when $q_J$ has it
(`period_beyond`). Any period can be multiplied up to one of these.

On a row with a leftmost black cell, every pair of neighbouring wheels has a
common even period. Hence, in every column and after every wheel $J$, the
column is eventually periodic exactly when $q_J$ is (`periodic_iff_beyond`).
Problem 1 says that the centre of the single seed is not eventually
periodic. For each $J$ it is therefore the statement that
$q_J$ is not eventually periodic (`problem1_iff_beyond`). The rest up to
$J$ does not affect whether a period exists. For a single lag the theorem
compares only multiples of $2P$.

At cut 10 the two wheels have period 4. The cell compares the centre with
itself 8 ticks later, and $q_{10}$ with itself 8 ticks later. They fail at
the same ticks.

```wl
q[cut_, t_] := ray[t, steps[cut, t]];
differ[f_] := Select[Range[200, 260], f[#] != f[# + 8] &];
{differ[s[#, 0] &] === differ[q[10, #] &], Length[differ[s[#, 0] &]]}
```

## What remains open

At a fixed doubling, the signed count beyond the cut equals half the
column's imbalance up to a bounded error. For the moving cuts in
`balance_slow`, the error is sublinear in the number of ticks. Thus the
settled block contributes zero to the limiting density through this
identity. Problems 1 and 2 remain open. Their equivalents concern the
periodicity and cumulative size of the count beyond the cut.

A cut between doublings usually does drift, so its block of wheels cannot
simply be dropped. At 306 of the first 401 cuts the drift is not zero.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's
kit, and the kernel accepts it with the standard axioms only. Four pieces are
newer than that kit, so the source carries them: the ray identity of
`Rule30AntitheticGreenAndTauberian`, stated here for every row, the descent of
periods and the law after a white diagonal of `Rule30LeftAntiPeriod`, stated
here for any recurrence, the counting lemma of `Rule30RootedWhiteReturns`, and
the step by which a clock crosses one wheel in `Rule30ClockReach`.

This version replaces R30-20261224-d3b325, which dated a doubling by
$2^{J+1}$ and asked for $2^{J(n)} = o(n)$.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

```wl
heads = {HEADS};
AssociationMap[rule30Submission[#]["TypeForm"] &, heads]
```

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, heads]
```

```wl
rule30Submission[First[heads]]["KernelCheck"]
```

## References

* G. P. J. W. Quint and Gemini, [Additive Null Green's Functions, Western-Cone Defect Equivalences, and Tauberian Moment-Ray Laws for Rule 30 Problem 2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4), for the signed identity, its iteration along a ray and the uncut equivalence.
* G. P. J. W. Quint and Gemini, [Left-Diagonal Anti-Periodicity and Unbounded Asymptotic Density-1/2 Diagonals](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-5da074) (kit module `Rule30LeftAntiPeriod`), for the period or colour-reversal alternative, the descent of a period to earlier diagonals and the single-seed black and shifted-complement law (the last two extended here to arbitrary rows).
* Gareth Herbert, Claude and GPT, [Rule30RootedWhiteReturns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean), for the escape from any fixed clock and the black diagonal two after a white one.
* Gareth Herbert, Claude and GPT, [Rule30ClockReach](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab813/lean/Ruliology/CellularAutomata/Rule30ClockReach.lean), for how a settled clock crosses one more diagonal.
* Troy Lowry, [Rule30AgedLeftDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30AgedLeftDiagonals.lean), for the recurrence and its clocks on every row.
* Eric S. Rowland, [Local Nested Structure in Rule 30](https://www.complex-systems.com/abstracts/v16_i03_a04/), Complex Systems 16 (2006), for the doubling of the left diagonals' periods.
