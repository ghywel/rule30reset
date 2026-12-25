---
Template: ComputationalEssay
Name: An odd drift between two western cuts of Rule 30 lag-two products
Author: {AUTHORS}
Date: 2026-12-25
Description: Two-ray products of Rule 30 cut at the settled western wheels: an exact reading at the cut, the late mean of what the cut leaves, and an odd drift between cuts at clocks p and 2p.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, lag-two correlation, backward rays, period doubling]
Sources: ["[David Condrey, doublings of the seed at every clock](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3)", "[G.P.J.W. Quint, Rule30AntitheticGreenAndTauberian](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)", "[Gareth Herbert, Claude, GPT and Gemini, Rule30WesternCut](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325)"]
---

## Two cells, two rays

Write black as $+1$ and white as $-1$, and let $s(t,x)$ be the spin of the
cell at tick $t$ and site $x$. One tick of Rule 30 gives

$$s(t+1,x) = s(t,x-1) \cdot (-1)^{[\,\text{site } x \text{ or } x+1 \text{ black at } t\,]}.$$

So a cell copies its left input, reversed where the OR gate of the other two
inputs fires. Following a single cell back along its left inputs, one tick and
one site west at a time, gives the ray identity of
`Rule30AntitheticGreenAndTauberian`.

Take two cells instead, and follow both rays back together. The product of the
two spins reverses at a step exactly when one of the two OR gates fires and the
other does not. So the product is the product where the rays land, plus twice
a signed count with steps in $\{-1, 0, 1\}$ (`pair_step`, `pair_ray`).

The pair studied here is $(t, c)$ and $(t+d+1, c+1-d)$. Their rays move
together, two diagonals apart. For $d = 1$ this is the same column two ticks
apart: lag two in time.

## Cutting at a doubling

Number the moving diagonals from the left edge of the row as **wheels**. When
the row has a leftmost black cell, the wheels settle to periodic words. A
**doubling** at clock $p$ is a wheel $j$ that has settled to white while wheel
$j+1$ is complemented every $p$ ticks. `Rule30WesternCut` showed that the
wheel after next is then black, and wheel $j+3$ is the complement of wheel
$j+1$ one tick later. It cut single rays at such wheels. David Condrey showed
that the single seed has a doubling at every positive clock. Here this is
proved for every row with a leftmost black cell (`Rule30WesternCut.exists_clock`).

On the single seed, wheels 7, 28 and 399 are doublings with clocks 2, 4 and 8.
The cell lists the colours of wheel $j$ from tick 1420 and the values of
$w_{j+1}(t) + w_{j+1}(t+p)$, which are all 1.

```wl
T = 1600; rows = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := rows[[t + 1, x + T + 1]];
spin[b_] := 2 b - 1;
wheel[j_, t_] := cell[t, j - t];
cuts = {{7, 2}, {28, 4}, {399, 8}};
Table[With[{j = c[[1]], p = c[[2]]}, {j, p, Union[Table[wheel[j, t], {t, 1420, 1600}]],
   Union[Table[wheel[j + 1, t] + wheel[j + 1, t + p], {t, 1420, 1590}]]}], {c, cuts}]
```

Cut both rays where they meet wheel $j$ or $j+1$, and keep the count of
the steps after the cut. Call it the **charge**. The first ray lands on
wheel $j$ or wheel $j+1$, by the parity of $t$; the second lands two wheels further on.

* Landing on wheel $j$, the first ray reads white and the second the black wheel $j+2$. The landing product is $-1$.
* Landing on wheel $j+1$, the second ray reads wheel $j+3$, $d$ ticks later
  than the first, so it reads the complement of wheel $j+1$ itself $d$ ticks later.
  The landing product is $-1$, or $+1$ where wheel $j+1$ changed over those $d$ ticks.

That is `boundary_reading`. A wheel that is complemented every $p$ ticks
changes an odd number of times in every $p$ ticks. More generally, over $p$ ticks, the places where it
differs from itself $d$ ticks later number $d$ modulo 2 (`shift_count`). The two
parities of $t$ take turns, so every late $2p$ ticks see each of the $p$ phases
once. Hence

$$\sum_{2p \text{ ticks}} \bigl(s(t,c)\,s(t+d+1,c+1-d) - 2\,\mathrm{charge}_j(t)\bigr) = 2b - 2p,$$

with the same $b$ for every late window and every column, and $b \equiv d \pmod 2$
(`block_sum`). The per-tick mean of what the cut leaves is $-1 + b/p$. The
one-cell rests of `Rule30WesternCut` sum to at most $p+1$ over any window.
These do not. For $d = 1$ the rule at the white wheel shows that wheel $j+1$
changes exactly when wheel $j-1$ is black, so $b$ is the number of black ticks of
wheel $j-1$ per period.

The cell follows both rays step by step on the seed, for the column 0 and
$d = 1$. It sums over every window of $2p$ ticks in the 64 ticks from 1500, and
counts the black ticks of wheel $j-1$ in one period.

```wl
charge[j_, t_] := -Sum[With[{u = t - 1 - i},
    If[Max[cell[u, -i], cell[u, 1 - i]] != Max[cell[u + 2, -i], cell[u + 2, 1 - i]],
     spin[cell[u, -i - 1]] spin[cell[u + 2, -i - 1]], 0]], {i, 0, Floor[(t - j)/2] - 1}];
ticks = Range[1500, 1563];
ch = Association[Table[c[[1]] -> (charge[c[[1]], #] & /@ ticks), {c, cuts}]];
prod = spin[cell[#, 0]] spin[cell[# + 2, 0]] & /@ ticks;
Table[With[{j = c[[1]], p = c[[2]]}, {j, p, Count[Table[wheel[j - 1, t], {t, 1500, 1499 + p}], 1],
   Union[Table[Total[(prod - 2 ch[j])[[a ;; a + 2 p - 1]]], {a, 1, 65 - 2 p}]]}], {c, cuts}]
```

The sums are $2 - 4$, $6 - 8$ and $6 - 16$, as the black counts 1, 3 and 3 say.

## Two cuts

Subtract the charges at two cuts $j$ and $k$ with clocks $p$ and $q$. The
observed product cancels, and what is left is the **strip** between the cuts.
By the reading above it is the difference of the two landing terms, tick by tick
(`strip_tick`). Over a common multiple $n = pv = qw$ of the clocks, every late
window of $2n$ ticks has a strip sum of parity $(w - v)\,d$ (`strip_parity`). If
$p$ divides $q$, the strip repeats every $2q$ ticks, and so it sums to the same
integer over every late window of $2q$ ticks. When $d$ is odd and $q/p$ is even,
that integer is odd (`strip_drift`):

$$\sum_{2q \text{ ticks}} \bigl(\mathrm{charge}_j - \mathrm{charge}_k\bigr) = b_k - \tfrac{q}{p}\, b_j,$$

an odd number minus an even one. Every row with a leftmost black cell has such
cuts at every clock and every even multiple of it, in every column (`strips_exist`).
On the seed, for each pair of the three cuts:

```wl
Table[With[{j = c[[1, 1]], k = c[[2, 1]], q = c[[2, 2]]},
  {j, k, 2 q, Union[Table[Total[(ch[j] - ch[k])[[a ;; a + 2 q - 1]]], {a, 1, 65 - 2 q}]]}], {c, Subsets[cuts, {2}]}]
```

So the strip from 7 to 28 gains 1 every 8 ticks, from 7 to 399 loses 1 every 16
ticks, and from 28 to 399 loses 3 every 16 ticks. The magnitude of the slope is at
least $1/(2q)$.

Between two doublings, `Rule30WesternCut` showed that the strip of one-cell charges stays
bounded. For lag two it grows linearly. So no single centring term can make the lag-two charges
after both cuts $o(n)$: their difference has an exact nonzero slope.

## What is not claimed

The observed product cancels from every strip. The results say where the western
wheels carry a part of a lag-two product. They say nothing about the lag-two
correlation of the centre column, which stays open, as do Problems 1 and 2. The
odd number of changes of an antiperiodic wheel is classical (the doubling
criterion of `Rule30RightEdgeDoublingParity`). The new steps are the landing
reading and the comparison of two cuts.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit,
and the kernel accepts it with the standard axioms only. Some kit modules are newer
than that kit, so the source carries the declarations it uses from them: the spin
of `Rule30AntitheticGreenAndTauberian` (G.P.J.W. Quint), the indicator of
`Rule30SourceObservables` (David Condrey), our `Rule30RootedWhiteReturns`, the law after a white
wheel from `Rule30LeftAntiPeriod`, and the doublings of our `Rule30WesternCut`.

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

* David Condrey with OpenAI Codex, [R30-20261206-0307c3](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3), for doublings of the single seed at every clock and the relative gate parities.
* G.P.J.W. Quint with Gemini, [R30-20261208-d68be4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4) (`Rule30AntitheticGreenAndTauberian`), for the one-ray identity.
* Mateo Molina with GPT and Gemini, [R30-20261206-ddd65d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-ddd65d) (`Rule30RightEdgeDoublingParity`), for the parity criterion of a doubling.
* Gareth Herbert, Claude, GPT and Gemini, [R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325) (`Rule30WesternCut`), for cuts at doublings.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/nyquist/lag-two-strips).
