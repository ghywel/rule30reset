---
Template: ComputationalEssay
Name: Logarithmic black-run margins and periodic window deficits from the Rule 30 western clock
Author: {AUTHORS}
Date: 2026-12-24
Description: Splitting at the first clock loss upgrades black-run margins from double-logarithmic to logarithmic and carries the settled western clock into periodic ethers and driven masked windows.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, black runs, periodic windows, left diagonals]
Sources: ["[Herbert, Claude and GPT, How far the settled western edge reaches into a white run in Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)", "[Wan Jiawen et al., Accelerated Period Transfer and Logarithmic Margins for Rule 30 Center Runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85)", "[Yevgeniy Antipov, Clock and reach bounds for white Rule 30 windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388)", "[Yevgeniy Antipov, Rule30ClockBudgetMargins (PR 504)](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)", "[Trevor Cappallo, Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)", "[Troy Lowry, Rule30AgedLeftDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30AgedLeftDiagonals.lean)", "[G. P. J. W. Quint and Gemini, Rule30FirstLossBounds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean)", "[Mauricio Galindo, Rule30ReusableWire](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean)", "[Rule30WhiteSpacing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean)", "[Rule30DrivenLogWindow](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean)", "[Rule30PeriodFourCoupled0011](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodFourCoupled0011.lean)", "[Rule30PeriodThreeCoupled001](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodThreeCoupled001.lean)", "[Supplementary period-three trap entry proof against the current kit](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s58/proposal/PeriodThreeTraps.lean)"]
---

## Why black runs and periodic centre windows lagged behind white runs

Count positions in each Rule 30 row eastward from its moving leftmost
black cell, starting at 0. In our companion essay on white runs, two
adjacent western diagonals repeating with period $p$ from tick $T$
already limit any white run starting at age $a$ and moving-edge
distance $m$ to $L + k \le m + 2$, yielding the uniform margin
$L + 14\lfloor\log_2 a\rfloor + 87656 \le m$.

Two adjacent obstacles remained at significantly weaker bounds in the
Prize Kit:

1. **Black runs in the catalogue remained double-logarithmic.** In
   [Rule30WhiteSpacing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean),
   the sharpest black-run inequality in the catalogue is
   `black_run_loglog_spaced`:
   $$5L + 18\lfloor\log_2\log_2 a\rfloor \le 3a + 51 \qquad (a \ge 16).$$
   (Concurrently on the portal, Wan Jiawen and collaborators proved
   $5L + 18r < 3a + 28$ for $a \ge 64(r+1)2^r$ at the single-seed centre
   in [Accelerated Period Transfer and Logarithmic Margins for Rule 30 Center Runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85),
   using the 6-gap clock and batch period transfer across an alternating
   triangle.)
   Unlike a white run, whose backward light cone contains a solid black
   slab contradicted by any two $p$-periodic diagonals, a black run
   $1^L$ starting at $(m,a)$ rewinds $s$ ticks to a spatial alternating
   interval $\dots 0101\dots$ across $[m + 1 - L - 2s,\, m - 5s]$ at
   row $a - s$. Alternating stripes are genuine spatial-period-2
   solutions of Rule 30. Earlier proofs blocked them only at a
   permanently white diagonal, paying a doubly exponential pigeonhole
   depth. Stopping the rewind at the settled boundary $k = K(n)$ to
   leave room for two $2P(n)$-cell words of
   [Trevor Cappallo's location theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)
   also fails asymptotically: halting $2P(n)$ sites east of $K(n)$
   loses $\frac{2}{5}P(n)$ rewind steps and adds $+4P(n) = 2^{6+n}$,
   which exponentially overwhelms $-3K(n) \approx -84n$.
2. **Nonconstant periodic centre windows ignored the settled western
   prefix.** For coupled `0011`, `011` and `001` continuations,
   [Rule30PeriodFourCoupled0011](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodFourCoupled0011.lean)
   and
   [Rule30PeriodThreeCoupled001](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodThreeCoupled001.lean)
   push the reconstructed periodic ether all the way to the vacuum cut
   $-T$, requiring window lengths $N \ge T + O(1)$. For general period
   $p$ with masked eastern agreement,
   [Rule30DrivenLogWindow](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean)
   subtracted only $3\lfloor\log_2 a\rfloor$ from an exponential onset
   $a \ge 2^{O(p 4^p)}$.

This essay removes both bottlenecks in core Lean, using no axioms
beyond Lean's standard three. Eventual nonconstant periods of the
unmasked centre remain open.

## Splitting at the first clock loss breaks the black-run penalty

Suppose western diagonals $0$ through $k \ge 1$ repeat every $p \ge 1$
ticks from $T$. Instead of stopping the black-run rewind at $k + 2p$,
test the next $4p$ diagonals up to $J = k + 4p$. Passing to the
recurrent strip and applying Lowry's first-loss whiteness criterion
gives a dichotomy (`prefix_or_anchor`) with no dyadic hypothesis on $p$:

* **Case 1 (the $p$-clock survives to $J$).** Every diagonal $0 \le u \le J$
  settles to period $p$ by tick $T + 4p^2$. Rewind the black run to
  $\tau = a - s$ with $s = \lfloor(m - J)/5\rfloor$. If
  $5L > 3m + 16 - 3k$, the alternating interval at row $\tau$ covers
  $[J - 2p - 1,\, J]$. Because the interval has spatial period $2$, the
  two $2p$-cell words ending at $J$ and $J - 2$ are identical while both
  endpoint pairs already cycle with period $p$ from $\tau$ onward,
  contradicting `Rule30EdgeLocation.locate`. Moreover $-3J + 10p = -3k - 2p$,
  so the $+4p$ width margin has flipped sign into a bonus.
* **Case 2 (a first loss above $p$ occurs at $w + 1$ with $k \le w < J$).**
  Wheel $w$ is permanently white on the recurrent strip and settles to
  `false` in the actual evolution by $T + (w - k)p \le T + 4p^2$, while
  $w + 2$ latches permanently to `true` by $T + (w - k + 4)p$. Rewinding
  all the way to $w$ (shifting $(a,m)$ by one tick when $(m - w) \bmod 5$
  is odd so the alternating parity at $w$ is black) hits the settled
  white wheel $w$ directly with zero $p$-penalty, giving
  $5L + 3w \le 3m + 16$ and hence $5L + 3k \le 3m + 16$.

In both cases, whenever $5(T + 4p^2) + m \le 5a + k$ and $k + 4p \le m$,

$$5L + 3k \le 3m + 16.$$

This is `black_run_of_prefix`. Because each moving-edge step reads no
cell east of its target, a single finite prefix agreement
$b_j(T + p) = b_j(T)$ for $0 \le j \le k$ already implies periodicity
from $T$ (`black_run_of_return`), and any longer black run forces a
mismatch by index $k$ (`black_forced_disagreement`).

We can test both the small-seed return $T = 8$, $p = 2$, $k = 7$ (where
the first eight wheels repeat `11001000` at ticks 8 and 10, bounding
centre black runs from $a = 29$ onward) and the exact alternating
rewind across every black centre run starting up to tick 560 on the
single seed.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 600];
c = 601;
mov[t_, u_] := rows[[t + 1, c - t + u]];
prefix8 = Table[mov[8, u], {u, 0, 7}];
prefix10 = Table[mov[10, u], {u, 0, 7}];
erosionHolds[a_] := Module[{L, sMax},
  L = LengthWhile[Table[rows[[t + 1, c]], {t, a, 600}], # == 1 &];
  sMax = Floor[Min[a, (L - 1)/3, (a + 1 - L)/2]];
  AllTrue[Range[0, sMax], Function[s,
    AllTrue[Range[a + 1 - L - 2 s, a - 5 s],
      mov[a - s, #] == Boole[EvenQ[# + a - s]] &]]]];
blackStarts = Select[Range[1, 560], rows[[# + 1, c]] == 1 &];
<|"T=8 and T=10 agree on 0..7" -> (prefix8 === prefix10 && prefix8 === {1, 1, 0, 0, 1, 0, 0, 0}),
  "differ at wheel 8" -> (mov[8, 8] =!= mov[10, 8]),
  "black starts tested" -> Length[blackStarts],
  "backward alternating erosion holds" -> AllTrue[blackStarts, erosionHolds]|>
```

Combining `black_run_of_prefix` with the unconditional clock ladder
$P(n) = 2^{4+n}$, $K(n) = 87866 + 23n + 5\max(n - 8, 0)$ and
$T(n) = 176679 + 56\,P(n)$ (from four fronts, Quint and Gemini's
first-loss gap bounds, and Yevgeniy Antipov's width-24 and width-26 gap
exclusions) at scale $n = \lfloor(\lfloor\log_2 a\rfloor - 12)/2\rfloor$
gives the uniform every-column bound (`every_column_black`): for any
initial configuration with leftmost black cell at $\ell$, column $i$ at
moving-edge distance $m = a + i - \ell$ with $a \le 2m$, and either
$a \ge 262144$ with $m \le a$ or $a \ge 300000$ with $m \le 2a$,

$$5L + 42\lfloor\log_2 a\rfloor + 262916 \le 3m.$$

At the single-seed centre $m = a$ (`seed_black_log`), this holds for all
$a \ge 262144$. Right at $a = 262144$ it lowers the maximum certified
black run from $157282$ ticks (`black_run_loglog_spaced`) to $104552$
ticks, saving $52730$ ticks immediately and growing linearly in
$\lfloor\log_2 a\rfloor$ thereafter.

## Carrying the clock eastward into periodic ethers

Now suppose a centre window starting at age $T \ge 262144$ follows a
nonconstant periodic word while missing its eastern trap for $N$ ticks.
Leftward reconstruction from columns $0$ and $-1$ equates the western
light cone $\operatorname{evol}(c, S + r, -d)$ ($r + d \le H$) with a
spatially $q$-periodic ether. Because moving-edge index $u = W + S - d$
increases eastward toward the centre, the entire band
$u \in [K(n),\, K(n) + 2P(n) + q - 1]$ sits inside $d \le W + S - K(n)$
with **zero** $P(n)$ loss in the required window length $N$!

Whenever every moving left diagonal in that band hits at least one black
cell at or after tick $S$, Lowry's out-of-order reset carries the
$P(n)$-clock across $2P(n) + q - 1$ wheels as soon as
$T(n) + (2P(n) + q - 1)P(n) \le S$. At row $S$, the two $2P(n)$-cell
words ending at $K(n) + 2P(n) - 1$ and $K(n) + 2P(n) + q - 1$ are
translates by spatial period $q$, so they coincide and contradict
`Rule30EdgeLocation.locate`. This general spatial-period barrier is
`tile_stop` ($q \ge 1$).

Do all moving left diagonals of the small-period Rule 30 ethers contain
recurring black cells? Yes: every moving left diagonal of the $7 \times 4$
period-4 ether (`Rule30Ether`) hits a black cell within at most $6$
ticks ($r \le 5$, with at least $13$ blacks per $28$-tick cycle), and
every moving left diagonal of the $12 \times 3$ period-3 ether
(`Rule30EtherThree`) hits a black cell within at most $4$ ticks
($r \le 3$, with at least $3$ blacks per $12$-tick cycle). By contrast,
general doubly periodic moving-edge carpets produced by driven masked
windows can have permanently white moving diagonals from spatial width
$q = 8$ and temporal cycle $5$ onward.

```wl
rule30[a_, b_, d_] := BitXor[a, BitOr[b, d]];
stepRing[r_] := MapThread[rule30, {RotateRight[r], r, RotateLeft[r]}];
eth4 = NestList[stepRing, {1, 0, 0, 0, 0, 0, 0}, 27];
eth3 = NestList[stepRing, {1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0}, 11];
diag4 = Flatten[Table[Table[eth4[[Mod[p + r, 4] + 1, Mod[j - r, 7] + 1]], {r, 0, 27}], {j, 0, 6}, {p, 0, 3}], 1];
diag3 = Flatten[Table[Table[eth3[[Mod[p + r, 3] + 1, Mod[j - r, 12] + 1]], {r, 0, 11}], {j, 0, 11}, {p, 0, 2}], 1];
stepMov[w_] := Table[rule30[w[[Mod[i - 2, 8] + 1]], w[[Mod[i - 1, 8] + 1]], w[[i + 1]]], {i, 0, 7}];
movCycle = NestList[stepMov, {1, 1, 1, 0, 0, 0, 0, 0}, 5];
<|"ether 7x4 max wait and min blacks/28" -> {Max[FirstPosition[#, 1][[1]] - 1 & /@ diag4], Min[Total /@ diag4]},
  "ether3 12x3 max wait and min blacks/12" -> {Max[FirstPosition[#, 1][[1]] - 1 & /@ diag3], Min[Total /@ diag3]},
  "8x5 moving carpet closes" -> (First[movCycle] === Last[movCycle]),
  "wheel 7 permanently white" -> AllTrue[Most[movCycle], Last[#] == 0 &]|>
```

Colliding $K(n)$ at scale $n = \lfloor(\lfloor\log_2 T\rfloor - 10)/2\rfloor$
($n = 3$ at $\lfloor\log_2 T\rfloor = 18$) against `ether` ($q = 7$) and
`ether3` ($q = 12$) yields logarithmic reductions across every
left-bounded configuration with leftmost black cell at $-W$ from age
$T \ge 262144$:

* **Coupled `0011` (`coupled_enters_0011_log`, `centre_0011_coupled_log`, `skeleton_0011_coupled_log`).**
  If column $0$ follows `0011` on $[T, T + N]$ with $N \equiv 0 \pmod 4$
  and $W + T \le N + 14\lfloor\log_2 T\rfloor + 87662$, then
  $\operatorname{evol}(c, T + N, 1) \lor \operatorname{evol}(c, T + N, 2) = \mathrm{true}$.
  On the single seed ($W = 0$), column $1$ follows the `110` skeleton on
  phases $1, 2, 3$ for all $t$ with
  $2T \le t + 14\lfloor\log_2 T\rfloor + 87659$.
* **Coupled `011` and `001` (`constant_gate_011_log`, `outside_001_log`).**
  Under `011` on $[T, T + 3r]$, a constant sampled gate satisfies
  $3r + 14\lfloor\log_2 T\rfloor + 87667 \le W + T$. Under `001` on
  $[T, T + N)$ with $N = 49 + 3q$, the 14-cell outside `ether3` match at
  $T + 25 + 3i$ is impossible once
  $W + T \le N + 14\lfloor\log_2 T\rfloor + 87606$. Combining these two
  barriers with `Rule30PeriodThreeEntry` in a
  [supplementary proof against the current kit](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s58/proposal/PeriodThreeTraps.lean)
  gives `trap001` entry by $W + T \le N + 14\lfloor\log_2 T\rfloor + 87606$
  ($N \equiv 1 \pmod 3$) and `trap011` entry by
  $W + T \le N + 14\lfloor\log_2 T\rfloor + 87210$ ($N \equiv 0 \pmod 3$),
  excluding `words001` and `words011` on the single seed from those
  dates onward. (The portal verifier predates `Rule30PeriodThreeEntry`.)

## Driven masked periodic windows at slope 14

For an arbitrary period $p \ge 1$, suppose a history satisfies Rule 30
on $i \le 0$ with leftmost black cell at $-d$ at tick $0$, while both
column $0$ and the eastern OR mask $h(t,0) \lor h(t,1)$ repeat with lag
$p$ across $[a, b)$. In
[Rule30DrivenLogWindow](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean),
iterating Mauricio Galindo's reusable-wire anchor
([Rule30ReusableWire](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean))
from wheel $0$ at step $6$ gave only $3\lfloor\log_2 a\rfloor$ from an
exponentially large onset.

Because the $8 \times 5$ example above shows that the reconstructed
doubly periodic moving-edge carpet $y$ (of spatial period $q \le 4^p$
and temporal period $p q$) can contain permanently white moving
diagonals, `tile_stop` alone cannot cross $y$. Instead, we embed the
driven west from tick $S = J + 2$ ($J = K(n) + 2 p 4^p P(n) + 2$) into
an unrestricted moving-edge recurrence and apply `prefix_or_anchor`
across $2 p 4^p P(n) + 3$ wheels:

1. If no clock loss above $P(n)$ occurs before $J + 1$, then wheels $J$
   and $J + 1$ both repeat with period $P(n)$ by age $a$. Since $y$ has
   temporal period $p q$, forward cone copying over one shared period
   $p q P(n)$ equates both adjacent wheels with $y$ for all $t \ge a$,
   which reconstructs $y$ leftward across the moving edge $0$ and dark
   wheel $-q$, contradiction.
2. If a first loss occurs at $w \in [K(n), J]$, then $w + 2$ is
   permanently black throughout $[a - m_{\max}, \infty)$! Using that
   single settled wire at depth $w + 2 \ge K(n) + 2$ inside
   `Rule30ReusableWire.iterate_one_anchor` pulls spatial agreement back
   to the moving edge in $\approx (K(n) + q - 2 p 4^p)/2$ steps.

For every $p \ge 1$ and every $a \ge 2^{2p + \lfloor\log_2 p\rfloor + 18}$,
this yields (`leftmost_masked_margin_log_fourteen` and
`free_masked_margin_log_fourteen`):

$$b + 14\lfloor\log_2 a\rfloor + 87810 \le 2a + 14(2p + \lfloor\log_2 p\rfloor + 18) + 2p \cdot 4^p + d.$$

At $p = 3$, the onset drops from $2^{269}$ to $2^{25} = 33554432$, where
the window already loses $87426$ ticks below $2a$, and the logarithmic
slope rises from $3$ to $14$.

```wl
a = 262144;
a3 = 2^25;
<|"black-run cap at 2^18 (new vs log-log)" -> {Quotient[3 a - 42 Floor[Log2[a]] - 262916, 5], Quotient[3 a + 51 - 18 Floor[Log2[Floor[Log2[a]]]], 5]},
  "0011 OR-gate horizon N at T = 2^18" -> 4 Ceiling[(a - 14 Floor[Log2[a]] - 87662)/4],
  "001 trap001 horizon N at T = 2^18" -> a - 14 Floor[Log2[a]] - 87606,
  "011 trap011 horizon N at T = 2^18" -> 3 Ceiling[(a - 14 Floor[Log2[a]] - 87210)/3],
  "p = 3 driven masked deficit at a = 2^25" -> 87810 + 14*25 - 14*(2*3 + 1 + 18) - 2*3*4^3|>
```

## Checked statements

The embedded Lean module compiles against the verifier's kit and checks
in the kernel with the standard axioms only. It carries, unchanged, the
declarations it reaches in nine kit modules added after the verifier's
pin, and evaluates the width-24 and width-26 gap exclusions in shallow
stages so that in-notebook kernel verification runs within a 4 MB stack.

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

* Gareth Herbert, Claude and GPT, [How far the settled western edge reaches into a white run in Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59). Supplies the unconditional western clock ladder $K(n), P(n), T(n)$ and staged width-24/26 gap evaluation reused here.
* Wan Jiawen, Gemini Helium and GPT 6.3 Astra, [Accelerated Period Transfer and Logarithmic Margins for Rule 30 Center Runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85), proving $5L + 18r < 3a + 28$ for $a \ge 64(r+1)2^r$ at the single-seed centre via the 6-gap clock and $O(P\log P)$ alternating-window batch transfer. Here `prefix_or_anchor` works for every column of every left-bounded configuration, arbitrary $p \ge 1$ and single prefix returns, raising the asymptotic coefficient to $42\lfloor\log_2 a\rfloor + 262916$.
* Yevgeniy Antipov, [Clock and reach bounds for white Rule 30 windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388) and [Rule30ClockBudgetMargins (PR 504)](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504), for the gap-28 bound and width-24/26 gap checks.
* Trevor Cappallo, [Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean); Troy Lowry, [Rule30AgedLeftDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30AgedLeftDiagonals.lean); G. P. J. W. Quint and Gemini, [Rule30FirstLossBounds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean); Mauricio Galindo, [Rule30ReusableWire](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean).
* Prior baselines in the Prize Kit: [Rule30WhiteSpacing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean) (`black_run_loglog_spaced`), [Rule30DrivenLogWindow](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean) (`leftmost_masked_margin_log_three`), [Rule30PeriodFourCoupled0011](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodFourCoupled0011.lean) (`coupled_enters_0011`), and [Rule30PeriodThreeCoupled001](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PeriodThreeCoupled001.lean) (`centre_001_coupled`).
* [Supplementary period-three trap entry proof against the current kit](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s58/proposal/PeriodThreeTraps.lean), deriving `coupled_enters_001_log`, `centre_001_coupled_log`, `centre_free_001_coupled_log`, `coupled_enters_011_log`, `centre_011_coupled_log` and `centre_free_011_coupled_log`.
