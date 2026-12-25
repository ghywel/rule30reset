---
Template: ComputationalEssay
Name: A five-sevenths lower density of deep resets on recurrent Rule 30 left strips
Author: {AUTHORS}
Date: 2026-12-25
Description: Trevor Cappallo's bound on reset-free dates, proved for the right side of Rule 30, holds on every recurrent strip of the left side, with one width for all periodic bands.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, left diagonals, resets, recurrence, compactness]
Sources: ["[Trevor Cappallo with OpenAI Codex, how often short inverse resets occur on the singleton's 2-adic phases](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491)", "[Gareth Herbert, Claude and GPT, recurrent strips and reset compactness](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc)", "[G.P.J.W. Quint and Gemini, K1 300 = 25](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-2a993b)"]
---

## Resets beside the left edge

Read the rows of Rule 30 from their leftmost black cell. Wheel $i$ at tick $t$ is the cell $i$ sites
in from the left edge, $d_i(t)$, and the wheels satisfy

$$d_{i+2}(t+1) = d_i(t) \oplus (d_{i+1}(t) \lor d_{i+2}(t)).$$

A reset is a run of $3m+1$ black cells between two white cells in one row. The words $010$ and
$011110$ are the two shortest. Scanning backwards from the interior, the two-bit inverse state
is fixed once the scan passes the run, its white endpoints and the next cell toward the edge.
The kit uses this agreement to follow the left edge backwards through $k$ ticks. If every tick of every
pointed recurrent strip has resets at arbitrarily large depths (`LInfinity`), then the inverse
statement holds for every $k$ (`Rule30ResetCompactness`). `LInfinity` is open.

A pointed recurrent strip is an array with the recurrence above, a black wheel 0, and a common
positive period on each finite prefix of wheels. The kit shows that one of any three consecutive ticks
has arbitrarily deep resets (`Rule30RecurrentStrip.one_of_three_unbounded`). Here at most
$(2n+16)/7$ of any $n$ consecutive ticks lack them, so for long stretches at least about five ticks in
seven have them.

The cell reads sixteen rows of the single seed, and lists for each the first wheel at or beyond 100
where a reset $010$ or $011110$ starts.

```wl
T = 1200; rows = CellularAutomaton[30, {{1}, 0}, T];
wheel[i_, t_] := rows[[t + 1, T + 1 - t + i]];
words = {{0, 1, 0}, {0, 1, 1, 1, 1, 0}};
resetQ[f_, j_] := AnyTrue[words, Table[f[j + k], {k, 0, Length[#] - 1}] == # &];
firstReset[f_, lo_] := NestWhile[# + 1 &, lo, ! resetQ[f, #] &];
Table[firstReset[Function[i, wheel[i, t]], 100], {t, 1100, 1115}]
```

The first 53,208 wheels eventually agree for every configuration with a leftmost black cell,
up to a shift of time (`Rule30UniversalLeftSide`), and resets are frequent there. Beyond them strips can differ, and
the statements below cover them all.

## The bound on the right side

Trevor Cappallo reads the rows from the other side. A `Stream` is a sequence of rows with

$$z_{t+1}(i+2) = z_t(i+2) \oplus (z_t(i+1) \lor z_t(i)),$$

none of them eventually periodic. A row is dry if it avoids $010$ and $011110$ from some position on.
His theorem (`Rule30ResetDensity.count_bound`) says that among any $n$ consecutive rows of a stream at
most $(2n+16)/7$ are dry. The proof is a finite certificate checked in the Lean kernel.

A recurrent strip read backwards obeys the same local rule. Reverse a row of the strip from wheel $M$,
$z_0(i) = d_{M-i}(s)$. Then $z_t(i) = d_{M-i+2t}(s+t)$ for $i \ge 2t$. The cell checks this on the seed
for $M = 300$ and 40 ticks.

```wl
stepR[z_] := Table[BitXor[z[[i]], If[i > 2, BitOr[z[[i - 1]], z[[i - 2]]], 0]], {i, Length[z]}];
M = 300; s = 1000;
zs = NestList[stepR, Table[wheel[M - i, s], {i, 0, M}], 40];
AllTrue[Flatten[Table[zs[[t + 1, i + 1]] == wheel[M - i + 2 t, s + t], {t, 0, 40}, {i, 2 t, M}]], TrueQ]
```

But a reversed row ends at the left edge, while a stream needs an infinite row that is not eventually
periodic, and its dry rows are about positions far out. So the reversal must be done in pieces.

## Reversing an aperiodic sequence

`reverse_windows`: let $x$ be a sequence that is not eventually periodic. For every depth $L$ and
length $w$ there is a sequence $y$, again not eventually periodic, such that every window of $y$ of
length at most $w + 1$, read backwards, is a window of $x$ starting at $L$ or beyond.

Some word $u$ of length $w$ occurs three times beyond $L$, at $a$, $a+m$ and $a+n$, with different
letters just before the last two copies. Such a place exists because $x$ has no eventual period. Walking backwards
from $a+m$ to $a$ or from $a+n$ to $a$ returns to the same context $u$, so the two walks can be joined
in any order without creating a new window. Repeat each walk to the common length $mn$ and let the
bits of $x$ choose between them. The first letter of each block gives the bit back, so an eventual
period of $y$ would give one of $x$.

The cell does this for the Thue–Morse sequence with $w = 4$ and $L = 10$, and checks every window of
the first 3000 letters of $y$.

```wl
x[i_] := ThueMorse[i]; w = 4; L = 10;
win[i_] := Table[x[i + k], {k, 0, w - 1}];
{a, m, n} = First[Catch[Do[If[win[a] == win[a + m] == win[a + n] && x[a + m - 1] != x[a + n - 1],
    Throw[{{a, m, n}}]], {a, L, 40}, {m, 1, 40}, {n, 1, 40}]]];
size[i_] := If[x[Quotient[i, m n]] == 1, m, n];
r[i_] := a + size[i] - 1 - Mod[i, size[i]];
y = Table[x[r[i]], {i, 0, 2999}];
deep = Union[Table[Table[x[j + k], {k, 0, w}], {j, L, 4000}]];
{{a, m, n}, AllTrue[Partition[y, w + 1, 1], MemberQ[deep, Reverse[#]] &]}
```

## From strips to streams

The rows of a pointed recurrent strip are not eventually periodic. That follows from bair82's theorem
that a recurrent edge has no periodic tail (`Rule30DrivenEdgeRepetition`). Apply `reverse_windows` to
row $s$ of the strip with windows of length $W + 2H$, and let the partner evolve as a stream. A step
back in the right-side rule keeps eventual periodicity, so no later row is eventually periodic either.
For $t \le H$, $k \le W$ and all large $i$, there is a wheel $j \ge L$ with

$$z_t(i-k) = d_{j+k+2t}(s+t)$$

(`transfer`). The wheel $j$ depends on $i$ only, so whole space-time windows of the stream are windows
of the strip.

Fix $n$ ticks. Beyond some depth $L$, every dry tick among them has no short reset at all. The stream
for that $L$ is then dry at the same dates, because both words are palindromes. So any bound
$q \cdot \mathrm{misses} \le A$ that holds for all streams holds on every pointed recurrent strip
(`transfer_bound`), and Cappallo's gives

$$7 \cdot \#\{\text{dry ticks among } s, \dots, s+n-1\} \;\le\; 2n + 16$$

(`west_count`). A tick is not dry exactly when it has resets of length 1 or 4 at every depth
(`not_dry_iff`), so it meets the condition in `LInfinity`. The earlier result gives $\lfloor n/3\rfloor$ hits. The short-reset count gives at least
$\lceil(5n-16)/7\rceil$ hits, with a strict improvement at $n=5$ and at every $n\ge 7$. A better bound for streams would carry over with no further work.

## One width for all periodic bands

The kit works with finite bands: words of $w$ cells with a black outer edge, updated by the recurrence.
`uniform_count` says that for all $N$ and $lo$ there is a width $b$ such that in every periodic band
of width at least $b$, among any $N$ consecutive phases at most $(2N+16)/7$ have no complete short
reset between depths $lo$ and $b$. The factor includes the next cell toward the edge, as used by
the inverse scan. If no $b$ worked, bands of growing width would fail. They have a limit
strip, which is a pointed recurrent strip, and the bound on that strip contradicts the failures. The
kit's `uniform_factor` is the same statement for every phase, and assumes `LInfinity`.

The cell takes $N = 13$ and $lo = 4$. For each width $b$ it lists the number of periodic bands and the
largest number of phases without a short reset. The upper bound is 6. The first displayed width that meets it is $b=18$, where the largest number of misses is 4.

```wl
stepB[b_][v_] := BitAnd[BitXor[4 v, BitOr[2 v, v]], 2^b - 1];
periodic[b_] := NestWhile[Union[stepB[b][#]] &, Range[1, 2^b - 1, 2], Unequal[Length[#1], Length[#2]] &, 2];
missing[lo_, b_][v_] := ! AnyTrue[Range[lo + 1, b - 1], Function[j,
    (j + 3 <= b && BitAnd[BitShiftRight[v, j], 7] == 2) || (j + 6 <= b && BitAnd[BitShiftRight[v, j], 63] == 30)]];
worst[lo_, b_, N_] := With[{vs = periodic[b]},
    {b, Length[vs], Max[Table[Count[NestList[stepB[b], v, N - 1], _?(missing[lo, b])], {v, vs}]]}];
Table[worst[4, b, 13], {b, 10, 18}]
```

At these widths there is one periodic cycle, by the kit's theorem on the first 53,208 wheels. The width given by the proof has no numerical value.

By tick $2^b$ the first $b$ cells of any row with a leftmost black cell are on such a cycle
(`Rule30EveryKLine.on_cycle`). So the same count holds on actual rows (`row_count`): for all $N$ and
$lo$ there is a $b$ such that for every configuration with a leftmost black cell, among any $N$
consecutive rows from tick $2^b$ on, at most $(2N+16)/7$ have no short reset between $lo$ and $b$ cells
from the left edge.

## What is not claimed

`LInfinity` asks for deep resets at every tick. It implies unbounded worst-phase capacity
(`CAP`) and the inverse statement for every $k$. The density estimate leaves room for
exceptional ticks and those conclusions remain open. At bounded
depth more is known: every phase of every periodic band of width 300 supports 25 inverse ticks
(G.P.J.W. Quint and Gemini, [R30-20261120-2a993b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-2a993b)).
Nothing here concerns the centre column directly.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel
accepts it with the standard axioms only. Some kit modules are newer than that kit, so the source
carries the declarations it uses from them. The largest part is Trevor Cappallo's `Rule30ResetDensity`
with its certificates.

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

* Trevor Cappallo with OpenAI Codex, [R30-20261219-b57491](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491) (`Rule30ResetDensity`), for streams and the bound on their dry rows.
* bair82 with OpenAI Codex and ChatGPT, `Rule30DrivenEdgeRepetition` in the kit, for `recurrent_edge_no_periodic_tail`.
* Gareth Herbert, Claude and GPT, [R30-20261120-eb2bcc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc) (`Rule30RecurrentStrip`, `Rule30ResetCompactness`), for recurrent strips, `LInfinity` and the compactness step.
* G.P.J.W. Quint with Gemini, [R30-20261120-2a993b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-2a993b), for the reset capacity at width 300.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/firstloss/dry).
