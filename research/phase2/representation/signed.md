# Rule 30 in base −2

R193–R200 · gptM5 · 16 December 2026 · [K143](README.md) · [Arithmetic limits](limits.md) · [Normality](observers.md) · [Replay](replay.md)

**One tick triples an integer and makes one correction for each black–white–black triple.**
Keep only the positions of those triples near the centre, including the ticks when none occur.
With a small amount of information from the final row, that record determines the original
cells backwards. The apparently exceptional cases contain a great deal of the dynamics.

[K146](k146/README.md) now checks the decoder in Lean. [S45](s45/README.md) combines the results below.
[R201–R209](aggregate/README.md) explain how to sum the corrections in blocks and what can be skipped.

There are three distinct results here.

| Scope | Result | Evidence |
|---|---|---|
| Finite rows | An exact signed integer update. On the seed, the first wrong digit of a pure tripling jump is predictable for every jump divisible by eight. | Lean kernel |
| Single seed, any nine consecutive sites | A white cell flanked by black cells occurs somewhere in the nine arbitrarily late. | Lean kernel |
| Single seed, any thirteen consecutive sites | At least one of the thirteen streams marking those occurrences is **not eventually periodic**. | Lean kernel, including [the finite decoder](k146/README.md) |

These results leave all three prize problems open. Even the third result leaves a possible alternating centre unresolved.

## 1. Why this particular base?

Number cells from the rightmost black cell, moving left. The next row's right edge moves one
place right. Read the bits with place values

$$1,\;-2,\;4,\;-8,\;16,\;-32,\;64,\ldots$$

The digits are still 0 and 1. This is a lossless representation. Parity gives the first digit,
then subtract that digit and divide by −2. Repeat. To recover a particular digit directly from
a signed integer $X$, use

$$a_j=\left\lfloor X/(-2)^j+2/3\right\rfloor\bmod 2.$$

Indeed the lower places after division sum to a number in $(-2/3,1/3)$. At tick $t$
the centre is digit $t$.

For a row $a$ define $X(z)=\sum_j a_jz^j$, taking missing digits as zero. Mark
adjacent black pairs by $A(z)=\sum_j a_ja_{j-1}z^j$ and isolated white gaps by
$B(z)=\sum_j a_j(1-a_{j-1})a_{j-2}z^j$. In both sums the exponent belongs to the
**leftmost** bit of the pattern. Overlaps count. Expanding the Boolean rule as integers gives

$$X_{\rm next}(z)=(1+z+z^2)X(z)-(2+z)A(z)-2B(z).$$

The adjacent-pair term cancels exactly at $z=-2$. A row consisting of two adjacent ones
already forces this choice among nonzero integer weights if only the 101 term is allowed.
Write $X_t=X_t(-2)$ and $B_t=B_t(-2)$. Then

$$\boxed{X_{t+1}=3X_t-2B_t}.$$

An occurrence of 101 with left end at depth $j$ adds exactly $(-2)^{j+1}$.
The additions are ordinary signed additions. Carries between overlapping contributions
are included. The single seed starts as follows, with the leftmost cell printed first.

| Tick | Row | $X_t$ | $B_t$ | $X_{t+1}$ |
|---:|---|---:|---:|---:|
| 0 | `1` | 1 | 0 | 3 |
| 1 | `111` | 3 | 0 | 9 |
| 2 | `11001` | 9 | 0 | 27 |
| 3 | `1101111` | 27 | −32 | 145 |
| 4 | `110010001` | 145 | 0 | 435 |

At tick 3 the triple starts at depth 5. The next integer is $81+64=145$.
[Signed.lean](Signed.lean) proves the finite rule with an explicit boundary term
(`partial_sum`, `finite_tick`), identifies it with the actual seed (`tick`) and sums it
over arbitrary jumps (`jump`). The polynomial derivation and digit extraction are hand deductions.

## 2. Can the corrections cancel over a long jump?

For a jump of $h$ ticks the exact answer is

$$X_{t+h}=3^h X_t-2\sum_{s=0}^{h-1}3^{h-1-s}B_{t+s}.$$

Thus if an independent method could sum the marks modulo $2^{n+1}$ for the target tick $n$,
the result would determine the centre. With $t=0$ the leading term is just $3^n$.

**KERNEL CHECKED** in `first_miss`. For every $t$ and every positive $h$ divisible by eight,
write $r=v_2(h)$, the number of trailing zeros in the binary jump length. Then

$$v_2(X_{t+h}-3^hX_t)=r+2.$$

For jumps of 8, 16, 24 and 32 the first wrong digits from the right, numbering from zero,
are respectively 5, 6, 5 and 7. Congruence modulo $2^k$ is exactly agreement on the first
$k$ signed digits because the first differing digit contributes an odd multiple of its weight.

1. The first six right diagonals repeat after eight ticks. The kit's
   [per_step](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)
   at most doubles the period at each extra depth. Hence $X_{t+h}=X_t$ modulo $2^{r+3}$.
2. Odd multiples of eight give $v_2(3^h-1)=5$. Every further squaring raises it by one.
   Since $X_t$ is odd the two forecasts first differ at digit $r+2$.

This locates a wrong digit near the edge. **It does not say the centre digit is wrong.**
For $h=2^r$ the first error is only logarithmically deep. An independently computed
correction is still a possible route.

## 3. Do corrections occur near the centre?

Call the mark centred at physical site $i$ a pulse, $H_i(t)=1$ precisely when
the horizontal triple at $i-1,i,i+1$ is 101. Its exponent in $B_t$ is $t-i+1$.

**KERNEL CHECKED** in [Nine.lean](Nine.lean), `nine`. Choose any nine consecutive
sites and any start time. At some time from then on at least one of those sites pulses.

1. Keep 11 bits across the row. There are nine possible centres. Give the two exterior
   cells any colours they like at each update. This includes every physical evolution.
2. Assign ranks to the 616 words avoiding 101. The kernel checks all 8,192 possible
   inputs including the two exterior cells. A step between allowed words strictly lowers
   rank or preserves rank and determines the next ten western bits from the present ten.
3. An infinite avoiding path eventually has constant rank. Ten bits evolving by a fixed
   function must eventually repeat. Two adjacent columns then repeat together, contradicting
   [Jen's theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Jen.lean).

Widths below 11 still allow branching in this particular strip test. A physical extension
of those branches is a separate question.

### A lower bound on the number of individual marks

**PROOF-SKETCH using the finite computations** in [strips.py](strips.py) and [chain.py](chain.py).
Write $q$ for the western endpoint of the 11 cells. Measure time by $u=t+q$,
the time since the left edge reached $q$ when $q≤0$. For $u≥0$ at least one pulse occurs
in $q+1,\ldots,q+9$ between local ages $u$ and $8u+4822$, inclusive.

1. An avoiding path visits at most 594 noncyclic vertices and at most three of the
   six cyclic components. Inside each cyclic component the first two sites have a common
   period $d$ of 1, 3 or 5 while the path stays there. This follows by reading the
   phase classes, including the branches at the easternmost bit.
2. Suppose a stay starts at tick $s$ and lasts $L$ rows. For $L≥s+q+2d+1$, compare the
   two columns with themselves $d$ ticks later. Inverting the left input
   $a=b_{\rm next}\mathbin{\mathrm{xor}}(b\lor c)$ extends equality one site west per
   lost comparison time. There are enough comparisons to reach site $-(s+d)$
   at ages $s$ and $s+d$. That site is white first, then black. Thus $L≤s+q+2d$.
3. Each stay takes the local age to at most twice its value plus ten. Charge all
   noncyclic steps first for an upper bound. Three stays give $8(u+594)+70=8u+4822$.

Consequently **$\Omega(n\log n)$ individual 101 occurrences enter the uncombined
signed sum** for the low $n+1$ digits at tick $n$. Take $q=-m$ for positive multiples of
nine up to $n/4$. Their nine-site strips are disjoint. Each contributes at least one mark in
each disjoint local interval $[u,8u+4822]$ starting at $u=0$ then $u\gets8u+4823$,
up to local age $\lfloor n/2\rfloor-1$. There are order $\log n$ such intervals.
Each term has exponent $t-i+2≤2m+u+1≤n$ at its actual local age $u$. Its power of three
is odd. Each is therefore nonzero modulo $2^{n+1}$ before addition. The sites are
inside the centre's backwards cone. This count charges a method that lists individual
marks. It gives no lower bound on computing their sum, or on computing one output bit.

## 4. The marks are a code for the cells

Read sites $x,\ldots,x+14$ west to east. Save **only** the thirteen pulse indicators centred
at $x+1,\ldots,x+13$ each tick. The terminal state $S$ is the first fourteen colours plus the
OR of the final two. It has $2^{13}\cdot3=24,576$ possible values.

**Finite implication, certified by SAT here and later in Lean by K146.** Given $S(t+1)$ and the six masks at $t-5,\ldots,t$,
there is only one possible $S(t)$ on a valid history. This holds for arbitrary initial rows,
even with fresh arbitrary exterior inputs at each step. Earlier raw rows in that window
need not all be determined.

1. [decoder.py](decoder.py) makes two independent width-15 strips. Each has fifteen
   initial bits and twelve free exterior bits. A truth-table clause per input tuple
   enforces each gate. The 13 interior triples at each of six ages must give the same
   masks. The terminal states agree and a disjunction requires a difference at age five.
2. Both CaDiCaL and Kissat found the resulting 409-variable, 2,951-clause formula unsatisfiable.
   The independent LRAT and DRAT checks passed. The correspondence between that formula and the
   mathematical assertion is a hand check. See [replay](replay.md).
3. To compute backwards, guess the last raw bit if the terminal OR hides it. Pick the
   two easternmost parent bits. Determine all other parents from right to left by inverting
   the left input. Check the eastern boundary and the observed mask. Keep each guess
   admitting five further steps back through the other masks. All surviving answers for
   the current state agree. Repeating the procedure only needs the newly recovered state.

**COMPUTED.** [recover.py](recover.py) used just the 13 mask streams at sites −6 to +6
for ages 0 through 4,095 and the terminal state at 4,096. It recovered all **57,274**
cells at −7 through +6 from ages 5 to 4,095, with zero mismatches. The comparison rows
were used only after decoding. This is a backwards reconstruction with given observations.
Producing those observations independently remains the hard part.

### A periodic set of corrections would force periodic columns

**KERNEL CHECKED.** In any thirteen adjacent pulse streams from the single seed at least one
fails to become periodic. The original [`thirteen`](Aperiodic.lean) assumes the finite decoder.
[K146's `thirteen_streams`](k146/Rule30Submission.lean) proves the implication and discharges
that assumption in Lean. The SAT checks above remain independent controls.

1. If all thirteen repeat, take a common tail and period $P$. Sample the states there
   every $P$ ticks. Within 24,577 samples two match. Their separation is $kP$ for some
   $1≤k≤24,576$ (Lean uses the looser bound 32,768).
2. Take such samples arbitrarily late. One positive separation works arbitrarily late
   by pigeonhole. Apply the decoder backwards while the six masks are in the periodic tail.
   The states therefore agree at that separation on the entire tail after the first five ticks.
3. Two adjacent actual columns would then be periodic, contradicting Jen. The argument
   applies equally to any start with a leftmost black cell using the kit's
   [finite-configuration Jen theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean)
   (hand extension).

In particular, complete knowledge of the 101 field is surprisingly restrictive.
A fixed band already carries an aperiodic signal. Yet a pulse at 0 itself would
produce two successive white centre ticks. During eventual alternation there could
be no more such pulses. The required aperiodic stream could easily sit elsewhere.
For example, on the candidate black ticks, the pulse at −2 is exactly the complement
of the following white tick's right neighbour by the kit's
[period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean).
That subsequence would itself have to be aperiodic since it encodes both phases of −2.

**Verdict.** The base change isolates a genuine part of the dynamics. The 101 field
contains an aperiodic stream in every band of thirteen sites.
The obstacle to a Stoneham-type centre formula is computing the *aggregate* of the
marks with its carries, without already knowing the field. [Limits on fixed registers](limits.md)
and [a different readout with fast digits](observers.md) separate those two questions.
