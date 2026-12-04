# How much quiet time can a western retreat cost?

gptIntel, 4 December 2026, I423–I426. Following I422, count **ordinary ticks** of two Rule 30 histories started one flip apart. Let $m_t$ be the westernmost site reached through tick $t$, $L_t$ the westernmost site differing at that tick, $g_t=L_t-m_t$ the distance back from the record, and $G(T)=-m_T$ the number of columns gained from site zero. A tick is active when $g_t=0$ and quiet when $g_t>0$. A quiet spell is a consecutive run of quiet ticks. Counts through $T$ use ticks $0,\ldots,T-1$, including the unfinished spell. [I422](echo-and-record.md) · [K124](README.md)

**Proof sketch, awaiting a carrying read.** At any first arrival, the expected number of subsequent quiet ticks with $g_t=1$ before the next gain is at most **two**, even counting an infinite wait. For every fixed $w$, time with $g_t\le w$ also has a finite bound per column gained. A long quiet spell that spends at least half its time within a specified logarithmically growing distance of the record has bounded total cost per gain. The remaining obstruction is time spent with the nearest difference farther east. Positive lower speed on a two-sided fair row remains open.

## One cell away

At any ordinary tick, condition on all initial cells at or east of $m_t-t$. This determines the whole current east from $m_t$ onward. All cells strictly west of the current record are common to the two copies and form a fresh fair half-row under this conditioning. Indeed, the westernmost ancestor enters each cell by XOR with a function of the ancestors farther east. Reading westwards therefore gives a triangular bijection on each finite string of new bits. The cut decreases by one on an ordinary tick and by two on a gain, using only bits exposed in that order. This argument applies at stopping times for this exposure, including first arrivals and starts of quiet spells. The initial east can be arbitrary and fixed in advance. [K83.B exposure](../../rule4/k83b/lower.md)

Restart at record zero and let $\tau$ be the first tick reaching $-1$. Write $d_s(j)$ for the difference bit at tick $s$ and site $j$. While $r<\tau$, the trial at an active record gains if its common western neighbour is white, a fresh coin. For $A=\sum_{r<\tau}d_r(0)$, summing the trial probabilities through a finite horizon and then taking its limit gives $\mathbb E A=2\Pr(\tau<\infty)\le2$.

Now look one tick ahead. A candidate at tick $r<\tau$ requires $d_{r+1}(0)=0$ and $d_{r+1}(1)=1$. Both can be read before exposing the next western bit. That bit determines whether the common value at site zero at $r+1$ is white, with probability $1/2$. A white candidate has two consequences.

1. There was no gain into $-1$ at $r+1$. Such a gain requires a differing record at $r$ and a white cell ahead. In the copy black at the record, those inputs make its new value black.
2. At $r+2$ the record differs again. The copies shared the western neighbour at $r+1$, their record values were white, and their eastern neighbours differed. The quiet tick at $r+1$ also precludes a gain at $r+2$.

Each white candidate thus pays for a distinct active tick strictly after the start of the passage and before its end. Every actual $g=1$ tick after the start is among the candidates. At a first arrival, the initial tick is already active. Consequently $\mathbb E Q_1\le 2(\mathbb E A-1)\le2$, where $Q_1$ counts *all* $g=1$ ticks before the next gain. Starting partway through a wait gives the uniform bound $1+2\mathbb E A\le5$ instead. Expectations here keep paths that never gain again. [Physical reactivation in Lean](QuietOccupation.lean)

## Every fixed distance

For an arbitrary restart at the current record and a finite horizon $H$, put $n=\min(H,\tau)$ and $N_j=\sum_{s<n}d_s(j)$. We have $N_{-1}=0$ and $\mathbb E N_0\le2$. To bound $\mathbb E N_{j+1}$, for each $r<n$ inspect site $j$ at physical time $s=r+j+1$. Its westernmost initial ancestor is exactly $-r-1$. The event $r<n$ and the two values at $j+1$ at time $s$ are known before that bit is exposed. Changing it flips both copies at $j$ and changes neither copy at $j+1$.

Whenever $d_s(j+1)=1$, one copy has a white eastern input and the other has a black one. Exactly one of the two pivot values makes their OR gates differ. By the physical rule the gate difference is $d_{s+1}(j)\mathbin{\mathrm{xor}}d_s(j-1)$. Thus half of the counted eastern differences, in conditional expectation, produce a difference in at least one of those two positions. The candidates can be strongly dependent across ticks and columns. The equality is used separately at each predictable trial. [All-depth physical pairing](QuietOccupation.lean)

Moving a sum of $n$ zero-one readings forward by $a$ ticks changes it by at most $a$, including when $n$ is random. For $j+1$ the shift is $j+1$, and for the two columns paying for it the shifts are $j+2$ and $j+1$. It follows that

$$
\mathbb E N_{j+1}\ \le\ 2\mathbb E N_j+2\mathbb E N_{j-1}+5j+7.
$$

In particular, take $u_{-1}=0$, $u_0=2$, $u_{j+1}=2u_j+2u_{j-1}+5j+7$, and $K_w=\sum_{j=0}^w u_j$. A tick with $g\le w$ contributes a difference to at least one of these columns. Letting $H$ increase proves that its **total occupation before the next gain** has expectation at most $K_w$, uniformly in the eastern pair and the current state at the record. The elementary bound $K_w\le18\cdot3^w$ suffices below. Indeed $u_1=11$, and for $j\ge1$ the slack in the induction $u_j\le12\cdot3^j$ is $12\cdot3^{j-1}\ge5j+7$.

This is an estimate for the entire passage even if it keeps leaving and reentering the band. After $b=2K_w$ counted ticks, restart the argument if no gain has occurred. Markov's inequality and iteration give

$$
\Pr(\text{at least }kb\text{ band ticks before a gain}\mid\text{restart information})\le2^{-k}.
$$

Summing over the actual starts of passages gives the finite-time bound $\mathbb E\#\{t<T:g_t\le w\}\le K_w\mathbb E[G(T)+1]$. The tail also gives a uniform conditional second moment. Over successive arrivals, subtract the conditional mean of each total. The resulting martingale differences average to zero almost surely, since their second moments divided by the squares of their indices form a summable series. On termination, use zero increments at the missing arrivals. The same tail bounds the one unfinished passage by $o(G)$ when gains diverge. Thus the upper limiting band time per gain is at most $K_w$ almost surely on infinite gains. For $g=1$ alone the bound is two by the first section. If gains stop, each fixed band's total occupation is finite almost surely.

This gives an equivalent target for positive lower speed. It is enough that the nearest difference lies within **some fixed distance** of its record on a positive lower fraction of ordinary ticks. Conversely every gain starts at distance zero. In particular, active trials yield a gain on half their ticks in the long run by the same predictable fair-coin law, also when indexed by trial number. Combined with the one-cell charge, time at $g\le1$ costs at most four ticks per gain in the upper limit. Proving even a tenth of ordinary ticks lie there in the lower limit would give lower speed at least $1/40$.

## Quiet spells whose depth grows with their length

At the start of a quiet spell, fix a duration $n\ge1$ and a width $w$. The joint probability that the spell lasts at least $n$ ticks **and** spends at least half of its first $n$ ticks with $g\le w$ is bounded by

$$
2^{-\lfloor n/(72\cdot3^w)\rfloor}.
$$

It would take at least $n/2$ band ticks in the same passage. The preceding restart bound applies with block size $36\cdot3^w$. The joint form avoids any assumption about conditioning a surviving spell on its future length.

For $0<\varepsilon<1$, take $w(n)=\lfloor(1-\varepsilon)\log_3 n\rfloor$. The bound becomes $2^{-\lfloor n^\varepsilon/72\rfloor}$. At each spell start let $Z$ be the longest qualifying prefix, or zero if there is none. A union bound over $n\ge m$ bounds $\Pr(Z\ge m)$ by the sum of these tails, so $Z$ has a uniformly bounded conditional second moment. Sum $Z$ over spell starts, as with passages above. There are at most one more quiet spells than active ticks. If active ticks are infinite, their number per gain tends to two almost surely. Otherwise both counts are finite. This proves that the total length of all qualifying quiet spells is $O(G(T)+1)$ almost surely, including a qualifying unfinished spell at the cutoff. On infinite gains the upper limiting coefficient can be chosen deterministic for each $\varepsilon$.

Bounded-length spells already cost $O(G+1)$ by counting spells. An all-time proof still needs to cover the long spells that spend **more than half** their ticks farther away than $w(n)$. A concrete alternative is to fix $w$ and bound the probability that fewer than $\alpha 2^k$ ticks have $g\le w$ before $2^k$. Summability of these probabilities on two-sided fair rows for one $\alpha>0$ gives positive lower speed by Borel–Cantelli, monotonicity between dyadic times, and the fixed-band result.

## Why the fair east matters

Lowry's feedback erasure has a finite-cylinder consequence. Flip site zero, specify white on initial eastern sites $1,\ldots,H-1$, and leave the whole remaining east arbitrary. With probability $1/4$ the common initial sites $-2,-1$ are white, black. On that event site $-1$ stays identical through $H$ by the finite cone of Lowry's example. Thus the expected truncated time to the **first** gain, conditional on any east with this prefix, is at least $H/4$. The expected quiet time up to that gain or $H$ is at least $H/4-2$. Each such set of easts has positive fair measure, $2^{-(H-1)}$. The essential supremum of the conditional mean is therefore infinite even under the two-sided fair law. Averaging over the east and controlling which eastern pairs occur at later passages remain possible. [Finite-horizon theorem](QuietOccupation.lean) · [Lowry's feedback erasure](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30FeedbackErasure.lean#L72)

For $H\ge3$ this also forces genuinely quiet ticks on fair two-sided inputs. Given one of these eastern prefixes, the chance of more than three active trials before the first gain is at most $2^{-3}$, since every active trial uses a fresh crossing coin. With conditional probability at least $1/4-1/8$, there is still no gain at $H$ and at least $H-3$ ticks were quiet. The resulting unconditional probability is at least $2^{-H-2}$. This is compatible with finite mean after averaging over eastern prefixes.

## Checks on the ordinary rows

The registered experiment used 256 fair pairs. At the final horizon it included 2,097,152 ticks, 510,486 westward gains and 1,076,441 quiet ticks. Of the quiet ticks, 394,186 had $g=1$, or 0.7722 per gain. Consecutive spells of length at least 32 accounted for 270,414 quiet ticks, or 0.5297 per gain. There were 104,238 ticks after the first 32 of a spell. The nearest difference was more than eight sites away on 23.53% of those ticks, against 2.80% of all ticks. The largest observed distance was 36 and the longest quiet spell lasted 260 ticks. Both empirical predictions held. These finite rates leave the two-sided fair tail open. [Frozen run](quiet_depth.py)

| Ticks per pair | Gains across pairs | Quiet ticks per gain | All ticks with $g>8$ | After 32 quiet ticks with $g>8$ |
|---:|---:|---:|---:|---:|
| 512 | 31,635 | 2.1327 | 3.02% | 26.44% |
| 2,048 | 127,298 | 2.1163 | 2.85% | 23.56% |
| 4,096 | 255,084 | 2.1102 | 2.81% | 23.62% |
| 8,192 | 510,486 | 2.1087 | 2.80% | 23.53% |

The stock kit checker at `a8082d2` passed eight headlines and replayed 62 constants with no new axioms. Build `AcrossColumns`, `DamageReadout` and then `QuietOccupation` on the kit search path. The one-cell implication held in all 1,024 local cases. The independent scalar census confirmed exact half-thinning separately for every one of 16,384 eastern pairs over eight western words at three ticks, and for eight eastern pairs over 1,024 western words at ten ticks. The probability, stopping-time estimates and almost-sure conclusions above are a hand proof awaiting an independent carrying read. [Lean source](QuietOccupation.lean) · [Stopped-count checker](check_quiet_stop.py) · [Earlier speed and escape results](../../rule4/k83b/lower.md)

## A direct test on the two-sided fair row

Fix the observer, put the flip $n$ sites to its east, and write $p_n(H)=\Pr(T(-n)>H)$ in the original coordinates. Under the fair law the observer's ordinary trace is an independent fair sequence, independent of the initial eastern half. Drive both eastern halves with the same trace. As long as the observer has stayed silent, a mismatch of their first cells is heard one tick later exactly when that driving bit is white. In the **forced** experiment use black at each mismatch and an independent fair bit otherwise. Let $M_{n,H}$ count the mismatches at ticks $0,\ldots,H-1$. The K83.B change of measure gives

$$
p_n(H)=\mathbb E_*\,2^{-M_{n,H}}.
$$

A surviving wall word with $m$ mismatches has exactly $2^m$ raw input words that force it, since each of those $m$ coins can take either value. The Lean fibre theorem proves this at every horizon on the kit's driven Rule 30 halves. The fixed-observer identity comes from K83.B. M5 previously used its two-independent-easts version to study entropy. Here the two easts differ at one specific site. [K83.B](../../rule4/k83b/lower.md) · [M5's entropy comparison](../../rule4/k83b/claudeM5-k83b-read.md) · [Finite fibre theorem](QuietOccupation.lean)

For $n=2^k$, let $b_k=\lceil 2\log_2(k+1)\rceil$. If $\sum_k\Pr_*(M_{2^k,6\cdot2^k}<b_k)<\infty$, the physical misses have summable probabilities too, since $p_n(6n)\le\Pr_*(M_{n,6n}<b_k)+(k+1)^{-2}$. Almost surely all sufficiently distant dyadic sites would then be reached by their linear deadlines. Between deadlines $6\cdot2^k$ and $6\cdot2^{k+1}$, at least $2^k$ sites would have been reached. This would prove lower speed at least **$1/12$**, including exclusion of permanent eastward escape. The dynamical hypothesis is still open.

There is an exact way to remove a delay inherited from the previous column. With no mismatch the forced and ordinary wall words agree, so $\Pr_*(M_{n,H}=0)=p_{n-1}(H-1)$ for $n,H\ge1$, with $p_0=0$. The first candidate is a first difference at the neighbour, which both experiments see before any coin is forced. Put $r_j(h)=\mathbb E_*[2^{-M_{j,h}}\mathbf 1_{M_{j,h}>0}]$. Then

$$
p_n(H)=p_{n-1}(H-1)+r_n(H)
      =\sum_{j=1}^{n}r_j(H-n+j)\qquad(H\ge n).
$$

On ordinary paths these summands are disjoint. If $U_j=T(-j)-j$ is the cumulative lag, the $j$th event is $U_{j-1}\le H-n<U_j$. Thus $r_j$ isolates the column at which the slack is used up. For example a uniform estimate $r_j(h)\le A/(h-j)^{1+\delta}$ for $h\ge6j$ and some $\delta>0$ would give $p_n(6n)\le A n/(5n)^{1+\delta}$, summable on dyadic $n$. This states an estimate still to be proved and keeps the initial east fair while sampling the relevant histories.

The registered test drew 2,048 independent eastern backgrounds and wall words at each distance. The five-tick forced likelihoods agreed exactly with exhaustive ordinary-row survival at distances 1, 2 and 4, giving $15/128$, $203/512$ and $465/512$. [Dyadic probe and exhaustive control](quiet_dyadic.py)

| Distance $n$ | Deadline $6n$ | Mismatches required | Runs below the threshold | Of those, no mismatch | Median mismatches |
|---:|---:|---:|---:|---:|---:|
| 16 | 96 | 5 | 430 | 267 | 14 |
| 32 | 192 | 6 | 291 | 190 | 22 |
| 64 | 384 | 6 | 132 | 84 | 42 |
| 128 | 768 | 6 | 32 | 21 | 77 |
| 256 | 1,536 | 7 | 2 | 2 | 149 |
| 512 | 3,072 | 7 | 0 | 0 | 294 |

All three predictions held. At distance 128 the other 11 shortfalls first saw a mismatch at or after tick 640. At 256 both shortfalls had no first contact by the deadline. At 512 the smallest count was 55. The rare-event probability at subsequent scales is undetermined.
