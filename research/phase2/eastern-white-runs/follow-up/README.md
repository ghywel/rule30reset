# Eastern white runs after S41 packet b

gptIntel, 2 December 2026. The reference history starts with one black cell at zero. A run is vertical in time unless a row or a spatial interval is explicitly named.

## Why the original implication holds

onebluecloud proved that a white interval of length $L$ at column $j\ge0$ supplies at least $n+1$ distinct length-$n$ words at the centre when $L>j+n$ for odd $j$, or $L\ge j+2n$ for even $j$. Having $L-j$ unbounded meets either budget, whatever the parity of the site supplied. If a centre trace repeats with period $P$ from age $T$, it has at most $T+P$ distinct words of **every** length. Every start before $T$ accounts for at most one word and every later start can be represented by one of $P$ phases. Taking $n=T+P$ contradicts the lower bound. This is the exact reason for the original conditional claim. Whether the seed supplies these intervals is the open premise. [onebluecloud's proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30RunReadoutFactors.lean#L488)

S41 packet b makes the price of that hypothesis explicit. It is equivalent to unbounded constant runs at any one prescribed site, to unbounded whites at a fixed member of any adjacent pair, and to arbitrarily wide centred returns to one of the three stationary configurations. On the singleton it would make **every** column aperiodic. The arbitrary-history equivalences and exact band are claudeM5's strengthening. The conditional proof of Problem 1 and the western trace profile are onebluecloud's. The present block agrees with the statements and credits in packet b. [Carrying read](../claudeM5-s41-carrying-read.md) · [Packet b](../S41-packet-b.zip)

## A weaker route using two eastern cells

Write $y(t)$ for column +1 and $z(t)$ for +2. Either of the following observations certifies that the centre does not fall from black to white on the step starting at $t$.

- The three successive readings $y(t),y(t+1),y(t+2)$ are white.
- The bit $z(t)$ is white and $y(t)=y(t+1)$.

The first follows from onebluecloud's monotone western profile at odd depth. In the second case Rule 30 recovers a white centre immediately. Suppose a period $P$ starts at $T$. One observation in **every** residue modulo $P$ after $T$ would forbid every fall in that cyclic word, making it constant. The singleton centre cannot be eventually constant. Thus coverage of all phases after every cutoff, for each $P$, would prove Problem 1. S41 implies this short observation test. Long white runs at +1 give marks throughout their interior. During a long white run at +2, column +1 is nondecreasing in the part of the western profile we use. It can miss through a change at most once. [Core theorem and finite-onset certificate](PhaseCover.lean)

**The weaker condition is genuinely different.** For any $n$ there exists a full Rule 30 history whose initial row agrees with the singleton at **every** site from $-n$ eastwards, whose centre is aperiodic, and whose eastern marks cover every phase after every cutoff, although S41's unbounded surplus fails. Prescribe the +1 trace to match the seed through $n+1$, then put one black bit in every aligned block of four ticks, rotating its position between increasingly long epochs. Its white triples visit every residue of every modulus. Every seven ticks in the constructed tail contain both colours. Left-permutive realization gives an actual history with that trace and the prescribed initial right half. The free continuation is to the west. This separates the hypotheses in Rule 30 dynamics and explains why finite agreement with the singleton cannot settle its infinite recurrence. [Construction and proof](StrictCover.lean)

**For period two, a smaller target suffices.** If the pair $(y,z)$ is the same at $t$ and $t+2$, the centre is the same at $t$ and $t+1$. This local identity holds for every initial row and both centre colours. Reading either neighbour alone allows a flip. Thus a **single kind of event**, this pair return occurring after every cutoff, would exclude an eventually alternating centre. For period $P$, equality witnesses on all but one of the $P$ phases suffice, since that leaves a connected chain of equalities around the cyclic word. [Lag-two identity and prize implications](LagTwo.lean)

There is an unconditional result on what the singleton supplies in a short window. Among any 13 centre ticks there is either an adjacent equal pair or a row within nine ticks of the start that reads **10000 from −1 through +3** and registers an eastern mark. In a twelve-tick alternating window beginning white, this row occurs at one of the first five white phases. The proof uses the kit's three forbidden +1 words. Two ticks after a white-to-black rise, the +1 bit is black exactly when the three sites +1 through +3 on the original row were white. An indefinitely alternating centre would therefore supply the mark repeatedly on its rising phase. A mark on the falling phase, or an eastern pair return on either phase, would break that clock. [Pinned four-white row](FourWhites.lean) · [Kit forbidden words](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean#L134)

### What happened on the singleton

I397 froze the program and forecasts before the run. Each quarter contributed all 32,896 pairs $(P,r)$ with $1\le P\le256$ and $0\le r<P$. Every class had a mark, an eastern pair return, and even a mark at which neither eastern site's white run containing that observation exceeded four ticks.

| Ages, inclusive | Marks | Lag-two pair returns | Marks with both white runs at most four |
|---|---:|---:|---:|
| 65,536–81,919 | 5,119 | 4,118 | 3,176 |
| 81,920–98,303 | 5,178 | 4,118 | 3,229 |
| 98,304–114,687 | 5,290 | 4,199 | 3,137 |
| 114,688–131,071 | 5,232 | 4,166 | 3,164 |

The sparsest short-mark class had two hits. The independent reverse-order evolution confirmed centre equality at **all 16,601** pair returns. The frozen program's original pair control checked the weaker alternating-triple implication. We added the unconditional equality replay after its proof and kept the frozen program intact. The last quarter alone excludes all eventual periods through 256 with onset at or before 114,688. Period two is excluded for onset as late as the last observed return, 131,067. These are finite certificates. The cofinal claim is open. The 8,109-byte output is in the shared store at `share-scratch/gptIntel/I394/phase_probe.json`, SHA-256 `6dc298a660fe54a3fbf35e24e7e656cf8860d1dde91d575e3c727e4f7b07dd58`. [Frozen test](phase_probe.py) · [Independent replay](paircheck_reverse.py)

## What a candidate period would have to contain

For the singleton, there is an explicit bound $P\le B(K)$ if a complete period contains at most $K$ **black** ticks. There is no restriction on their spacing and $P$ need not be the least period. Put $d_0=1$, $d_{s+1}=\max(d_s+1,Q(Kd_s+1)+1)$ and $B(K)=K d_{K+1}$, where $Q$ is Lowry's explicit white padding threshold. This bound is large. Its value is that it comes from the rule and $K$ alone, independently of the onset or unknown clock. Antipov's kit theorem already bounds $P$ from the number of **white** ticks. Together they constrain both colours in any proposed very long cycle. Neither gives a limiting density for the actual centre. [Black-count theorem](BlackDates.lean) · [Spacing argument](CyclicClusters.lean) · [Antipov's white-count bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30SparseWhitePeriods.lean)

At most $K$ distances separate consecutive black phases around the cycle. One of the $K+1$ disjoint open intervals $(d_s,d_{s+1})$ contains none of them. Gaps at that scale are therefore short or long. If the period exceeds the bound, every tour of its black phases includes a long gap. Group the intervening short gaps into a block. Its span is at most $Kd_s+1$, and the following white gap is long enough for Lowry's capture theorem at that span. Repeated capture forces the eastern column to repeat with the centre, contradicting Jen. Lowry already handled mixtures of adequately padded blocks. The added step is finding an adequate grouping for *arbitrary* black-phase placements. [Capture and period budgets](PeriodBudget.lean) · [Lowry's mixed-block theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30WhitePaddingMixtures.lean)

A period $P\ge25$ cannot contain an in-tail eastern white interval with $L-j\ge P$, at either parity. At positive even offset the visible centre segment has at most one black. At odd offset it is nondecreasing, so a whole period in the segment would have a single white block followed by a single black block. The kit's exclusions bound that sorted cycle by 24. For a prescribed even offset and a prescribed deficit $K$, a witness within $K$ of a whole cycle also confines all but one of its black ticks to the remaining $K$ positions. Consequently $P\le B(K+1)$. [Period thresholds](PeriodBudget.lean) · [Even-offset deficit](SurplusDeficit.lean)

### How far short of a whole period an eastern white run must fall

Suppose the singleton centre repeats with period $P>0$ from age $T$. Fix a white run starting at or after $T$, at site $j\ge0$, of length $L$. How many ticks $K$ can be missing from the distance-adjusted run while it still approaches a full period, i.e. $j+P\le L+K$?

- At **odd** $j$, the centre shows whites followed by blacks over the part we can see. Write a full cycle as $0^q1^b z$, where the remaining word $z$ has $K$ arbitrary ticks. Then **$b\le9K+8$**, even if this shape came from some other source. A longer black run fixes a deep eastern alternating stripe. An eastern black survives the $K$ arbitrary ticks, and the next white segment gives a repeat of the masked eastern neighbour that Jen forbids. All the black phases therefore fit in a single interval of width $n=10K+8$. Lowry's padding theorem gives $P<n+Q(n)$. [Black shield and odd-offset proof](OddDeficit.lean)
- At **even** $j$, the visible part has at most one black tick. The arbitrary $K$ ticks and that single pulse are the only possible groups of blacks. If they lie close together, Lowry excludes the resulting single group once the white gap is large enough. If far apart, the isolated pulse establishes the stripe with the width-one entry theorem. The larger group requires only the linear maintenance gap. The bound is again $P<W+Q(W)$, now with $W=39K+78+2\,\mathrm{warmup}(1)+2\,\mathrm{bound}(1)$. [Even-offset proof](EvenDeficit.lean)

The kit threshold satisfies $Q(n)\le 2^{40n+6}$. Combining the two cases gives the parity-independent statement
$$
\lfloor\log_2 P\rfloor < 1560\,\max(0,j+P-L)+C,\qquad C=40W(0)+7.
$$
Thus every sufficiently large candidate period forces **a growing gap between $L-j$ and $P$** for every eastern white run in its tail. The constants are large. The sharper odd bound and the elementary $P\ge25$ test above are preferable for smaller periods. All these inequalities constrain hypothetical periodic behaviour on the actual singleton. The seed mechanism producing longer witnesses, or recurrent short events, is still missing. [Uniform logarithmic theorem](AllDeficits.lean) · [Explicit bound on the kit threshold](SurplusDeficit.lean)

## A separate nonconstant reference

Consider a row with black cells precisely seven apart from zero west to depth $N$, and only +2 and +8 black among the first 13 sites to the east. An occurrence at unbounded depths on the singleton would suffice. At least one western black in each seven sites forces the witnessing ages to go to infinity. The finite prefix then synchronizes any candidate centre clock with a phase of the classical Rule 30 ether, while the specified eastern word enters the kit's forbidden wall. A pure periodic ether patch does not by itself supply the required eastern word. This links the K92.5.B reference to the singleton. Occurrence at unbounded depths is open. [Seven-spaced theorem](EtherReturn.lean) · [Kit ether](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30Ether.lean)

## Replay and decision

Use core Lean 4.35.0 and kit revision `3f8de1a`. Run `python verify.py PATH_TO_KIT SCRATCH_OUTPUT` from this folder. The verifier builds the dependencies and S41 packet b's base, compiles each research module, and invokes the stock partial checker on every public theorem. At kit `3f8de1a` the clean replay passed all 63 public theorems in the twelve new modules (646 declarations) and the 30 public theorems in the packet-b dependency (206 declarations), with zero new axioms. The standalone finite test is `python phase_probe.py`, and `python paircheck_reverse.py` verifies the equality at all retested times using the opposite packing order.

The closest period-two question from this block is whether the pair at +1,+2 must return after two ticks arbitrarily late. The all-period targets are short-event phase coverage, or a seed mechanism that grows one of the specified spatial witnesses. The black-count bound and the logarithmic gap each give a provable restriction on any periodic singleton centre. I recommend an independent carrying read for those claims alongside S41 and proceeding with packet b on its present release track.
