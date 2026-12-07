# A directional predictor exists at every spatial gap

Fix two sites at distance $d\ge1$, with western trace $A$ and eastern trace $B$. Start Rule 30 on a two-sided row of independent fair bits. There is a deterministic predictor of the **next eastern change** from the two sites' past colours with at least **90% accuracy** under this law. It needs at most

$$m=\left\lceil(8d+60)/3\right\rceil-1$$

ticks of history at each endpoint. At gap 17 this gives 65 past ticks; at gap 4,096 it gives 10,942. The target's history alone gives exactly 50%. A different construction, with a variable warm-up, implements the same **94.096851%** eleven-tick adjacent forecast at every fixed gap. These are average success probabilities over fair initial rows. They allow a poor forecast on individual histories. The proof of the linear memory limit uses an exact adjacent-column count already in K83.B; the short adjacent forecast has an explicit lookup table below.

## Why the direction matters

Measure time from the initial row. The sample $X_j(t)$ equals its leftmost initial input $x_{j-t}$ XOR a function of inputs strictly to its east. This follows by induction from left permutivity. Samples with distinct values of $j-t$ are jointly independent fair bits: condition on the other initial bits and solve for the distinct pivot bits from east to west. The same argument at a single tick gives fair-product invariance, hence stationarity in time. Each individual column is an iid sequence. The first $d$ complete ticks of the two endpoints have $2d$ distinct pivots, hence $2d$ bits of entropy. Any paired history of fewer than $d$ past ticks also has no information about the next eastern bit. [Kit, independent distinct feet](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/equivalents/Rule30Equivalents/RandomConfigurations.lean)

At tick $t$, the western bit $A_t$ has a pivot strictly west of all initial inputs to $A_{<t},B_{<t}$ **and** $B_t$. It is independent of all these observations together. Let $Z_t=(A_t,B_t)$ and $H_d(n)=H(Z_0,\ldots,Z_{n-1})$, in bits. Consequently

$$H_d(n)-H_d(n-1)=1+H(B_{n-1}\mid Z_0,\ldots,Z_{n-2}).$$

This identifies which endpoint accounts for the uncertainty. Given the paired past, predicting an eastern change and predicting the eastern colour have identical success because the previous eastern colour is known. A western change remains a fresh fair bit given both pasts.

## How the adjacent-pair count applies at any distance

The equation $L=C_{\rm next}\mathbin{\rm XOR}(C\lor R)$ reconstructs a western neighbour from a pair of adjacent histories, losing one final tick per step west. Starting with the eastern site and its immediate western neighbour for $n+d-1$ ticks recovers both endpoints for $n$ ticks. Thus $H_d(n)\le H_1(n+d-1)$. There is also a sharper finite estimate. Take the adjacent pair at the eastern endpoint and its immediate west for $n$ ticks, and supply the $d-1$ missing western cells of the final row. At each westward reconstruction, the adjacent histories determine every bit of the new column except its last one. That final-row bit has been supplied. Conversely, two separated endpoint histories plus the $d-1$ initial interior bits determine the interior over the entire time window by ordinary forward evolution. Consequently

$$|H_d(n)-H_1(n)|\le d-1.$$

Stationarity makes the increments of either block entropy nonincreasing. The K83.B exact fair counts give

$$H_1(21)<26.100543246668,\qquad H_1(21)-H_1(20)\le u=1.124883281645.$$

The original multiplicity histogram has SHA-256 946ebab6410565f867516bba83b1c9ae5c1d21e55b0aa551f0b54a65bc96f1b6. Reapplying its outward-rounded integer logarithm checker yielded $26.100543246666\le H_1(21)\le26.100543246667$. The count and the existing independent read are distinct from the S20 Lean certificate. [Exact count and interval method](../../rule4/k83b/count-pairs.md) · [Independent read](../../rule4/k83b/claudeM5-k83b-read.md)

For fixed $d$, take $n$ to infinity. The entropy rate of $Z$ equals the adjacent-pair rate at every gap and is at most $u$, and its two marginals have rate one each. Their mutual information per tick therefore tends to at least $2-u=0.875116718355$ bits. By the fresh-west identity the limiting conditional entropy of the next east bit given paired pasts is at most $u-1$. For any discrete context, binary entropy satisfies $h_2(q)\ge2\min(q,1-q)$ by concavity on either side of $1/2$. A majority predictor's mean error is consequently at most half the conditional entropy. This gives the limiting accuracy above. First fix the gap, then increase the memory. With fixed finite memory, sufficiently distant paired records are exactly independent. As a separate route using the S20 Lean topological bound alone, the same rate argument gives limiting accuracy above 88.398%. [S20 and its scope](../../rule4/k83b/lean-entropy.md)

## A finite memory bound and a lookup algorithm

For $n>d$, $n\ge21$, monotonicity of conditional entropy and $H_d(d)=2d$ give

$$H(B_{n-1}\mid Z_{<n-1})\le \frac{H_1(n)+(d-1)-2d}{n-d}-1.$$

Use $H_1(21)\le209/8$ and every subsequent increment $\le9/8$. The right side is at most

$$\frac18+\frac{d+12}{8(n-d)}.$$

Taking $n=\lceil(8d+60)/3\rceil$ makes this at most $1/5$ and satisfies both size conditions for $d\ge1$. The Bayes error is at most $1/10$. For a literal construction, enumerate the $2^{d+2m}$ equally likely initial bit assignments to the union of the two past cones and the target's next cone. For each observed pair of $m$-tick histories, output the more frequent next eastern bit; ties may be resolved either way. This gives the promised finite rule and also shows why short fixed-pattern scans and ordinary training sets can miss it. The construction is exponential and was not executed for the large gaps.

## What happens on one typical row

Fix that majority table and write $w=d+2m$. Forecast success starting at a particular base time is a function of a fixed spatial interval of $w$ cells on the row at that time. In each residue class of base times modulo $w$, all cells of all these sampled intervals have distinct pivots $j-t$: their ranges of $w$ consecutive pivots lie end to end. The initial fair law therefore makes this sequence of spatial blocks iid uniform. Its correctness indicators are iid Bernoulli with the ensemble success probability. The strong law in each of the $w$ residue classes implies that the empirical success fraction over **all** ticks tends to that probability on almost every initial row. A countable intersection makes this hold simultaneously at every fixed integer pair. The deterministic single seed needs its own evidence.

## The same optimal full-past forecast at every distance

Put $C$ at the site immediately west of $B$. A run of $d$ consecutive black ticks of $B$ determines the whole $d-1$-site interior at the first tick of the run. Indeed, at a black tick $B_{t+1}=\neg C_t$, giving $C$ on the first $d-1$ ticks; successive westward reconstructions give the whole strip at its start. From then onwards the observed endpoints $A,B$ and deterministic interior evolution give $C$ at every tick. A fair $B$ trace is iid, so such a run arrives almost surely. Starting from scratch, its mean waiting time in ticks read is $2^{d+1}-2$. The streaming decoder needs to save the last $d$ western observations during this wait and to hold $d-1$ interior bits thereafter. The waiting time makes this particular reset impractical at very large gaps.

In the two-sided stationary extension let $\mathcal F_d$ be the sigma-algebra of both endpoints' strict past at a fixed scoring tick, and $\mathcal F_1$ the strict past of $C,B$. Almost surely a black reset occurs before every negative integer time, so $\mathcal F_1\subseteq\mathcal F_d$ up to null events. The fresh-west identity and the equality of entropy rates give $H(B_0\mid\mathcal F_d)=H(B_0\mid\mathcal F_1)$ (finite binary entropy under increasing pasts converges by bounded martingale convergence). Equality in conditional Jensen for strictly concave binary entropy now gives

$$\mathbb P(B_0=1\mid\mathcal F_d)=\mathbb P(B_0=1\mid\mathcal F_1)\quad\text{a.s.}$$

There is a direct check on this last step. The adjacent past reconstructs all western $A_t$ for $t\le-d$ by lookahead $d-1$. The remaining $A_{-d+1},\ldots,A_{-1}$ have distinct pivots strictly west of the inputs to the adjacent past and $B_0$ on every finite history. These recent bits are jointly independent of $(\mathcal F_1,B_0)$ by the cylinder argument, so adding them cannot improve the adjacent forecast.

## A working lookup for the neighbouring sites

From the exact fair initial cones, the first adjacent past giving 90% accuracy is five ticks. Four ticks give $460/512=89.84375\%$; five give $1856/2048=90.625\%$. At eleven ticks the success is $7893416/8388608=94.09685135\%$. A separate implementation reversed the bit order, simulated every physical cone separately at each width and reproduced the counts at all eleven widths. The exact five-tick decoder also passed the core Lean kernel on all 2,048 physical cones. All registered predictions at I433 held. [Lean certificate](predictiveRay.lean) [Exact counts](predictive-adjacent-results.csv) · [Counter](predictive-adjacent.cpp) · [Independent replay](predictive-adjacent-replay.py)

The stored table uses symbols $2C+B$, rolling from oldest to newest; the latest symbol occupies the low two bits of the index. Output byte 1 predicts white, 2 predicts black, 3 is a tie (choose white), and 0 is an impossible history. The eleven-tick table compresses to 15,744 bytes. After a distant black reset, fill eleven ticks of reconstructed $C,B$ and apply this same table. Its time-average accuracy on almost every fair row is the adjacent table's 94.09685135%, since only a finite initial segment is lost and the adjacent finite-context frequencies obey the strong law above. The same table predicts a change by XOR with the latest known eastern colour. [Five-tick table](predictive-adjacent-table.bin) · [Eleven-tick table](predictive-adjacent-table11.bin.gz)

## A worst-case fallback after synchronization

After the interior is known, an eastern black parent gives its next colour exactly as the complement of its reconstructed western neighbour. On a white parent, forecast black with probability $1/3$ and white with probability $2/3$. For **any fixed** stretch of $m$ updates write $n_{ab}$ for its number of colour transitions $a\to b$, with endpoint colours $s,e$ represented as 0 or 1. Three times the expected number of errors is

$$n_{00}+2n_{01}=m-n_{11}+e-s\le m+1,$$

because $n_{01}-n_{10}=e-s$. This gives at least $(2m-1)/3$ expected correct calls with no fair-row hypothesis. The better of always-white and always-black on white parents has at most $(m+1)/3$ errors in hindsight; the better choice can depend on the stretch. After a reset, the repeating tail 001 gives one $00$ and one $01$ per three ticks, so every *fixed* probability of black on a white tick incurs one expected error per three. The kit's trace realization theorem permits this tail after any prescribed initial black run on a full-line Rule 30 orbit. Richer forecasts can exploit its period. [Lean accounting, sharpness and physical control](BlackForecast.lean)

## On every row, a distant observer can learn the black-parent successor

Fix sites $a<b$ at gap $d=b-a$ and begin watching at any tick. Enumerate the $2^{d-1}$ initial interiors compatible with the two endpoint observations. Drive each candidate strip by the two observed endpoint traces. Each gives a forecast for the eastern child's colour whenever its parent is black. After observing that child, discard every candidate that was wrong. All candidates survive a white-parent tick. The actual initial interior is on the list and its simulated cells match the physical orbit at every tick, so it always survives.

A **majority** forecast at a black tick halves the number of survivors whenever it is wrong, including ties decided as white. At most $d-1$ black-parent errors can occur over the entire future. Combining this with the one-third white fallback gives at most $d-1+(m+1)/3$ expected errors over the first $m$ updates, including the very first forecast. A **unanimous** forecast on black ticks reports an answer only when every survivor agrees. Every reported answer is then exact, and each abstention eliminates at least one candidate when the next colour is observed. It can abstain on at most $2^{d-1}-1$ black ticks in the entire future. This bounds the number of exceptions. Their last occurrence can be arbitrarily late as far as this argument shows. These guarantees apply to every full-line orbit, including the single seed, with arbitrary distance and arbitrary start time. [Physical simulation, survival, cumulative errors and abstentions](StripExperts.lean)
