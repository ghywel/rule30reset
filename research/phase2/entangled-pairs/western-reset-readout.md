# Western resets and forward centre forecasts

The western-wall excursion in M29 starts at a permanently white wheel, where an odd source can double the clock, and ends at the next permanently white wheel. A reset is a spatial word $0\,1^{3m+1}\,0$ in a particular phase of that excursion. The every-$k$ theorem counts successive inverse cuts, with their required extra symbol and shrinking available band. Unbounded worst-phase capacity would give the inverse conclusion for every $k$. The outstanding excursion condition must cover a prescribed phase. A reset in some other phase or at an arbitrary location does not supply that cut. [Every-k chain](../../m29/every-k-chain.md) · [Three-phase result](../../m29/white-return-block.md)

## A reset ending at the centre gives a forward call

Let $X_i(t)$ be the cell at site $i$ and tick $t$. Expanding Rule 30 twice gives

\[
X_i(t+2)
=X_{i-2}(t)\oplus
\bigl([X_{i-1}(t)=X_i(t)]\land(X_{i+1}(t)\lor X_{i+2}(t))\bigr).
\]

When the last two western cells ending at $i$ differ, the correction term is zero. When they agree and there are no other constraints, varying the eastern OR changes the answer. This identifies every two-step forecast that follows from that one western row alone. Ulrey's Rule30TwoBlockCounts already gives the black-centre case with a white left neighbour. The white-centre case has the same copy law even though the first future tick can carry an eastern signal. [Lean identity](WesternResetReadout.lean) · [Ulrey's black-centre case](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30TwoBlockCounts.lean#L859)

A western reset that ends at the centre ends in $10$. The −64 pair sees that suffix and the cell at −2 once it has recovered the interior. It can call the centre **two ticks ahead**, before seeing the intervening centre reading. If the reset is $010$, the call is white. If its black run has length $4,7,\ldots$, the call is black. The length congruence belongs to the inverse reset criterion. The forward identity uses the final $10$ and the cell at −2. On the singleton, the $010$ at age **339** predicts white at **341**. At age **348** the singleton and the seed with the extra black at +120 disagree on the next centre colour, yet both centres are black at **350**. Lean checks both examples. [Proofs and witness](WesternResetReadout.lean)

## A forward statement at every horizon k

On an alternating western suffix covering $[-2k,0]$, the copy law applies twice per unit of depth loss. After each pair of ticks, the surviving guaranteed suffix is the original shifted by two cells. Hence the centre's original colour repeats at every even tick up to $2k$. If the suffix ends in black, each intermediate odd tick is also black. The even-tick left neighbour is white at the needed steps. This gives a black centre run of length **$2k+1$** from a one-sided pattern of the same width, for **any eastern row**. If the ordinary singleton has arbitrarily long such black-ending suffixes, it has arbitrarily long black centre runs. Together with the kit's result that the singleton centre takes both colours arbitrarily late, that would prove Problem 1. The occurrence at unbounded widths is open. [Forward theorem](WesternResetReadout.lean) · [Singleton centre theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Prize.lean#L100)

## Reading an excursion from the recovered strip

In wheel coordinates, the ordinary singleton edge is at site $-t$. The −64 pair sees depths $t-64$ through $t$ of row $t$ after locking. This gives exact readout of any reset whose full footprint lies in this range. A fixed wheel is visible for at most 65 successive ticks. A period longer than that cannot be verified from its single passage through the strip.

There is also a retrospective extension. Two adjacent recovered traces at sites −64 and −63 allow one more western column per additional observed tick, via

\[
X_{p-1}(s)=X_p(s+1)\oplus(X_p(s)\lor X_{p+1}(s)).
\]

From observations through $T$, this recovers all sites from $-64-(T-s)$ to the centre on any row $s\ge336$. In particular it can recover the entire edge-to-centre interval of that row once $T\ge2s-64$. This can read a larger excursion window or replay an inverse reset schedule whenever its required space-time region fits inside the recovered triangle. To infer every-$k$ capacity, the schedule would still have to succeed on the required phases for all widths in the theorem. The two width quantifiers in the forward and inverse routes ask for different spatial patterns. [Exact sideways reconstruction in the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30EntropicBorders.lean#L441) · [Every-k theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EveryKInverse.lean)
