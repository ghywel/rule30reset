# A finite past always leaves some fair forecast error

Give an observer all $n$ ticks at every site $p\le0$, beginning at tick zero, on a two-sided fair initial row. For every $n\ge0$, forecasting $X_0(n)$ has average error at least $2^{-(n+1)}$. The conditional Shannon entropy of that bit is at least $2^{-n}$. This applies in particular to the adjacent pair, so K135's excess entropy satisfies $\eta(n+1)\ge2^{-n}$. At $n\ge1$ the obstruction occurs on white parent ticks, where the conditional error of the adjacent-pair predictor is at least $2^{-n}$. [Kernel construction](AntiDiagonalFloor.lean)

Give a stronger observer every initial bit except $X_n(0)$. This determines every western observation through age $n-1$ by finite propagation. Flipping the missing bit changes the target at tick $n$ exactly when each of these $n$ gate cells is white:

$$X_{n-1-s}(s),\qquad 0\le s<n.$$

This is the kit's extremal-eastern-input theorem. The kit also counts the corresponding pivotal inputs exactly in **Rule30ConeNoiseStability**. Each gate depends only on input sites at most $n-1$. Its westernmost input $n-1-2s$ appears permutively. These $n$ westernmost inputs are distinct. For each fixed setting of all the other initial bits, one assignment to the $n$ pivots realizes each of the $2^n$ possible gate words. Thus the all-white word has probability exactly $2^{-n}$. [Kit's rightmost sensitivity theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30LightCone.lean#L158) · [Existing pivotal count](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean) · [Triangular finite-fibre law](../../entangled-pairs/TracePairs.lean)

On that word the oracle's unknown bit flips the answer, so its best success is one half. On every other gate word it knows the answer. Its exact Bayes error is therefore $2^{-(n+1)}$, and its exact conditional entropy is $2^{-n}$ bits. Removing the oracle information can only increase either uncertainty. The kernel verifies the unique gate assignment, the target-flip equivalence, equality of the two complete western observation histories and a forecast error on every face of the initial cube formed by the pivots and site $n$.

With the adjacent pair, one tick of memory has error exactly $1/4$, and two ticks have error exactly $1/8$ by K135's exact counts. At longer memories the finite bound drops exponentially and leaves the limiting fair entropy open. The claim concerns predicting under the fair initial law.
