# What two fixed observers can predict on every Rule 30 row

Fix a western site A and an eastern site B, distance d ≥ 1 apart. Watch both of them from any starting tick, treating the d−1 interior bits as unknown. At every tick when B is black, the observer predicts the colour of B at the next tick. Equivalently it predicts whether B falls from black to white. Every decision uses only the observations up to and including the current tick.

| Policy at a black B | Guarantee over the entire infinite evolution |
|---|---|
| Take a majority vote over the possible current interiors | At most d−1 mistakes in total |
| Announce a result only if all possible interiors agree | Every announcement is correct. At most 2^(d−1)−1 black ticks receive no announcement |

These are deterministic, worst-case statements for every full-line initial row. They require no random law and no bound on the time of the last exception. If B is the centre of the ordinary singleton, there are infinitely many falling transitions by the kit's no-eventually-constant theorem. Even the observer who insists on certainty therefore reports all but finitely many of them one tick ahead. [Kit theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30Prize.lean#L75)

## The candidate argument

1. Initially include all 2^(d−1) interior rows. The true interior is in the set. At gap one there is only the empty interior, and the observed western site supplies the neighbour directly.
2. If B is black, Rule 30 gives B(next) = NOT immediate_west(current), irrespective of the unobserved cell to the east. Each candidate interior therefore votes. With ties either majority answer works. If B is white this test supplies no label.
3. On receiving B(next), discard candidates that gave the wrong label at a black tick. Apply one ordinary interior Rule 30 update to each survivor, with A and B at the previous tick as its two boundary values. The true candidate survives and advances to the actual new interior. Merging identical successor states can only decrease their count.
4. If a majority forecast was wrong then at least half of the candidates were discarded. After k mistakes at most 2^(d−1−k) survivors remain, and at least one survives. Hence k ≤ d−1. If one requires unanimity, each abstention at a black tick discards at least one candidate when the true result arrives. There are at most 2^(d−1)−1 such ticks.

Keeping all surviving initial candidates, even after two have evolved to the same state, gives the same bounds. They need not give the same majority guess as the version that merges identical current interiors. The counting proof works for both. This is the finite-class halving method applied to the locally determined black-parent updates. Its cost in explicit candidates is exponential in the gap. [Classical halving argument, Algorithm 1](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf#page=6) · [Core Lean proof for every physical row and distance](StripExperts.lean) · [Runnable merged-state version](strip_forecast.py)

## Limits, direction and a lower bound

No deterministic forecaster using only the two endpoint histories can uniformly improve the black-tick error budget below floor(d/2) for all starting rows. Choose a length-d western word in advance. Begin the eastern word with black. Whenever its current bit is black, append the opposite of the forecaster's next-bit guess. After white, append black. The first d−1 parents contain at least floor(d/2) black cells because the first is black and whites are isolated. Every black forecast is wrong. The two length-d endpoint words are jointly realizable under Rule 30: their westernmost initial ancestors are distinct, so they can be assigned in triangular order. This gives a genuine full-line starting row for that predictor. On a fair row the expected number of errors on black ticks in those first d−1 updates is exactly (d−1)/4. The deterministic lower bound compares forecasters required to issue a prediction on every black tick. [Finite realization](TracePairs.lean)

A forecast of the western end from those same two histories faces a fresh western input on every future tick under the fair law. Each individual fair column is also an independent fair temporal stream. Thus the extra history and the direction matter. At the actual singleton, even a complete central prefix, with the initial eastern half fixed, admits extensions giving either next central bit when the observer has no western trace. The formal statement quantifies over all initial histories compatible with those data. [Centre-only ambiguity](PrizeSignal.lean) · [Fair-row calculation](predictive-all-gaps.md)

For all-tick forecasting, suppose a white parent receives a black guess with probability one third. Among m updates, the expected number of white-parent errors is (n00+2n01)/3, where nab counts transitions from a to b. Transition balance gives n00+2n01 = m−n11+last−first ≤ m+1. Adding the majority policy's black mistakes gives expected error at most d−1+(m+1)/3 on every row, hence asymptotic expected accuracy at least two thirds. Randomness here belongs to the forecaster. Once a strip is known exactly, the d−1 term disappears. A repeating 001 tail reaches the bound for the fixed white-parent fallback. The kit realization theorem permits such a tail after a reset on a full-line row. [Formal accounting and control](BlackForecast.lean)

## Trying the policies

Run `python strip_forecast.py 16 --black-only certain` and supply one pair of bits per line, western then eastern. At a black eastern tick, 0 is a certified falling transition and 1 is a certified continuation of black. A question mark means either the eastern cell is white or the candidates disagree. Use `--black-only majority` to issue a guess at every black tick. For forecasting white-parent ticks as well, the practical fair-trained table and the exact adjacent-cone tables have separate measured and mathematical guarantees. [Singleton measurements](strip-singleton.md) · [64-cell certificate](wide-strip-cert.md)
