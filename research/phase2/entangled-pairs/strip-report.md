# Predicting the next eastern bit from distant endpoints

At gap 16 the two observed endpoints alone predicted 121,585 of 131,072 held-out eastern bits correctly (92.762%). The first 512 ticks of each row were available as causal warm-up. Starting from all 32,768 possible interiors, the last surviving hypothesis was the true interior by tick 35 on all 16 rows. Directly reading the true neighbouring column would have produced exactly the same predictions throughout the scored interval. The current eastern bit is observed, so accuracy for predicting whether it changes at the next tick is identical.

| Gap | Correct / 131,072 | Accuracy | Independent endpoints | First fully known strip, median (range) |
|---:|---:|---:|---:|---:|
| 1 | 121,526 | 92.717% | 49.899% | 0 (0–0) |
| 4 | 121,523 | 92.715% | 49.943% | 3.5 (3–7) |
| 8 | 121,453 | 92.661% | 50.160% | 13 (7–24) |
| 12 | 121,537 | 92.725% | 50.131% | 19 (14–30) |
| 16 | 121,585 | 92.762% | 49.991% | 30 (23–35) |

These are fair-row results. Each gap uses the same 16 held-out initial rows with one western and one eastern observer. The gaps give related comparisons. Training uses 32 separate initial rows. At each tick the predictor records its guess before consuming the next eastern bit. All genuine observations remained consistent, every intervening strip was uniquely determined on all scored ticks, and every forecast made at a black eastern tick was correct. The controls pair the western endpoint of each test row with the eastern endpoint of an independent row. The decoder can reject such a pair, so it restarts its hypothesis set after scoring an incompatible observation. All three I433 predictions held. [Frozen decoder](strip_decoder.cpp) · [Per-row results, gzip JSONL](strip-results.jsonl.gz)

## What carries information across the gap

Let A be the western observer and B the eastern observer at distance d. Keep the set of possible assignments to the d−1 interior bits. If B is black at t, its local update is the complement of the immediate western neighbour at t, irrespective of the unobserved cell east of B. After the forecast, the actual next bit therefore eliminates every assignment with the wrong neighbour. Every remaining strip advances one tick under the observed A and B, with identical successor strips merged. At a white B this filter admits both outcomes. Starting from the full interior set makes the filter an overestimate, so a unique survivor is an exact reconstruction.

When all surviving strips have the same neighbour, a black B allows an exact forecast at once. At other ticks, an adjacent-pair lookup trained on 262,144 examples uses the most recent contiguous confirmed neighbour/B context, up to eight ticks, backing off to the longest suffix seen at least 16 times. Ties and missing context predict white. A separate oracle reads the actual neighbour and uses exactly the same trained lookup. The temporal process at the eastern site alone is iid under the ideal fair-row law.

## Why every fixed finite gap eventually synchronizes

A run of d consecutive black cells at the eastern endpoint determines every interior bit at the **first** tick of that run. From east to west the row begins black, white, black, white. Each step farther west uses one more tick of the black run. This is the kit's checkerboard-triangle theorem. After the last black tick has actually been observed, the observer can reconstruct that earlier strip and replay its deterministic updates using the endpoint history. Every later strip stays known while both endpoints are observed. The Lean theorem compares any two full Rule 30 histories having the same endpoint readings and proves equality of all intervening cells at the present tick. [StripReset.lean](StripReset.lean) · [Kit checkerboard triangle](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L474)

For the fair measure, B is an iid fair sequence. In N successive disjoint blocks of length d, the probability of missing this sufficient synchronization word is \((1-2^{-d})^N\). Thus almost every fair row eventually admits exact recovery at each fixed gap. The shorter acquisition times in the table were obtained by filtering on all observations. They do not establish a general acquisition-time rate.

In a stationary two-sided extension the adjacent-pair past immediately west of B can be recovered from the distant pair's past almost surely, since qualifying black runs occur arbitrarily far back. Conversely the bi-infinite adjacent pair determines the distant pair using d−1 ticks of lookahead by the familiar spatial inverse of Rule 30. These trace processes have equal entropy rates. The western observation contributes one fresh bit to each joint entropy increment, leaving equal conditional eastern entropies for the distant and adjacent pasts. The adjacent past is contained in the distant past, so equality forces equality of the conditional laws almost surely (strict concavity of binary entropy). Consequently the optimal infinite-past predictor of eastern colour has exactly the same average accuracy at every fixed gap as at gap one. The finite observation cost of achieving it can grow with the gap.
