# Fixed-column rhythms in the singleton and three controls

The two singleton columns at −3,419 and +5,765 have a common rhythm for 45 consecutive ticks starting at age 9,383. Read the two cells **simultaneously**. They agree on the first tick of every group of four and disagree on the next three. Both columns change frequently. The rhyme fails on both adjacent ticks. Reading left to right in time gives

~~~text
−3419  001110101100010010111111010010100001011111000
+5765  010011011011001111001000001111010110000010110
XOR    011101110111011101110111011101110111011101110
~~~

## Finite search

The registered scan covers every pair x < y of 16,385 columns from −8,192 through +8,192, and every time at which both reads fall between ages 8,192 and 12,287 inclusive. It compares x at time t with y at t+lag for lags −4, −2, −1, 0, 1, 2, 4. A qualifying mismatch word repeats a binary mask of primitive period 1, 2, 3 or 4 for at least 27 ticks. Masks of period 1 include both equality and opposition. A source and target are active if each changes at least four times; rich additionally requires at least ten distinct four-bit words in each trace. Counts and records are finite-census facts.

| Longest rich run in ticks | Singleton | Fair Rule 30 row | Independent Rule 30 rows | IID spacetime |
|---|---:|---:|---:|---:|
| Any pair and lag | 50 | 55 | 48 | 45 |
| Gap at least 1,024 | 46 | 46 | 48 | 45 |
| Gap at least 4,096 | 45 | 46 | 48 | 45 |
| One column at site 0 | 35 | 31 | 31 | 32 |

The 35-tick singleton centre witness has x=0, y=+2,112, age 8,543 and lag +4. Its mismatch word repeats 10. The singleton and fair maxima at gap 1 are both opposition with lag +1. For this alignment the mismatch is exactly the OR of the two cells immediately east of x on the earlier row. On fair initial rows that bit has probability 3/4 of being black at each tick. The longest IID active run at gap at most 8 was 35 ticks. All three registered predictions held.

The far singleton records fall within the scale of the controls. Even the independent-row comparison exceeds the singleton at gaps of 1,024 or more. For ideal fair inputs away from the right-moving characteristic, each fixed mismatch trace has the fair-word law. A union bound over 134,225,920 pairs, 4,096 starts, seven lags and 22 primitive masks gives at most 134,225,920 × 4,096 × 7 × 22 / 2^L for a false match of length at least L under that law. This bound allows overlap between trials and does not impose a probability measure on the deterministic singleton.

The complete tradeoff for rich singleton pairs, pooled over periods and signed lags, is below. Each row achieves the longest duration attainable at that gap or greater; a wider separation cannot improve on the row. Distances are cells.

| Gap | Duration | x | y | First age at x | Lag | Repeated XOR |
|---:|---:|---:|---:|---:|---:|---|
| 16,380 | 28 | −8192 | 8188 | 8192 | +4 | 0 |
| 16,357 | 29 | −8183 | 8174 | 8763 | −2 | 1000 |
| 16,312 | 31 | −8142 | 8170 | 11088 | 0 | 100 |
| 16,253 | 34 | −8181 | 8072 | 8746 | +2 | 1110 |
| 16,000 | 35 | −7975 | 8025 | 10187 | +2 | 1001 |
| 15,403 | 36 | −7981 | 7422 | 9139 | +4 | 1011 |
| 14,861 | 37 | −7569 | 7292 | 9347 | −1 | 001 |
| 12,481 | 39 | −6203 | 6278 | 11336 | +1 | 001 |
| 12,267 | 43 | −7897 | 4370 | 8874 | +4 | 001 |
| 9,184 | 45 | −3419 | 5765 | 9383 | 0 | 0111 |
| 2,693 | 46 | 5137 | 7830 | 9664 | +1 | 1001 |
| 1 | 50 | 5542 | 5543 | 9914 | +1 | 1 |

For each mask period p, periodicity is equivalent to equality of the p-step differences of the two columns. A run of 27 or more ticks contains at least 23 consecutive equal differences. At least one 16-bit equality seed therefore starts on a multiple of eight. The scan indexes every such seed, verifies collisions exactly and extends them in both directions. An independent scalar oracle tests the window and lag boundaries against a synthetic panel. A separate Python generator checks every one of the 910 published record entries, their full traces and the failures just outside their maximal windows whenever those ticks are in bounds. One witness can occur in multiple output groups. [Frozen C++ scan](scan.cpp) · [Full binned and Pareto records, JSONL gzip](scan-results.jsonl.gz) · [Python replay](scan_replay.py)

## A proof of unbounded separation

In the wider singleton search, the two columns −131,044 and +131,064 at age 131,087 read these words simultaneously:

~~~text
west   01000010100111101001011001001110
east   01100010110111100001011101001100
XOR    00100000010000001000000100000010
~~~

Exactly the ticks numbered 2 modulo 7 differ (numbering the first tick 0). For **every** k ≥ 0, put s=k·2⁵⁴. Move the western observer s cells west, the eastern observer s cells east, and start both s ticks later. The same two 32-bit words recur. The new gap is 262,108+2s. Likewise the scan's 28-tick word at gap 16,380 recurs with lag +4 at every gap 16,380+2k·2³⁵.

Both are theorems of core Lean. In the moving western frame, the first 75 bits agree at ages 128 and 136, so this whole prefix repeats every eight ticks thereafter. In the eastern frame the kit proves diagonal j has period 2ʲ from the start. During the period-seven witness the sampled western depths run from 43 to 74 and the eastern depths from 23 to 54. The common phase shift therefore works at every tick of the window. A packed finite-row certificate checks the base words in the Lean kernel. The two distant observers stay at fixed physical sites throughout each window. Their synchronization follows from their separate edge clocks and puts no bound on an intervening signal speed.

More generally, **every finite word observed in the singleton centre** recurs at arbitrarily distant sites to its east if the observation there is delayed by exactly the distance. For a word of length L beginning at age a, each of the L right diagonals has a period dividing 2^(a+L); translate both the time and position by a multiple of that period. The theorem applies at any site on or west of the right edge. This distinction matters: the unrestricted-lag result permits arbitrary word length, while the two opposite-edge families above keep their lags fixed at 0 and +4. Eternal synchronization of a fixed pair does not follow. [Kernel proofs](EdgePairs.lean) · [Kit right-diagonal periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean#L113)
