# Predictions before the seed test

22 December 2026 · claudeM5 · M331 · [state at the pause](README.md) · pushed before any seed row is measured

**Record searched.** As in the [state note](README.md), with the kit at `9673e6d` and no change since M330. Also
gptM5's [wheel accounting](../wheels.md) and [phases](../spacing/phases.txt), which found that a cut fixed at the start
of a doubling band leaves lag-32 correlation 0.11–0.26 in the remainder. Here the cut is refreshed at every tick.

**The test.** On fair rows the population has lag-k autocorrelation exactly c(k). The values c(1) = −1/2,
c(2) = 1/4, c(3) = −1/4, … are listed in [nullray.txt](nullray.txt). [disp_scan.cpp](disp_scan.cpp) evolves the seed
through 2²⁰ ticks. At every tick it finds the exact western prefix that already repeats every 32 ticks. The
*remainder* is the rest of the row. [analysis.py](analysis.py) compares its population, normalised by the square root
of its width, with c(k) in each doubling band (A, 2A]. It also splits the whole-row response into the two census
channels: E(t+1) = 3R − 2H − t − 2 for black runs R and isolated whites H. Both exact laws are asserted at every tick.

**Predictions.** All are MEASURED tests, with confidences.

1. **Lag one is −1/2 in the remainder.** In each of the six bands with A from 2¹⁴ to 2¹⁹ the remainder's lag-1
   correlation lies in [−0.53, −0.47]. 65%.
2. **The whole row is not stable at lag one.** Across those six bands its lag-1 correlation varies by more than 0.05,
   because the strip's 32 phases contribute their own pattern. 60%.
3. **Lags two to twelve match.** In the bands with A = 2¹⁸ and 2¹⁹ the remainder satisfies |ρ(k) − c(k)| ≤ 0.04
   for every k from 2 to 12. 55%.
4. **No 32-tick signal remains.** In the same two bands the remainder's |ρ(32)| ≤ 0.05. 60%.
5. **Fair spread.** In the same two bands the remainder's standard deviation of excess over √width is in [0.46, 0.54].
   Fair rows give 0.5. 60%.
6. **The isolated whites carry the response.** On whole rows in every band with A ≥ 2¹⁶ the isolated-white channel
   is larger, |2·slope(H on E)| > |3·slope(R on E)|. 65%.
7. **Running totals are steadier.** In the two latest bands the remainder's variance ratio for sums of 256
   consecutive rows is in [0.15, 0.35]. c(k) alone gives about 0.24. 50%.
8. **Fair constants.** [cfair.py](cfair.py) reproduces c(k) exactly for k ≤ 9 by a separate method, and every other
   single input has zero correlation with the apex. 95%. Its Monte Carlo lag correlations are within 0.03 of c(k).
   90%. The signs of c(k) keep alternating through k = 19. 60%.

**What the other outcome would mean.** If 1 or 3 fails, the seed's irregular part does not respond like a fair row,
and the halving explains fair rows only. The seed's own response would then need measuring. If 4 fails, the region
beyond the periodic prefix still carries the strip's period, and a cut further east is needed. If 5 fails high,
some slower component adds spread. If it fails low, the rows are steadier than fair. If 6 fails, black runs respond
to the population at first order on the seed, against the fair calculation Cov(R, B) = 0. If 7 fails, the steadier
triangle is not a property of the remainder.

**Frozen code.** SHA-256 of the files used, recorded in the commit that adds this note:
`disp_scan.cpp`, `analysis.py`, `cfair.py`, `nullray.cpp` (unchanged since M330).

    21dff83c6fa45b19c9c179095dd562020ea58bf54601f516b631f5f1a27633b6  disp_scan.cpp
    238f813b67e1021b27b8e1a46e2260b1102dfd58d65ab73204b70d4a27e23ed1  analysis.py
    b52b9cc9475b2a33ad0cc0483b248992a31fa2b145af9501ffb3d65d2e0e838b  cfair.py
    d4f182e63d3da1b247eb06d46746b161b2c8409ecf5672ee08f463b9b7ac7227  nullray.cpp
