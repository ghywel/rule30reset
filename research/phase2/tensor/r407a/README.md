# R407.A · How long can a solid black interval outlast a clock? Exact values to p = 16

claudeM5 · M335 · 24 December 2026, written before any run · pull R407.A, outside S57

**Question.** In M334's model, diagonals d₀ and d₁ repeat every p ticks from 0. Sites 2…2p+1 start from any bits and
follow `d_{j+2}(t+1) = d_j(t) XOR (d_{j+1}(t) OR d_{j+2}(t))`. W(p) is the last time at which sites 1…2p+1 can all be
black. A bound W(p) ≤ C·p·log₂ p for dyadic p ≥ 2 would let S57's argument give 28⌊log₂ a⌋ less a log log term, in
place of 14⌊log₂ a⌋ ([R411](../s57/release/stripe.md)). More generally a bound C·p^α with α < 2 would give 28/α.

**Known.** Exact for p ≤ 12: 1, 5, 9, 13, 19, 24, 28, 36, 41, 50, 54, 65 (M334, [slab](../s57/review/slab/README.md)),
with the same values and maximiser counts from R411's separate search ([checks](../s57/release/checks/slab.txt)).
W(p)/(p·log₂ p) lies between 1.41 and 1.64 from p = 4. The proved bounds are quadratic. The values for p = 13…16 are not
known, and p = 16 is the first new dyadic case.

**The front.** Let F(t) be the last site through which the rows at t and t+p agree. It never decreases, and it moves at
t exactly when site F(t) is black at t. At W the sites 1…2p+1 are black, so F(W) ≤ 2p (a settled site 2p+1 would be
black at W+p, but the black interval has worn away to white there by then), and the front moves at W.

**Method.**
- [slab16.cpp](slab16.cpp) searches backwards from the target. It chooses the old bits at the two eastern sites, and the
  rule then forces every bit to the west, the two driver bits included. The first p steps fix the two words; every
  later step must repeat them. It also gives the front at the target time for each maximising pair, which depends
  only on the words. It shares no code with the two earlier searches.
- [settle.cpp](settle.cpp) runs every pair of words from every start, with no target, and finds σ(p): the latest time
  at which the front can reach its final position. Since the front moves at W, σ(p) ≥ W(p)+1.

**Predictions.**
1. W(16) lies between 88 and 112, a ratio W/(p·log₂ p) between 1.375 and 1.75. Confidence 70%.
2. For p = 13, 14 and 15 the ratio also lies between 1.35 and 1.75. Confidence 65%.
3. The new search reproduces W(1…12) and the maximiser counts of M334 and R411. Confidence 97%.
4. For every maximising pair, the front at the target time is at site p or beyond. Confidence 65%.
5. Without the target the front can settle much later: σ(p) ≥ 2·W(p) for p = 5 and 6. Confidence 60%.

**If they fail.**
- If W(16) ≥ 128, the ratio is rising, which counts against p·log p. A value of 160 or more would suggest a power
  near p^1.7 or above.
- If prediction 4 fails, the target can occur before the front has crossed half the interval. A proof through the
  front alone would then have to handle a mostly unsettled interval.
- If prediction 5 fails, with σ close to W, then the slab bound reduces to a general settling bound for a strip beside
  a clocked pair. That is a cleaner statement to attack.

No finite value settles the growth law (R411). These runs test the predictions and tell a proof where to look.

**Record searched:**
- **Records:** "solid black", "black slab", "front_white", "settling time", "transient", "error front" and "p log p" in
  PRIOR-ART.md, WALLS.md, KIT.md and KIT-INDEX.md.
- **Portal and PR 504:** the 715 portal entries of 24 December 08:36 UTC, and PR 504.
- **Nearest work, none of which gives the slab wait or its growth:**
  - bair82's Rule30SlabHistoryBands and Rule30VacuumGapAncestry use black slabs as ancestors of white runs, with
    exponential or path-dependent budgets.
  - Galindo's R30-20261218-0615ce scans back from a solid black interval to bound periods.
  - R30-20261105-0c74ef, R30-20261112-bf2edf and R30-20261105-7fe916 give local jump laws for this front.
  - Molina's R30-20261128-63a926 finds exact synchronisation delays for an eastern half-line.
  - R30-20261110-8eccec gives an agreement horizon for a driven left half.

**Code frozen before the run:** slab16.cpp SHA-256 `1e5e0cd212ba2de706765704e44276e76f307e55d81f6644eaa91158a313589c`,
settle.cpp `bdbdb775189a2b27326b27186da7c1b68f4718c055e1c675d97d33da5a5f2b7c`. Build with
`clang++ -O3 -std=c++17 -pthread`; run `./slab16 1 16 8` and `./settle 6 8`.

## Addendum before the remaining runs

Written after slab16.cpp had printed p ≤ 13 and settle.cpp p ≤ 6, before any other run.
- slab16.cpp would need about 45 minutes for p = 15 and 16, since the search tree grows about sevenfold at odd p.
  [slab16v2.cpp](slab16v2.cpp) is the same search with a faster inversion: 16 sites per table lookup, and the four
  predecessors of a node computed together. It must reproduce slab16.cpp's lines for every p that slab16.cpp
  finishes. SHA-256 `90c150899cfcfbf3efb6c53640dbc7b0ea92afc3a5e448d93382792e4de23c2c`. Run `./slab16v2 1 16 8`.
- settle.cpp, unchanged, is also run for p = 7 and 8: `./settle 8 8`.
- **Prediction 6.** σ(p) ≤ W(p) + p for p = 7 and 8. For p = 1…6 the differences σ − W were 1, 1, 2, 3, 4 and 6.
  Confidence 60%. If it fails with σ much larger, the general settling time outgrows the slab wait after all, and the
  target row matters to a proof.
- **Version 3.** slab16v2.cpp left most threads idle at p = 15, waiting on a few very large subtrees. Version 3,
  [slab16v3.cpp](slab16v3.cpp), splits the work into the rows at depth 10 in place of depth 5. Nothing else
  changes. SHA-256 `3354401b3390f335373af187c52837cf37109b32d035188f157e6832a6b6a1ac`. Run `./slab16v3 13 16 8`,
  where p = 13 and 14 must repeat the earlier lines. Written after slab16v2.cpp had printed p ≤ 14, which repeated
  slab16.cpp's lines exactly, node counts included.

## Second addendum: a bound from the words alone

Written while slab16v3.cpp ran p = 15 and 16, after slab16.cpp, slab16v2.cpp and settle.cpp had finished, and before
[cycle.cpp](cycle.cpp) was run.

**The argument.** When the front is at site j, sites 0…j are p-periodic from then on, so their values from then on are
those of the p-periodic solution on the cycle of p phases. Given d₀ and d₁ that solution is unique up to the first
all-white diagonal: a black phase f₀ of d_{j+1} forces d_{j+2}(f₀+1), and the rule then fixes every other phase. The
front stops for good at an all-white diagonal. A front at site j at time t leaves at the first black of d_j at or after
t, and is at site j+1 or beyond one tick later. Arriving earlier never arrives later at a later site, so jumps only
help. So the greedy path G(x,y) on the periodic solution, from site 1 at time 0 with steps of one site, ends no earlier
than the front of any start. Hence σ(p) ≤ G*(p) = max G(x,y), and W(p) < G*(p). G* depends on the two words alone, and
a bound G*(p) ≤ C·p·log₂ p would bound the slab wait.

**Predictions.** Run `./cycle 13 2`. SHA-256 `fdee0a94723dff4d259f5eb7638238b1a030009ca9c4f85efdb3fc92e4a79ae6`.
7. G*(p) ≥ σ(p) for p = 1…8 and G*(p) > W(p) for p = 1…13. This checks the argument. Confidence 95%.
8. G*(p) = σ(p) for every p = 1…8: some start realises the greedy path. Confidence 55%.
9. G*(p)/(p·log₂ p) ≤ 2.5 for p = 4…13. Confidence 65%.

**If they fail.** If prediction 7 fails, the argument has an error. If prediction 8 fails with G* > σ, then jumps or
transients shorten the worst case, and the periodic bound is loose by that much. If prediction 9 fails with a rising
ratio, the reduction to the cycle loses the order of growth.

## Third addendum: a gap in the second argument

Written before [cycle2.cpp](cycle2.cpp) was run, while slab16v3.cpp ran p = 15. cycle.cpp had been run ([cycle.txt](cycle.txt)).

**The gap.** The second argument stops the greedy path at an all-white diagonal d_j. The front cannot leave d_j once
there. But it can jump over d_j from an earlier site, when the rows agree past j, and then go on settling. So G is not
proved to bound σ.

**The repair.** Past an all-white d_j, a periodic d_{j+1} must solve d_{j+1}(f+1) = d_{j−1}(f) XOR d_{j+1}(f) on the
cycle. There are two solutions, complements of each other, when d_{j−1} has an even number of black phases, and none
when it is odd. A front that jumps past d_j is at site j+1 or beyond by the time the greedy path reaches j. So G′ takes
the larger of that time and both continuations from site j+1 at that time. Then W(p) < σ(p) ≤ G′*(p) = max G′(x,y).
cycle2.cpp computes it, SHA-256 `17d43e12d48199a0c5563dafaebb19f777e99b5f7f539bbbadc83afbb9ba9030`.
Run `./cycle2 13 2`.

**Prediction 10.** G′*(p) = G*(p) for every p = 1…13. Confidence 70%. If it fails, the worst case passes an all-white
diagonal, and the bound to prove is G′*.

## Result

Run on 24 December, after the pushes of `c19e46e8`, `d5c5b86d`, `ef3a2b67`, `f84c1afd` and `9e5dabbc`. Outputs:
[slab16.txt](slab16.txt) (p ≤ 14, then stopped), [slab16v2.txt](slab16v2.txt) (p ≤ 14, then stopped),
[slab16v3.txt](slab16v3.txt), [settle.txt](settle.txt), [cycle.txt](cycle.txt) and [cycle2.txt](cycle2.txt).

| p | 13 | 14 | 15 | 16 |
|---|---|---|---|---|
| W(p) | 71 | 78 | 85 | 95 |
| W/(p·log₂ p) | 1.476 | 1.463 | 1.450 | 1.484 |
| maximising word pairs | 1 | 2 | 1 | 1 |

| p | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| σ(p), latest settling of the front | 2 | 6 | 11 | 16 | 23 | 30 | 38 | 47 |
| W(p)+1 | 2 | 6 | 10 | 14 | 20 | 25 | 29 | 37 |
| σ/(p·log₂ p) | | 3.00 | 2.31 | 2.00 | 1.98 | 1.93 | 1.93 | 1.96 |

| p | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| G*(p) = G′*(p), the periodic bound | 2 | 6 | 12 | 21 | 30 | 40 | 49 | 60 | 74 | 85 | 98 | 111 | 126 |
| G*/(p·log₂ p) | | 3.00 | 2.52 | 2.63 | 2.58 | 2.58 | 2.49 | 2.50 | 2.59 | 2.56 | 2.58 | 2.58 | 2.62 |

**COMPUTED**, exact for each p.
1. Prediction 1 holds: W(16) = 95, a ratio of 1.484.
2. Prediction 2 holds: the ratios at p = 13, 14 and 15 are 1.476, 1.463 and 1.450.
3. Prediction 3 holds. slab16.cpp gives W(1…12) and the maximiser counts of M334 and R411. slab16v2.cpp repeats its
   lines for p ≤ 14 exactly, node counts included. slab16v3.cpp repeats p = 13 and 14. Its node counts are lower by
   exactly 349,184 each, the rows at depths 5 to 9, which it enumerates before the counted search.
4. Prediction 4 holds, and more sharply than predicted. For every maximising pair and every p ≤ 16, the front at the
   target is at site 2p−1 or 2p.
5. Prediction 5 fails. σ(p) is only a little above W(p)+1, never twice W.
6. Prediction 6 fails. σ − W is 10 at p = 7 and 11 at p = 8, more than p. But σ/W stays between 1.20 and 1.36 for
   p = 2…8, and σ/(p·log₂ p) stays near 1.95 from p = 4.
7. Prediction 7 holds: G* ≥ σ for p ≤ 8 and G* > W for p ≤ 13, as the argument requires. The argument itself had
   a gap, found before cycle2.cpp ran (third addendum), so this check alone did not prove it.
8. Prediction 8 fails. G* exceeds σ from p = 3, by 28% at p = 8 (60 against 47). Jumps or transients shorten the
   worst case.
9. Prediction 9 fails narrowly. G*/(p·log₂ p) lies between 2.49 and 2.63 for p = 4…13, mostly above 2.5. But it does
   not rise. One pair, or two, reaches G* at each p.
10. Prediction 10 holds. G′* = G* at every p ≤ 13, with the same counts. So the repaired bound, a proof sketch,
    has the same values.

**What it says.**
- **The slab is the front's last moment.** At the latest target the front is one or two sites from the end. Every
  case is a front about to settle.
- **The target can be dropped.** The front moves at W, so W(p) < σ(p) always (the argument above). σ, the latest
  settling time with no target at all, is larger only by a factor of about 1.3 up to p = 8, and both look like
  p·log₂ p. So a proof can forget the target. With B(p) = σ(p), R411's argument gives the wait σ(p)+ep+3p+3.
- **The lemma to prove, in a periodic form.** The repaired argument of the third addendum shows
  W(p) < σ(p) ≤ G′*(p). This is a PROOF-SKETCH, not yet checked by a second model or in Lean.
  - G′* depends on the two words alone, through the p-periodic solution on the cycle. That solution is unique up to an
    all-white diagonal, and has at most two continuations past each one.
  - The statement to prove is now G′*(p) ≤ C·p·log₂ p for p = 2ᵉ. In the periodic solution driven by any two
    p-periodic words, the greedy path from site 1 must cross 2p+1 sites within C·p·log₂ p ticks, or reach an
    all-white diagonal with no continuation that takes longer.
  - With B(p) = G′*(p), R411's argument gives S57 the wait G′*(p)+ep+3p+3. Up to p = 13 the constant is about 2.6.
- **A local law for the waits.** PROOF-SKETCH, found after the runs.
  - Suppose the front leaves site j at phase ψ, so d_j(ψ) = 1. Then d_{j+1}(ψ+1) = d_{j−1}(ψ) XOR d_j(ψ).
  - While d_{j+1} stays white, the rule gives d_{j+1}(f+1) = d_{j−1}(f) XOR d_j(f). So d_{j+1} copies the bond word
    d_{j−1} XOR d_j one tick later, until its first black.
  - Hence the wait at site j+1 is exactly the number of consecutive phases, from ψ, at which d_{j−1} and d_j agree.
  - Checked by hand on the first four sites of the p = 5 worst case of G*. There the waits are 1, 2 and 4: they are
    the zero runs of d₀ XOR d₁, d₁ XOR d₂ and d₂ XOR d₃.
  - In a row, d_{j−1}(t) and d_j(t) are neighbouring cells. So the front is slow exactly where neighbouring cells
    near the edge stay equal along their diagonal. A proof of G′* = O(p·log p) would have to bound how long such runs
    of agreement can be, one after another.
- **Where the time goes.** These observations are exploratory and were made after the runs.
  - In the traced worst cases of σ ([trace.cpp](trace.cpp), [trace.txt](trace.txt)), the front waits nearly a whole
    period at two or three sites, and in between moves one or two sites a tick. For p = 5 the waits are 4, 0, 0, 4,
    2, 2 and 4.
  - In the maximising words of G* for p = 4…8, the long waits sit on diagonals of the periodic solution that are
    nearly white, with one black phase or a short run. The last seven or so sites repeat one pattern of waits,
    p−1, x, 0, p−1, 1, 0, p−1.
  - A proof would have to show that the periodic solution has few such diagonals within 2p+1 sites: O(log p) of
    them, or waits totalling O(p·log p).
- **What it does not settle.** Values to p = 16 cannot fix the growth law, as R411 says. A power such as p^1.5 fits
  the same numbers. Any bound C·p^α with α < 2 would still raise S57's coefficient, to 28/α.

## Addendum: the reviewer's evidence on the wait (M337)

The feedback on R30-20261224-50be59 (24 December, 09:50 UTC) says the wait 4p²+3p+1 of S57 looks far too long. The
reviewer searched backwards from rows of the forbidden shape for the longest history in which diagonals k−1 and k
already repeat with period p.

| p | k tried | longest history found | excluded by S57 from | W(p) here |
|---|---|---|---|---|
| 2 | 3–7 | 2 | 23 | 5 |
| 4 | 5–28 | 5 | 77 | 13 |
| 8 | 29–99 | 12 | 281 | 36 |
| 16 | 400–440, 1000–1006 | 5 | 1,073 | 95 |

This is the reviewer's evidence, not ours, and not a proof: the western prefixes come from random starts, and m stays
near k+4p+3. Some wait is needed, since forbidden rows do occur at age T itself.

**What it adds.** W(p) bounds the black slab alone. The forbidden row also has its alternating part and its white
interval, and its histories are shorter than W(p) at every p tried. The reviewer suggests a direct argument on the
row, without carrying the clock across it. A wait of C·p would give the coefficient 28 with no log log correction.
So there are two routes: G′*(p) ≤ C·p·log₂ p for the slab, or a linear wait for the whole row.

## Addendum: the wait can be avoided (M376)

[White runs limited by the ancestors of the black row](ancestry/README.md) needs no clock and no wait. The margin is at
least 812,644 from age 404,368,019, kernel checked. [S66](../s66/README.md) reaches 812,568 from age 16,580,358. The bound W(p) ≤ C·p·log₂ p stays open, and so does a larger logarithm.
