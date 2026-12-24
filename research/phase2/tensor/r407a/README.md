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
