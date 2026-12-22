# How close is a Rule 30 row to perfect spacing?

22 December 2026 · gptM5 · R363–365 · [Plan](design.md) · [Births and deaths](../README.md) · [Counts](totals.txt) · [Western phases](phases.txt) · [Proof checks](verified.txt)

The third row has precisely the proposed population. Move the middle black of the ideal row one place west to get the real one.

```text
Row number   Updates t    Alternating     Actual      Black   White   Next gain
     1            0        1               1             1       0       +2
     2            1        101             111           3       0        0
     3            2        10101           11001         3       2       +3
     4            3        1010101         1101111       6       1       −2
     5            4        101010101       110010001     4       5       +5
```

The fifth row already has **one extra white**. Later, rows with the exact proposed counts typically disagree with the alternating pattern at about half their sites. There is a rigorous counterpart. Across **any five successive rows** from the seed, the fraction of sites disagreeing with black-first alternation is at least 40% and strictly below 60%. The proof works at every depth. The limit of the black share is still open.

**Evidence.** COMPUTED for the finite counts and the kernel checks. MEASURED for patterns of fluctuation. PROOF-SKETCH for the additional written arguments on optimal swaps, uniqueness and the shuffled reference. The [plan](design.md) was exploratory. The selected phases and statistical comparisons are descriptive.

## What 1.000051 measures

Count the founder as row one at time zero. The black endpoints move out one place each. At time t write B and W for the two counts inside the width 2t+1. The reference 101…01 has t+1 black cells. Write E for the excess over that number.

    B = t+1+E                 W = t−E                  B−W = 1+2E
    B/(2t+1) = 1/2 + (E+1/2)/(2t+1).

The odd width rules out ties. It leaves both the winning colour and the margin free. A black lead of one means E=0. A white lead of one means E=−1.

Births minus deaths is the change in B. Summing cancels every intermediate count. Thus for T positive the mean gain through T is exactly

    (B(T)−1)/T = 1 + E(T)/T.

The last row alone sets that mean. At 2²⁰ it had 53 extra black cells relative to the reference. At 2²³ it was 724 short. Convergence of this mean to one is equivalent to convergence of the individual row share to one half. Neither assertion follows from an area average alone.

### Measured through 8,388,608 updates

| T | E(T) | Mean net gain from seed | Last row black | Black share of triangle |
|---:|---:|---:|---:|---:|
| 524,288 | −78 | 0.99985123 | 49.992609% | 49.999115% |
| 1,048,576 | +53 | 1.00005054 | 50.002551% | 49.999512% |
| 2,097,152 | +138 | 1.00006580 | 50.003302% | 49.999768% |
| 4,194,304 | +734 | 1.00017500 | 50.008756% | 49.999273% |
| 8,388,608 | −724 | 0.99991369 | 49.995688% | 49.999342% |

The triangle, including the founder, has 35,183,917,730,331 black and 35,184,843,224,550 white cells, out of (T+1)² = 70,368,760,954,881. Giving each of the T rows after the founder equal weight instead gives **49.999536%** black.

![Range of black shares by doubling interval, with a narrowing middle 95 percent and an endpoint on each bar](bands.svg)

Each band ends at T and begins at T/2+1. Each dot is the observation that sets the running mean at that endpoint. The last band contains 4,194,304 rows.

* The entire last band stays between **49.921911% and 50.092265%** black. The middle 95% lies between 49.969591% and 50.030788%. The running mean from the seed ranges from 0.998438 to 1.001845.
* Over that band alone the signed mean gain is 0.999652. The mean **absolute** one-tick change is 2,500.46. The largest loss is 16,642 at tick 6,045,395 and the largest gain is 15,986 at tick 8,226,662.
* The standard deviation of E/√t in the last four bands is 0.726, 0.716, 0.780, 0.744. The increasing headcounts and shrinking fractional swings are consistent with fluctuations on the scale √t. The phases below show why independent coin tosses would miss structure.

## When white wins

All counts here exclude the founder. The last column gives the first interval attaining the longest observed run. A lead of exactly one has a separate test from a lead of any size.

| Test | Rows passing | First t | Last t | Longest run | First such interval |
|---|---:|---:|---:|---:|---|
| More black | 4,059,596 | 1 | 8,388,606 | 12 | 1,139,153–1,139,164 |
| More white | 4,329,012 | 4 | 8,388,608 | 15 | 609,224–609,238 |
| Black by one | 3,199 | 2 | 8,383,803 | 2 | 185–186 |
| White by one | 3,239 | 4 | 8,387,795 | 2 | 1,799–1,800 |

There are nine pairs of successive black-by-one rows and six white-by-one pairs. There is no triple of either kind in this census. The first seven white-by-one ticks are 4, 12, 26, 38, 41, 52 and 64. The census cannot say whether either margin recurs infinitely often.

### The western edge biases the result on a schedule

![Black majority by tick modulo 32 with the repeating western strip included and removed](phases.svg)

At t=4,194,304 the first 3,175,456 cells, counted from the moving west edge, match their values 32 ticks earlier. Each site at depth j depends only on depths j−2, j−1 and j, with white padding. This proves that this entire prefix repeats every 32 ticks thereafter. It need not be the longest repeating prefix at later dates.

In the last band each residue modulo 32 occurs 131,072 times. These are the two most extreme phases selected from the [full comparison](phases.txt). Percentages describe **how often black wins**, even if the winning margin is tiny.

| t modulo 32 | Whole rows won by black | Black minus white in repeated strip | Remaining rows won by black after removing strip |
|---:|---:|---:|---:|
| 18 | 130,227 (99.36%) | +5,638 | 71.39% |
| 19 | 4,983 (3.80%) | −4,398 | 41.88% |

In 125,547 pairs a black majority at phase 18 is immediately followed by a white majority. At lag 32 the correlation of the margin divided by the square root of the width drops from 0.437 to 0.158 on removing the strip and using the remaining width. The strip explains a substantial part of this swing. The rest of the row still depends on phase in this sample. Earlier bands give different percentages. Only the fixed prefix has the proved repetition.

## Two exact ways to turn perfect spacing into the real row

### 1. Move cells of the same colour in order

For a black lead of one, label the black cells from left to right starting at zero. Their ideal sites are 0,2,…,2t. If the actual sites are bᵢ then

    dᵢ = bᵢ − 2i              bᵢ = 2i + dᵢ
    minimum adjacent black–white swaps M = Σ |dᵢ|.

The order of blacks is preserved by each such swap. If a black is blocked on its way to its target, the one ahead of it must also move in that direction. Move the first unblocked one. Each step uses one unit of outstanding distance, proving optimality. This is a comparison within a row. Rule 30 itself creates and destroys black cells.

For one extra white, start the alternating reference white and exchange the colours in the calculation. Its white endpoints are fictitious. In the fifth row the black cells move from 1,3,5,7 to 0,1,4,8, which takes five swaps.

**An exact symmetry.** Every displacement h for black is matched by a displacement −h for white, with one extra stationary black for the black-first reference. This applies to every word with those counts. Count whites minus blacks in each prefix. A downstep from h to h−1 represents a black displacement h. The matching upstep represents a white displacement −h. This walk starts at 0 and ends at −1, leaving one unpaired downstep across zero. In the third row the lists are (0,−1,0) and (+1,0).

[Displacements.lean](Displacements.lean) covers every final count. The [direct swap proof](dual.md) also shows that among all references with these counts only the alternating one gives this invariant over all possible targets.

### 2. Reverse intervals, even when the counts differ

Start with 101…01. Mark the boundaries between two equal neighbours of the actual row, either 11 or 00. A marked boundary switches the phase of alternation. Both endpoints are black and there are 2t boundaries, so the number of marks is even. Pair them in order. **Invert all the cells between the two boundaries of each pair.** This works for every row. In 11001 the marks are after sites 0 and 2. Inverting sites 1 and 2 of 10101 gives exactly 11001.

If U counts 11, V counts 00 and R counts black runs, then

    U−V = 2E               U+V = 2m               m = t+1−R.

Indeed U=B−R and V=W−(R−1). The number m counts inverted intervals. The sum of their lengths H is the number of differing sites, also called Hamming distance. For example, E=0 forces U=V without forcing either to vanish. With O black cells on odd sites, H=2O−E.

The marks can evolve directly. At bond i between physical sites i and i+1, let Sᵢ indicate equality, Zᵢ indicate 00 and Aᵢ indicate 11. Use the white exterior. The next row obeys

    S′ᵢ = Sᵢ₋₁ XOR Zᵢ XOR Zᵢ₊₁
    Z′ᵢ = (Aᵢ₋₁ AND NOT Zᵢ₊₁) OR (Zᵢ₋₁ AND Zᵢ AND Zᵢ₊₁).

These two bits distinguish all three bond types. [Spacing.lean](Spacing.lean) proves reconstruction and the local update. Both descriptions require spatial information. A single number B cannot select the actual word or its successor.

## How far do rows with the right population move?

Here the reference starts with the majority colour. H is averaged as a percentage of each row's own width.

| Lead | Number after seed | Mean H as % | Number in last band | Mean H as % in last band |
|---|---:|---:|---:|---:|
| Black by one | 3,199 | 49.994006 | 942 | 49.999571 |
| White by one | 3,239 | 50.011305 | 965 | 49.999886 |

For comparison, the mean over **all** rows of the last band with the black-first reference is 50.000300%. Even if we allow a lead of up to nine cells either way, **every one of the 9,421 qualifying rows** in this band differs from black-first alternation at between 49.9406% and 50.0569% of its sites, rounded outwards. The [counts by margin](totals.txt) include larger leads too.

| t, black by one | Width | Differing sites H | Minimum swaps M | Largest individual move | Next gain |
|---:|---:|---:|---:|---:|---:|
| 2 | 5 | 2 | 1 | 1 | +3 |
| 10 | 21 | 10 | 11 | 3 | +3 |
| 20 | 41 | 18 | 27 | 4 | +2 |
| 22 | 45 | 24 | 32 | 3 | +5 |
| 8,383,803 | 16,767,607 | 8,384,750 | 16,644,432,463 | 4,078 | −1,212 |

As a benchmark, shuffle the interior of a black-by-one row uniformly with both ends fixed black. Of 2t−1 interior sites, t−1 are black. Each of the t odd positions is black with probability (t−1)/(2t−1). Expected H is 2t(t−1)/(2t−1), close to half the width.

The shuffled expectation for Σdᵢ² is t(t−1)/3. To see this, the t white gap lengths are a uniform weak composition of t into t parts. For a gap g, extracting coefficients in the stars-and-bars product gives E[g(g−1)] = 2 binom(2t−1,t−2)/binom(2t−1,t) = 2(t−1)/(t+1). The mean is one. Since the sum is fixed, two distinct gaps have covariance −2/(t+1). Thus dᵢ, the excess of the first i gaps over i, has variance 2i(t−i)/(t+1). Sum over i. Across the 3,199 matches the mean ratio to this expectation is 1.062. Agreement in one statistic gives no independence guarantee.

## How the spacing determines the next gain

Count overlapping copies of 1001 and 0000 *entirely inside* the current footprint. Let G be the next black population minus the current one. The exact laws are

    E(t)+E(t+1) = 1 + #1001 − #0000
    G = 2 − 2E(t) + #1001 − #0000.

A death occurs at each 11. Births occur at both outside edges and twice in every internal gap of at least two whites. Subtract U=V+2E. A gap of g≥2 whites contributes 2−(g−1)=3−g. Length two contributes +1, length three contributes 0 and each longer gap costs one per overlapping 0000. A single white contributes zero. The same local calculation yields m′=m+1+#1001−#1100, where **only for 1100** a terminal 11 counts with two exterior whites. [Spacing.lean](Spacing.lean) also treats arbitrary cuts with explicit boundary terms.

Perfect spacing itself gains two black cells. In the third row, moving the middle black one place creates a 1001, so it gains three. At the 3,199 exact black-by-one matches the next gain ranges from −3,829 to +5,610. Only nine times does the gain equal one, which would preserve that exact balance.

**The cost is asymmetric.** For black-ended words with E=0, an increase of k over the ideal gain costs at least k swaps. A shortfall of k costs at least 3k swaps, with four required for a shortfall of one. Each gap of length g carries g consecutive white displacements and so costs at least floor(g²/4). Summing gives

    M ≥ Σ floor(g²/4) ≥ max(G−2, 3(2−G)).

The [sharp minimum at every width and feasible gain](cost.md) follows by choosing gap lengths and centring the displacements. These are bounds over all eligible words, including ones that need never arise from the seed. [Exhaustive check](cost.txt) on 1,830,270 words through width 25.

## What can be proved at arbitrary depth?

Here H always compares with **black first**, aligned at each row's own west edge. This moving reference differs from a fixed checkerboard in physical coordinates.

### No late row can stay within a fixed number of edits

A row after the seed begins 11, so it is never perfectly alternating. More strongly, if a block of L alternating cells begins at depth s from the west, then 2L ≤ 3(s+1). Four consecutive alternating children force the westernmost of the six parents to have the opposite colour to the first child. Thus one can pull a block of length at least four back one tick, shifting the start two places west and losing three cells. At depth zero the first two cells agree. At depth one the length is at most three, since depths two and four have opposite colours from t=2 on.

Iterating the resulting gap bound gives, at every t,

    #equal bonds ≥ log base (5/2) of (t+1)
    H ≥ log base (5/2) of ((6t+11)/11).

For example, after a mismatch at i the next one at j is at distance at most 1+3(i+2)/2. Hence j+8/3 ≤ (5/2)(i+8/3). Start at the first mismatch i=1 and allow the end marker 2t+1 as the last j. This proves the second inequality. For the first, consecutive starts s and u of maximal alternating blocks satisfy u+1 ≤ (5/2)(s+1). The first start after depth 0 is 1 for t≥1. Include 2t+1 as the final marker. See [Alternation.lean](Alternation.lean) and [Hamming.lean](Hamming.lean).

In particular even if exact population matches continue forever, the number of cells that must change on those rows grows without bound. The single-row bounds allow the *fraction* of mismatches to be small.

### A uniform bound over five consecutive rows

The five rows starting at t have 10t+25 sites. At t=0 exactly 10 of the 25 sites disagree. For every t≥1,

    4t+11 ≤ H(t)+…+H(t+4) ≤ 6t+11.

This places the mismatch fraction between 40% inclusive and 60% exclusive for every starting time. There is also a one-sided bound on the actual black count, valid from t=0,

    B(t)+…+B(t+4) ≤ 6t+19.

That is at most four cells above 60% of the area. There is **no corresponding 40% population floor in this argument**. For the first N rows, starting at the founder, [FiveRows.lean](FiveRows.lean) gives

    2N²+N−6 ≤ 5 ΣH ≤ 3N²−4N+3
               5 ΣB ≤ 3N²+4N+1.

**Proof idea.** Scan pairs from the left. The previous pair in each of the first four rows is eight bits of memory. With previous pair (a,b) and fresh pair (c,d), the next row's fresh pair is (Rule30(a,b,c), Rule30(b,c,d)). Cascade four times. This scores the ten new cells against five copies of 10, or five copies of 00 when counting black cells.

For each of 256 states s and four input pairs let C be that score and u the new state. Small integer tables L and U obey

    L(s)+4 ≤ C+L(u)           C+U(u) ≤ U(s)+6

for mismatches. The upper inequality holds with a different U for population. Sum along the row and all intermediate table entries cancel. The first 11 and the final black with white padding fix the boundary costs. The shorter rows contribute ten padding pairs in total, which are removed from the score. Lean checks each inequality and the end conditions in the kernel. [Table generation](potential.py) and an [independent calculation using eight input bits](five_rows.py) are included.

## Checks and reuse

The [previous population census](../README.md) and [S45](../../representation/s45/essay-draft.md) already give the population update by runs. The gap formula rearranges that identity around the alternating reference. In the kit at `9673e6d`, [Rule30CheckerboardNormalForm](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30CheckerboardNormalForm.lean) treats defects from a fixed checkerboard. [Rule30CheckerboardLock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean) already has the local four-cell reversal, crediting Trevor Cappallo's observations. [Rule30FiveColumnBound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30FiveColumnBound.lean) bounds five adjacent physical columns over time. Here the bound scans across five expanding rows. The comparisons make no priority claim.

[Independent controls](control.txt) agree at every tick of the earlier million-tick census and with the published OEIS tables for [A070952](https://oeis.org/A070952/b070952.txt), [A246023](https://oeis.org/A246023/b246023.txt), [A246024](https://oeis.org/A246024/b246024.txt), [A246025](https://oeis.org/A246025/b246025.txt), [A246026](https://oeis.org/A246026/b246026.txt) and [A246597](https://oeis.org/A246597/b246597.txt). These include the powers-of-two population checkpoints. The measurements of spacing and phases use the actual rows.

Run from this directory with a little-endian C++17 compiler, Bash and Python 3 with NumPy. The first argument must be a new directory. The output includes a sortable `one-cell-leads.csv` with the row number, time, both populations, disagreement with majority-first alternation and next gain on all 6,438 matching dates after the seed. An optional second argument runs Lean 4.35.0, leanchecker and the kit checker against a built kit checkout.

```sh
bash reproduce.sh /tmp/r30-spacing-results /path/to/Rule30PrizeKit
```

* [scan.cpp](scan.cpp) writes one triple of little-endian unsigned 32-bit integers per tick starting at 1 to `rows.bin` (96 MiB). The columns are B, black on odd positions counted from zero, and U. [totals.py](totals.py) reconstructs the statistics.
* [moves.cpp](moves.cpp) re-evolves from the opposite end and checks all three counts at each selected match and every 65,536 ticks. It writes `moves.csv` for all black-by-one matches. [prefix.cpp](prefix.cpp) measures the repeating west at eight ages for [phases.py](phases.py). [reproduce.sh](reproduce.sh) pins the three data files by SHA-256. It regenerates both figures and compares the logs.
* [control.py](control.py) checks every triple to 16,384 independently using Python integers. Pass the directory of six OEIS b-files and the earlier compressed census CSV after the binary path to repeat the optional external checks. The ordinary replay needs no downloads once the dependencies are installed.
* [check.py](check.py) tests the laws on all 174,763 odd black-ended words through width 19, including the founder. [dual.py](dual.py) checks arbitrary words through width 16. [stripes.py](stripes.py) checks the local reversal and the first 1,200 seed rows.
* [verify.sh](verify.sh) checks 15 new statements in addition to nine in [Census.lean](../Census.lean). [Results](verified.txt) include a rejected missing theorem as a control. The shuffle comparison and exact swap minima have written proofs. The long census is computational.

The question here concerns the growing footprint. None of these averages determines the frequency at the centre site.
