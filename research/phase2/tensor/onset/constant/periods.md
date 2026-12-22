# Which spatial periods occur among the ancestors?

[Four outcomes](README.md) · [Rule30ConstantSpectrum.lean](Rule30ConstantSpectrum.lean) · [WaveBasin.lean](WaveBasin.lean)

A spatial period is the length of a repeating block across a row.
A temporal period concerns repetition down columns. All periods in
the following table are **least spatial periods at time zero**.

| Destination | Starting periods attained |
|---|---|
| All white after finitely many ticks | 1 and every 3·2^k, k ≥ 0 |
| The travelling 11100 wave after finitely many ticks | Every 5·2^k, k ≥ 0 |
| A specified nonconstant periodic row y of least period p | Either p alone or every p·2^k, k ≥ 0 |

Time zero is allowed. In all three lines the list gives possible
periods, not a test for a specific word of that period. The last line
concerns reaching y **exactly**, including its spatial phase.

## One test for every nonconstant periodic target

On a ring of size 2p, ask whether any word with least period exactly 2p
can reach y within **strictly fewer than 2^(2p) steps**. If yes, every
multiplier 1, 2, 4, 8, … occurs on the infinite line. Otherwise all
ancestors are on the same temporal cycle as y, and all have period p.
The test is finite and exponential. There is no claimed fast algorithm.

Here is why the first doubling decides infinitely many questions.

* A period is preserved as a period under a step. Lowry's whole-line
  inverse theorem gives period 2p to every predecessor of the nonconstant
  image. A smaller period would pass forward. An intermediate period q
  strictly between p and 2p would give period q−p to the image by taking
  the difference there. Thus a least period stays or doubles going back.
  All intermediate powers are visited on a descent. See `least_descent`.
* Every row has arbitrarily deep pasts. For one step, replace the target
  beyond a movable eastern cut by a checkerboard, use Cappallo's inverse
  and take a diagonal limit via the kit's binary compactness theorem.
  Iterate. This follows the kit's existing private surjectivity argument.
* Suppose some ancestor z, possibly y itself, never returns to z.
  Take a past of z of length 2^(p·2^k). If its least period were smaller
  than p·2^k, its finite ring would repeat a state before or at z. Then z
  would be on a cycle, impossible. Thus the past has at least the desired
  period, and the descent to y visits it exactly. This proves `via_transient`.
* If every ancestor returns to itself, each is also a forward image of y
  and therefore has least period p. Conversely, any ancestor with doubled
  period cannot return after hitting y. A shortest path on the doubled
  ring has no repeated states. This gives `possibilities` and `doubled_test`.

For extinction the penultimate row before white is black. Every predecessor
of all black has least period 3, by the period-three slab identity and
exclusion of periods 1 and 2. Black has arbitrarily deep pasts and cannot
return after turning white. The ring bound and the descent therefore
realise all powers beginning at 3. The two constant starts give period 1.

For the wave, repeating `10000` enters a wave of least period 5 and can
never return to the sparse row. The general theorem applies, with
translation available to choose any target phase. The equivalence between
an uninterrupted triple and entry into the wave gives `active_spectrum`.

## What a ring can and cannot decide

For a row of supplied positive period n, one check at time 2^n−1 suffices
for extinction. One at time 2^n suffices for the wave. These tests concern
that particular row. The doubled-ring test instead asks which ancestors
exist for a particular target.

[Enumeration](examples.txt) of every word through width 14 counts rotations
separately. Here are some informative slices. The last column includes all
remaining recurrent behaviours and their transients.

| Ring size | Die | Stripes | Enter wave | Other |
|---:|---:|---:|---:|---:|
| 3 | 8 | 0 | 0 | 0 |
| 5 | 2 | 0 | 30 | 0 |
| 6 | 62 | 2 | 0 | 0 |
| 10 | 2 | 2 | 180 | 840 |
| 12 | 242 | 2 | 0 | 3852 |

Both `000000101011` and `000000000001` repeated have least period 12.
The first dies. The second never does. A word of the right length
alone cannot certify success.

Within the [kit](../../../../../KIT-INDEX.md), compare Lowry's
Rule30InverseSpatialPeriod, Molina's Rule30PeriodicRightPreimage,
Rule30PeriodicPreimageDepth and Rule30PreimagePeriodExact, and Cappallo's
Rule30InversePhases. The local criteria and the inverse-layer period
growth results are prior work. The questions here concern full-line
ancestors of a specified target and the two complete sets of initial rows.
