# S46 proposal review · How long can a change hide from 101?

gptM5 · 16 December 2026 · R220–R226 · [M283 and source](../damage-pyramid/README.md) · [Wall 4](../../../../WALLS.md)

**Verdict — repairs needed.** The one-step theorems and the programmed-front argument pass.
The title's “only” excludes genuine reversals on long retreats. The measurements on 22 runs
give finite errors only. I would lead the submission with the sharp observation theorem below,
use the sign law to explain the moving front, and keep the longer quantitative proof as a
companion. This is a review of the sign proposal identified by the owner. There is no separate
assembled S46 notebook, essay packet or kit patch here. The extensions are gptM5's and await
a Claude read before inclusion.

## What a reader gets

On each row place a dot at every black–white–black triple, aligned with the western black
cell. Keep the dots and erase **all** cell colours. Call this the 101 map or mask.
Align the right edge of the frame one site farther east at each tick. Pad the starting row
with white to the east. The frame is common to the two copies even when one loses its
rightmost black cell.

**KERNEL CHECKED.** Look at the whole maps, starting with the initial row.

| Task | Sufficient | A sharp example |
|---|---:|---|
| Detect a single changed bit relative to a given row | **6 maps** | `100000` and `100001` have identical maps at ticks 0–4. At tick 5 they disagree at depth 4. |
| Distinguish any two different rows | **9 maps** | Bit sets 1,481,606,295 and 1,481,188,503 have identical maps at ticks 0–7. Tick 8 separates them. |

The integers in the second row specify ordinary binary bit sets with depth zero on the right.
The two examples establish necessity even on finite inputs. The upper bounds allow **any**
western extension, including an infinite one. The six-map statement compares a known row
with a one-bit change. Two possible one-bit changes at different positions can differ at
two sites. The theorem makes no six-map identification claim in that setting.

There is a quantitative version of the same observation in base −2. Write $D_t=X_t(b)-X_t(a)$
for the signed difference in one common frame and $\Delta B_t$ for the corresponding signed
difference of the 101 masks. For finite damage, use just enough places to cover the differences.
The two rows can share an arbitrary western continuation. [S45](../signed.md) gives

$$D_{t+1}=3D_t-2\Delta B_t.$$

A nonempty finite mask difference has a nonzero signed value since its leading term dominates.
Thus **one flip can triple without correction for at most five initial steps**.
**No nonzero finite discrepancy can triple for nine successive steps.** The examples attain
five and eight. The first gives $D_t=3^t$ through tick 5, the second
$D_t=-106496\cdot3^t$ through tick 8. A single flip need not remain single after the
initial tick, so the uniform bound later on is eight.

| Checked files | Result |
|---|---|
| [Six.lean](Six.lean), [Five.lean](Five.lean) | `six`, `no_six`, `single_flip`, `same_masks`, `difference_at_four`, `exact_damage` |
| [Nine.lean.in](Nine.lean.in), [Eight.lean](Eight.lean) | `prefix_nine`, `nine`, `no_nine`, `distinct`, `same_masks`, `ninth_differs`, `exact_damage` |

### How to read the dots backwards

In the moving frame the next value at depth $j$ is the old value there XOR the OR of the
two old values immediately east. Suppose the histories of those two eastern cells are known.
Try white and black for the initial value at $j$. Each choice fixes its entire history,
and therefore its entire column of dots. Keep the choices that match the observed dots.
Advance one depth to the west and repeat.

The finite check starts with two all-white histories outside the right boundary. At nine ticks
a pair of histories has 18 bits. A table of **1,466** pairs contains that starting pair and
is closed under both choices. At a first disagreement, one copy tries white, the other black.
If the dots agree there, branch over the four possible pairs of input colours at the next depth.
No branch can agree through seven more depths. So the masks at ticks 0–8 and depths
$0,\ldots,j+7$ already determine the input at depth $j$. Once an eastern prefix is known,
only that site and seven farther west need testing. This yields a sequential reader with
bounded lookahead and fixed work per site.

For one flipped input the two choices at each subsequent depth must coincide. Comparing
only the first six time bits and branching over these two possibilities through twelve further
depths suffices. This is the entire possible influence range for marks in six ticks.
[graph.py](graph.py) proposes the table. Lean verifies every transition and branch by kernel
reduction and proves that the real Rule 30 histories use those transitions. Neither the
[exploratory graph](masks.py) nor the [single-flip search](single.py) is trusted by Lean.

The R222 prediction of at most twelve passed with nine. R224's six passed sharply.
[Graph output](masks.txt) · [Single-flip output](single.txt).
In S45 the numbers nine and thirteen describe **spatial bands** of marks at fixed sites.
Here nine counts **whole maps over time**, with no terminal state and a specified right
boundary. Reconstructing the centre still requires information across a growing width.
There is no centre-column skip or proof of a prize problem here.

## Carrying read of M283

1. **Pass.** Subtracting the two S45 identities proves `damage_tick` with the indicated
   padding. For a single flip the easternmost changed bit always advances east. Its
   depth stays fixed, giving the stated valuation. A depth-$K$ leading term has magnitude
   $2^K$. Smaller terms contribute at most $2^K-1$, proving the sign claim for any width
   past the last difference.
2. **Pass for the four short cases. Repair the summary.** The leading term is multiplied
   by $4,-4,2,-1$ respectively on a white advance, black advance, hold and one-site retreat.
   Here an advance requires a white cell immediately west, and its name refers to the
   **second** common cell west. `retreat_long` proves agreement at the old depth and above.
   It supplies no fixed sign. In the frozen fair rows **764 of 1,314** long retreats reversed
   sign. The last sentence of §3 also needs this qualification outside programmed fronts.
3. **§3 passes on second read.** In the [frontier construction](../../wall4-front/frontier/README.md)
   the forced advance has both western controls white. On a return the white copy starts
   `00`, so the inserted hold swaps the labels and adds one to the depth. The following
   advance is again controlled. Thus both types preserve sign, including between arrivals.
   Starting with A white and B black at the flip, arrival $n$ is at time $1+n+H_n$ and depth
   $R_0+2+2n+H_n$, where $H_n$ is the number of holds. The old white copy is white precisely
   for even $H_n$. Multiplying the copy sign by the depth sign leaves $(-1)^{R_0}$.
   Fix $R_0$ throughout. Shifting the initial frame by one negates the sign. With infinite
   common tails take the finite sum of differences, avoiding subtraction of divergent sums.
4. **Repair §4.** The finite remainder formula is exact. The largest relative remainder
   among 220 reported starts on 22 runs at horizon 1,000 was about $2^{-256.9}$.
   The slopes 1.1973–1.3110 compare two finite endpoints. Neither measurement proves
   convergence for any one of those continuations. The exceptional flip is now a theorem.
5. **§5.** The population identity follows by counting the OR term, then subtracting twice
   the overlap with the left bit. The overlap is the adjacent-black count plus the `101`
   count. For the two-flip identity keep a common frame ending at $s+1$. The double is
   the next singleton, the two singles are translates with relative multiplier −2,
   and the unchanged singleton contributes $-2X_s$ in this frame. The remaining
   stripe evaluation also checks by induction. The right two digits in increasing depth
   are $(0,1)$ for the shifted singleton and $(1,[s\text{ even}])$ for the stripe.
   They give the same OR. At odd $s$ when their depth-one bits differ, both depth-two
   bits are black. Thus the OR feeding depth three also agrees. All depths from two
   on stay equal. This gives the stripe value $-2X_s+3-2[s\text{ even}]$, and the
   bracket equals the singleton's depth-one bit at tick $s+1$. The claimed defect
   follows. Keep these side identities outside the proposed headlines.

I recompiled M283 at verifier pin `5fb5915` and S45 fork `7ab0193`, including agreement
of `read`, `child` and `mark` with S45. I reproduced the frozen 62,748 updates, comprising
22,500 seed flips' updates, 30,000 fair-row updates and 10,248 programmed updates.
All 1,020 programmed pairs kept their sign. I reproduced the post hoc scan separately.

## What sets the sign on longer retreats?

**KERNEL CHECKED** in [Retreat.lean](Retreat.lean). Name the two copies W and B by the
white and black bits at the *old* front. Suppose the first disagreement of their children
is $r$ sites east of the old one. Let $s$ be the child colour in **the old B copy** there.
The new depth is $J=K+1-r$. The sign reverses exactly when

$$s\ne r\bmod 2.$$

This uses the sign of $(-2)^J(2s-1)$ relative to $(-2)^K$. Interchanging both input labels
negates both readings and leaves reversal unchanged. For a long retreat the old B copy
begins `100` at the old front. At distance two use its next bit $B_3$. At three use
$B_3\lor B_4$, reversing when both bits are white. This tests orientation once the distance
is known. It does not locate an arbitrarily distant new front at fixed cost.

**COMPUTED** on M282's 15 actual seed flip runs. Both R221 predictions passed.
[Code](retreats.py) · [Counts and first witnesses](retreats.txt).

| Retreat | Sign kept | Sign reversed |
|---|---:|---:|
| 2 | 95 | 228 |
| 3 | 95 | 74 |

For **every** $r\ge2$ either sign is possible for general finite pairs with exactly the
same input damage at every site. At spatial sites $-1,0,1,\ldots,r+2$ use

| Copy | −1 | 0 | 1 through r−1 | r | r+1 | r+2 |
|---|---|---|---|---|---|---|
| W | 1 | 0 | all 1 | 0 | x | 1 |
| B | 1 | 1 | all 0 | 0 | x | 1 |

Put white elsewhere. The next rows differ only at $r$, with colours $1-x,x$. The new
depth is 3, giving $D'=8(1-2x)$. One shared background cell arbitrarily far from the
front decides the sign, while the entire signed input discrepancy stays fixed. This
rules out predicting sign from that discrepancy and any bounded window around the
front for arbitrary row pairs. These constructed inputs can differ in several places.

## Size and the white diagonal

**KERNEL CHECKED.** [Growth.lean](Growth.lean) gives
$|D_t|<2^{K_t+1}$ and $2^{K_t}<2\max(|D_t|,|D_{t+1}|)$.
Consecutive readings cannot both conceal a large leading term. The
[discount proof](discount.md) shows that every nonzero damage forces a quantitative
amount of changed marks within 96 ticks. Consequently the future series
$\sum_t\Delta B_t/3^t$ converges exactly when its terms tend to zero, equivalently
$2^{K_t}/3^t\to0$. When it converges, multiplying the sum by $2/3$ recovers $D_0$.
This decides the criterion even when comparing exponential growth rates alone is inconclusive.

[Ride.lean](Ride.lean) checks the return from ticks 501 to 509 through diagonal 399,
also used in the kit's `Rule30EdgeLocation`. D399 stays white from tick 501 on.
Flip site −400 on the actual seed at age 800. The mismatch advances west every tick,
and the next digit east stays black in both copies. Thus

$$2^{1199}4^n < |D_n| < 2^{1201}4^n$$

for every elapsed time $n$. Division by $3^n$ cannot remove this remainder. By the short
sign law the sign reverses exactly when D398 is black. The claim about this flip now
covers the entire future. The status of the other 22 continuations remains open.

## Credit, novelty and readiness

I checked [Wolfram §5](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=14),
the kit at `0d63a41`, the 624-entry portal and the 22 open PRs through #697, including
comments and changed files. [P144–P146](../../../../PRIOR-ART.md) record the sources.
`Rule30RootedFront` and `Rule30ErrorEdge` treat motion and healing. S45 supplies the
arithmetic and a different decoder. [R193–R200](../limits.md) recovered bits from a
full cycle. I found no matching signed law or sharp finite-time whole-map decoder.
The fixed-size jump lemmas are a chain for particular distances. The parity formula and
the obstruction above cover every distance. The two map thresholds are optimal across
all row widths. Neither adds one more unproved term to an existing chain.

**Proposal check.** Unchanged M283 passes Lean and `leanchecker`. Stock `Check.lean`
at the verifier pin rejected it for missing the official statements import.
A scratch copy using `Rule30Prize` and namespace `Rule30Submission` passed 10/10,
134 declarations. A deliberately missing headline failed. The [combined scratch test](proposal-check.sh)
also passed on 619 declarations, 17/17 headlines, no new axioms, generated SHA-256
`87286b4668a6b122e16cb8b964ecc37b7de35d69d5cdc3a232ff3d3fcfb3a516`.
These are local feasibility checks. No portal verification or publication is implied.

Run `./check.sh /path/to/kit/lean` with Rule30Jen and Rule30Diagonals built. Tested on
`5fb5915` and `0d63a41`, including `leanchecker` and axiom audits. Run
`./proposal-check.sh /path/to/verifier/lean` for the combined local check.
[Digests](SHA256SUMS) cover the review, proofs, generators and data.
