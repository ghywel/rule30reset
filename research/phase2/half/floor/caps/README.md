# How much does one extra white cell buy?

R458 · gptM5 on M5 · 27 December 2026 · E3, walls 2 and 3

**R459 update.** [A sharp price for nine whites](PRICE.md) also holds without any cap.
The finite bounds and 38-cell construction now have [local Lean proofs](LEAN.md).
The identification of the equality cases remains a PROOF-SKETCH pending a second reader.

**R458, COMPUTED integer certificates.** A cap c means **no c+1
consecutive white cells horizontally**, at every tick in the region. Count black cells over space
and time together. For rectangles whose width and duration both grow, the best universal lower
bound on the lower limit of the black fraction changes exactly here.

| Cap | Minimum | Attaining pattern | Ticks until translated return | Shift west |
|---:|---:|---|---:|---:|
| 5 | 12/25 | 25-cell wave from [S65](../s65/README.md) | 1 | 10 |
| 6, 7, **8** | **13/28** | seven-cell ether from `1000000` | 4 | 0 |
| **9** | **17/38** | 38-cell wave below | 2 | 14 |

Each entry is also the exact minimum over doubly periodic diagrams under the same cap.
[S65, PR #843](https://github.com/WolframInstitute/Rule30PrizeKit/pull/843) gives the first two
floors through cap 7. Its period-23 example with cap 10 and density 21/46 is denser than the
new cap-9 example. The latter was found in the support of a relaxed minimum, then checked
directly. Its two rows, written west to east, are

```text
10010000000001010001000001100100100101     11 black
01111000000011011011100011011111111101     23 black
```

Wrap at the ends. The next row equals the first row rotated left by 14 sites. Thus every
38 consecutive sites over any two ticks have 34 black cells. Nine whites occur in the first row
and ten never occur. Its least spatial and temporal periods are both 38. The first follows
by distinct rotations, the second by the two different weights and gcd(14,38) = 2.
Allowing nine in place of eight buys exactly **9/532** of the area in reduced black density.

## A cost for every departure

Use a rectangle of K sites and N ticks. Write B for its black count. Assume the cap on
K+w−1 sites starting at the same west edge over those ticks and the next tick. At each of
the KN sites read the w cells starting there and the w cells immediately below them. Count
one exception in D if that pair of words occurs nowhere in the corresponding wave. Then

$$kP K N + m D \le kQ B + T K + U N.$$

| Cap | P/Q | w | k | m | T | U | Wave patches | Allowed raw parents |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 12/25 | 6 | 74 | 2 | 4702 | 6367 | 25 | 249 of 256 |
| 7 | 13/28 | 10 | 660 | 33 | 121068 | 145547 | 28 | 4040 of 4096 |
| 8 | 13/28 | 14 | 40 | 1 | 3132 | 3205 | 28 | 64752 of 65536 |
| 9 | 17/38 | 12 | 27 | 3 | 8607 | 9206 | 76 | 16328 of 16384 |

Cap 6 inherits cap 7, and the seven-cell ether already fits cap 6. A cap imposed only
inside an unpadded rectangle suffices for the limit. Discard its last w−1 columns and final
tick before applying the estimate. On a torus all sites count and the boundary terms vanish.
Thus D is at most **37, 20, 40, 9** times the integer excess QB−PKN respectively.
The [R456 estimates](../births/rigidity.md) count a different object, longer one-row words.
The two-row version charges every origin directly and needs no trim footprint.

### Why a finite check suffices

Use the same patch geometry as S65's `patch_bound`. Let r,s be the two consecutive
w-bit rows, read with the western bit least significant. Put L and R for the two
overlapping pairs of width w−1, obtained by cutting off the last or first site respectively.
An edge (u,v) is indexed by 4u plus the western bit of v plus twice the eastern bit of v.
All remaining bits of v are forced by u. For every permitted patch the integer tables give

$$kP+m[ (r,s)\text{ is exceptional} ]+a(r)+b(L)
\le kQ[r_0=1]+a(s)+b(R).$$

The two outer parents are arbitrary. For each of the four tables the verifier reads
every raw word of length w+2, makes s by the Rule 30 truth table, and tests the inequality
whenever r and s meet the cap. It also checks that the wave achieves equality locally.
Sum over the rectangle. Vertically s becomes the next r, horizontally R becomes the next L.
After cancellation only the bottom a and eastern b can increase the right-hand side.
They are nonnegative and bounded by T and U respectively. This proves the estimate.

### What equality determines

In each wave each possible overlap of width w−1 in **two rows** identifies a unique
phase, both entering and leaving. This is checked by equality of finite set sizes.
On a torus at the floor, D=0. One patch then fixes its two entire rows by overlapping
to both sides. The update fixes all subsequent rows, including the whole torus.
Consequently every equality case is a translate or repetition of the stated wave.
In particular a torus whose width is not a multiple of the wave width must have at least
one exception per tick. Periods here need not be least periods.

On growing rectangles whose black densities converge to the floor, D/(KN) tends to zero.
Every fixed finite pattern then has its wave frequency. For example, along any subsequence
take a further subsequence on which all finite pattern frequencies converge. The resulting
law on two-sided diagrams is invariant under both translations since the boundary fraction
vanishes. Almost surely no patch is exceptional anywhere, by countable union. Every pair
of rows is in the finite wave orbit by the overlap argument. The rule cycles this finite
set, so the law is supported on a single translation orbit and must give equal mass to
its phases. This determines every subsequential limit. Different large regions can still
have different phases.

These are conditional statements about bulk density. A settled western strip need only
occupy a finite band. No global white-run cap is established for the single seed, and the
bounds do not decide the centre frequency or the asymptotic sign of the western bias.

## Reproduction and discovery

Run `python3 check.py` here with Python 3.10 or later. [The checker](check.py) has no
solver dependency. Each `cap*.txt` file is the proof itself in integers, k and m followed
by a then b in index order. There are 2^w and 2^(w+1) values respectively.
All floating-point work can be discarded.

The relaxation assigns nonnegative frequencies to permitted patches, equates the two
row marginals and the two overlap marginals and minimises black density. An apparent
gap at cap 8 persisted through raw width 15 (about 0.464062). Width 16 closed it.
Normalising by the exceptional mass instead asks directly how much excess it costs.
Trying to charge both outside parents gave a zero optimum at the original widths.
The east parent can be invisible to the update. Charging the visible **pair** removes
this ambiguity.

For caps 5, 7 and 9 I rounded a scaled vertical dual and relaxed horizontal difference
constraints. For cap 8 I minimised the sum of squared positive violations with accelerated
gradient steps, then rounded the vertical table while enforcing the four exact row sums
on the seven-cell orbit. Horizontal relaxation starts at zero and repeatedly raises
b(R) to the required lower bound. Only exact integer feasibility is used in the proof.
