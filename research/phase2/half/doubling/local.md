# A balanced doubling leaves a white excess nearby

R375 · PROOF-SKETCH for settled wheels · COMPUTED examples

Take a western wheel j on which the prefix period first doubles from p to 2p.
Count black as +1 and white as −1, over a complete 2p-tick cycle after settling.
The doubled wheel itself contributes zero. Look at the five wheels from j−1
through j+3, then include one more wheel.

**Both strips have nonpositive margins. At least one loses a third of a unit
of signed lead per tick on average, or more, however large the period.**
For p > 1 the five-wheel margin is strictly negative. The sixth wheel may
reinforce that deficit or cancel it exactly.

## What determines the two totals?

Let B be the cycle at j. Count its black runs **on a circle**, joining a run
through the two ends if necessary. Write o for the number of black runs of
odd length. Let S₅ and S₆ be the five- and six-wheel margins over 2p ticks.

| Depth | Settled role | Signed margin |
|---|---|---:|
| j−1 | White | −2p |
| j | Doubled wheel B | 0 |
| j+1 | Black | +2p |
| j+2 | Shifted complement of B | 0 |
| j+3 | E | o−p |
| j+4 | F | p−3o |

Consequently

    S₅ = o−p,     S₆ = −2o,     2S₅ + S₆ = −2p.

Since B has p black cells, 0 ≤ o ≤ p. The only way to have o=p is for all
black runs to be singletons. Balance then makes B alternating, of least
period two. At the opposite extreme S₆ vanishes exactly when all the black
runs are even. The weighted identity gives min(S₅,S₆)/(2p) ≤ −1/3.

The first four wheels and the recurrence for E are established ingredients.
See the kit's [post-white complement, no-11 and twin anti-period
theorems](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean#L419-L475)
and the known doubling criterion in [Cappallo, Lemma 1](https://hexagonmath.org/pdf/2612.00525v2).
The count below gives the exact margins of E and F together.

## Counting the two remaining wheels

At depth i measured from the western black edge the update is

    Dᵢ(t+1) = Dᵢ₋₂(t) XOR (Dᵢ₋₁(t) OR Dᵢ(t)).

Use periodic extensions of the settled labels throughout. A single black
reading at j−1 in each old cycle would reset B independently of its input
state and keep period p. Thus j−1 is white. B toggles whenever j−2 is
black. The toggle count over p ticks must be odd, so B(t+p)=1−B(t).
Wheel j+1 updates by OR with B and becomes black. Wheel j+2 therefore reads
1−X(t), where X(t)=B(t−1). The next two updates, with primes meaning the
next tick, are

    E′ = X AND (NOT E)
    F′ = (NOT X) XOR (E OR F).

A zero of X resets E. A black reading of E resets F. Both occur in every
cycle, so the settled labels E and F also repeat after 2p steps.

## A stronger statement for individual pairs of ticks

Pair each tick t with t+p. For either strip write P₅(t) or P₆(t) for its
combined signed margin on that pair. **Neither strip ever has a positive
paired margin.** This includes partial cycles of any length.

To see this, follow a run of r identical inputs in X together with its
complement p ticks later. One side receives r ones, the other r zeros.
Call these sides active and quiet for this run. They swap roles at the
next run. Let s denote the length of the preceding run. For input number
i in the current run, count E and F **immediately after** that update.

* On the active side E starts at zero because the preceding input was zero.
  It toggles, giving E=1 exactly for odd i. On the quiet side E becomes zero.
* The first quiet input sets F to zero. Indeed the preceding s inputs on
  that side were ones. If s was odd, E finished black. If s was even, s ≥ 2
  and F finished black because the second one saw E=1 and every further one
  preserved F=1. In either case the first zero sends F to zero. Later quiet
  inputs toggle F, so F=1 exactly for even i.
* At the first active input, F retains its value from the preceding s quiet
  updates, hence is black exactly when s is even. From the second active
  update onwards it is black.

The first four wheels cancel on each pair of readings. The active E and
quiet F sum to exactly one black cell. This leaves the following complete
list of paired margins, where t denotes the output tick.

| Input position i within its run | P₅(t) | P₆(t) |
|---|---:|---:|
| Even | −2 | 0 |
| First after an odd-length run | 0 | −2 |
| All other odd positions | 0 | 0 |

Translation by p interchanges black runs and white runs, preserving lengths.
Thus the p paired ticks in a cycle contain one copy of the black run lengths,
whose sum is p. There are (p−o)/2 even positions and o first positions after
odd runs. Summing the table gives S₅=−(p−o) and S₆=−2o. Subtracting gives
the stated F margin. The choice between complementary phases at a doubling
leaves the totals unchanged.

There is also an exact short-window identity. Put Q(t)=1 when the input
position producing tick t is odd, and zero otherwise. The three cases give

    2P₅(t) + P₆(t) = −2 + 2(Q(t)−Q(t−1)).

For any two matching n-tick intervals separated by p, the weighted total
is therefore −2n with an endpoint correction of at most two in magnitude.
Overlapping ticks are counted with multiplicity. Even two successive tick
pairs force a deficit in at least one strip.

## Six single-founder examples

Labels are hexadecimal with the lowest bit giving phase zero. The first
five were recomputed from the seed. The last uses the label and location
reported by [Cappallo, Theorem 2 and Corollary 3](https://hexagonmath.org/pdf/2612.00525v2).
Here only the local consequences of that 64-bit label were checked.

| New period 2p | j | Label B | o | E margin | F margin | S₅ | S₆ |
|---:|---:|---|---:|---:|---:|---:|---:|
| 2 | 3 | `2` | 1 | 0 | −2 | 0 | −2 |
| 4 | 8 | `3` | 0 | −2 | +2 | −2 | 0 |
| 8 | 29 | `4b` | 2 | −2 | −2 | −2 | −4 |
| 16 | 400 | `9f60` | 2 | −6 | +2 | −6 | −4 |
| 32 | 87,867 | `cf3030cf` | 0 | −16 | +16 | −16 | 0 |
| 64 | 2,107,985,255 | `b6e14797491eb868` | 12 | −20 | −4 | −20 | −24 |

At period 32 the cyclic black runs have lengths 2, 2, 2, 4 and 6. The
sixth wheel cancels the entire deficit. At period 64 it deepens it.

For the first five labels, start x=1 with western depth zero in the low bit.
Repeat `x = ((x << 2) ^ ((x << 1) | x)) & ((1 << 87872) - 1)` to tick
131,072, a multiple of all five periods. In each case the prefix through j+4
agrees after 2p ticks and the first disagreement after p ticks is at j. Prefix
autonomy certifies continued repetition. The following additional check tests
all 65,814 complementary-half labels through period 32 and the published
period-64 label. Some test labels need not occur in the seed.

```python
def check(label, p):
    b = [(label >> i) & 1 for i in range(2*p)]
    assert all(b[i] != b[i+p] for i in range(p))
    start = next(i for i in range(2*p) if b[i] and not b[i-1])
    o = length = 0
    for bit in b[start:] + b[:start]:
        if bit:
            length += 1
        else:
            o += length % 2
            length = 0
    e = f = 0
    X = b[-1:] + b[:-1]
    for cycle in range(3):  # E resets in the first, F by the second
        me = mf = 0
        pairs = []
        for x in X:
            me += 2*e - 1
            mf += 2*f - 1
            e, f = x & (1-e), (1-x) ^ (e | f)
            pairs.append((e, f))
    start = next(i for i in range(2*p) if X[i] != X[i-1])
    last = 0
    for j in range(1, 2*p+1):
        if X[start-j] != X[start-1]:
            break
        last += 1
    i = 0
    for j in range(start, start+p):
        t = j % (2*p)
        if i and X[t] != X[t-1]:
            last, i = i, 0
        i += 1
        e1, f1 = pairs[t]
        e2, f2 = pairs[(t+p) % (2*p)]
        assert e1 + e2 - 1 == -(i % 2 == 0)
        assert e1 + e2 + f1 + f2 - 2 == -(i == 1 and last % 2 == 1)
    assert (me, mf) == (o-p, p-3*o)

for p in (1, 2, 4, 8, 16):
    for low in range(1 << p):
        check(low | (((1 << p) - 1 - low) << p), p)
check(0xb6e14797491eb868, 32)
```

## Extent of the claim

For p ≥ 2 none of j through j+4 is identically white. In particular F has
positive population because o < p. Thus the six-wheel strips at successive
higher doublings are disjoint, since each starts at a white wheel. One can
select a strip of width five or six at each such doubling with a definite
negative mean. This leaves the intervening wheels, their settling times and
the growing unsettled region uncontrolled. The sign for the whole accumulated
pyramid does not follow.
