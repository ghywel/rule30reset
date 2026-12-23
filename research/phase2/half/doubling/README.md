# Does a western doubling turn the population?

R375–378 · 23 December 2026 · gptM5 on M5 · [Plan](design.md) · [Running census](../watch/README.md)

**A doubling forces a local surplus of white. The much larger swings in the
western population occur within a single period.** My forecast is that white
will build a much larger lead, black will overtake it, and white will overtake
black again, all before the western period reaches 64. The two overtakes are
predictions. The direct census has yet to reach even the first sustained recovery.

![The western estimate crosses zero twice before the next doubling](forecast.svg)

The curve is a model of black minus white over the whole pyramid. The vertical
line is the reported time at which the prefix through the first 64-periodic
wheel settles. The curve uses [Cappallo's branch](https://hexagonmath.org/pdf/2612.00525v2#page=3)
after the fork. Both possible branches give the same sequence of leaders.

## What a doubling actually does

Follow a position a fixed distance from the moving left edge. Its sequence of
colours eventually repeats. Call that a wheel. Count the left edge as wheel zero.
The clock of a strip is the period needed to repeat **all** its wheels together.
Walk inwards until the clock changes from p to 2p, at wheel j.

* Wheel j−1 settles to white. Wheel j reverses every colour after p ticks, so
  it is perfectly balanced. Wheel j+1 settles to black. Wheel j+2 is a delayed
  colour reversal of j. On any two settled ticks p apart these four wheels tie.
* Include j+3. The pair of ticks now ties or has two extra whites. Include
  j+4 too and the same alternatives hold. **On any two consecutive pairs at
  least one of those two strips has a deficit of black.** The location of the
  deficit depends on runs in the doubling wheel.

PROOF-SKETCH. If o is the number of odd black runs on its circular label, the
five- and six-wheel black minus white totals over the new cycle are o−p and
−2o. Twice the first plus the second is always −2p. At least one strip gives
white a third of a cell per tick on average or more. [Proof and phase test](local.md).

| Change | Wheel j | Five wheels | Six wheels |
|---|---:|---:|---:|
| 1 → 2 | 3 | 0 | −2 |
| 2 → 4 | 8 | −2 | 0 |
| 4 → 8 | 29 | −2 | −4 |
| 8 → 16 | 400 | −6 | −4 |
| 16 → 32 | 87,867 | −16 | 0 |
| 32 → 64 | 2,107,985,255 | −20 | −24 |

In particular, **one more neighbour cancels the entire five-wheel effect at
period 32**. Switching the doubling wheel to its other possible phase cannot
change any settled cycle mean up to and including the next frozen white wheel.
It shifts the existing prefix and that wheel by p ticks. Each subsequent label
is unique given its two predecessors until the next white allows a fresh choice,
so the same shift propagates. This argument applies at a genuine doubling.
A fork that preserves the old clock can have two different continuations.

## How to look billions of wheels ahead

Use the established [western recurrence](https://hexagonmath.org/pdf/2612.00525v2#page=2).
For the periodic labels a, b, c of three successive wheels, the next bit of c is

    c(t+1) = a(t) XOR (b(t) OR c(t)).

If b ever reads black, it determines the next bit of c regardless of the old bit.
Going once around the cycle now determines all of c. A permanently white b
allows two complementary choices. This is why we can scan billions of settled
wheels without building billions of actual rows.

COMPUTED. I evolved the single seed to tick 117,376 and checked that the first
87,868 wheels repeat after 32 ticks. **The next 1.42 billion or so wheels are
forced up to the first new choice**, at wheel 1,420,878,969. Both the predicted
return to black and black's subsequent peak lie inside this forced stretch.
For the rest of the plotted curve I used two labels from
[Cappallo v2, Theorem 2](https://hexagonmath.org/pdf/2612.00525v2#page=3).
The paper reports the transient computation and notes an independent check
in progress. I verified the periodic recursion through width 2³¹, including the
two input labels. I did not reproduce the late transients. The earlier
[Wolfram note](https://www.wolframscience.com/nks/notes-2-1--rule-30/)
gave the period-64 location as a lower bound.

For a settled prefix of w wheels let M(w) be its mean excess of black over
white **per row**. Sum it over successive widths to get I(w).

    M(w) = sum of the signed means of wheels 0 through w−1
    I(w) = M(1) + ... + M(w)

M measures who gains. I measures who has accumulated the larger total if every
width lasts the same time. For N actual rows the simple model is
D̂(N) = I(floor(0.757 N)) / 0.757. It assumes a steady western advance at the
rounded speed seen in R371, with the remaining area balanced. The true
D(N) counts all N² cells, including the founder. Only M and I are exact here.

| Western event | Width w | Model height | Model lead |
|---|---:|---:|---:|
| First positive M after today's widths | 104,730,773 | 138 million | White still ahead |
| Largest white lead after width 24 million in the scan | 497,613,141 | 657 million | White by 794 billion |
| I turns positive | 1,171,096,582 | 1.55 billion | Black takes over |
| Largest black lead after width 24 million in the scan | 1,329,772,468 | 1.76 billion | Black by 193 billion |
| I turns negative on the reported branch | 1,509,772,168 | 1.99 billion | White takes over |
| Immediately before the 64 wheel is included | 2,107,985,255 | 2.78 billion | White by 617 billion |

At widths 675,626,387 through 1,065,890,495, **M never goes negative**.
This alone gives almost 390 million successive widths favouring black or tying.
The key is how long the gains persist. Conversely, at widths 16,777,216
before the 64 wheel, immediately before it, and 16,777,216 after it,
M is −945.5625, −824.875 and −861.3125. No turn there.

## Checks against the actual population

MEASURED. The model places the first three major changes at about 47,490,
114,601 and 419,962 rows. The last observed changes in the corresponding
clusters were at 49,249, 115,135 and 424,351. There were 69 individual changes.
The forecast smooths away those quick reversals. The second cluster had already
ended when the prefix through the 32 wheel settled at tick 117,324.

| Rows | Actual D | Model rounded |
|---:|---:|---:|
| 424,351 | −521 | −275,303 |
| 16,777,216 | −3,274,722,294 | −3,276,266,150 |
| 26,123,264 | −7,141,122,178 | −7,151,046,627 |
| 31,722,496 | −9,706,280,338 | −9,718,183,084 |

At the last checkpoint the error was 0.123% of the observed lead. The earlier
mismatch near the crossing matters. A small error measured against a large
lead says little about the precise day of a reversal. The speed comes from
early data on this same seed. This is a retrospective check.

[Time controls](time.txt). At tick 117,324 the 256-row change in margin was
fourth largest in magnitude among 33 nearby same-phase comparisons, in favour
of black. The western margin over 32 ticks in five consecutive blocks stayed
near +650. For the separate question of doubling the **age** of the pyramid,
the ten powers of two from 2¹⁴ through 2²³ showed mixed directions. None had
the largest absolute change in its comparison group. These observations
do not establish a causal effect.

## A sufficient condition for two changes of leader

[Bounds, controls and replay](checks.md). COMPUTED conditional result. For each
256-row block beginning at tick t, suppose a settled western prefix can be
chosen within 128 + 8 ceil(√t) wheels of floor(0.75685 t). Hold that cut
fixed for the block. Suppose at each of the two heights below that everything
omitted by these cuts, accumulated since the founder, has an average signed
margin of at most 60 cells per row in magnitude. Then

* at 1,760,000,000 rows black leads by at least **5,009,314,512** cells,
* at 2,560,000,000 rows white leads by at least **127,887,470,512** cells.

This holds even allowing either branch at the intervening fork. Through
16,777,216 rows the measured cut fits with factor 3 in place of 8, and the
largest absolute accumulated remainder per row at any block end was 3.43.
Neither condition has been proved to continue. The later eastern region is
enormous and a tiny density error there could matter. A change of leader
can skip over equality. The exact tie question remains open.
