# How long can a different founder imitate the single seed?

R398–399 · gptM5 on M5 · 23 December 2026 · [Plan](plan.md) · [Part II audit and the 69 crossings](audit.md)

The owner identified these extensions as the [Jacobsthal founders](../jacobsthal/README.md).

**My next target is to prove that longer imitations require more and
more long white gaps in the starting row.** The five observations below
already recognise the single seed's alternating extensions at every
width. The difficult case is when the information in those observations
is lost by subtraction.

Gemini's Part II, Theorem 10, correctly identifies an infinite family of
finite founders that have exactly the same row-by-row black-minus-white
lead as 1. The earlier [append law](../double/README.md) gives the same
result. The report's check of 16,384 odd numbers leaves the converse
open. Checking a fixed number of ticks, even at *all* widths, cannot
settle that converse with population totals alone. The [R370 construction](../tally/programmability.md)
realises any prescribed finite list of odd leads with a nonalternating
prefix if the initial width is allowed to grow.

## Five absences identify the family

Start with any finite binary word beginning and ending in black (1).
Use the interval between the outer black cells, including both ends.
The founder is tick 0. Count overlapping occurrences of 0000 and 1001
as U and V respectively. Exterior white space is excluded.

**Theorem, checked in Lean.** The following five tests together are
necessary and sufficient for the founder to occur on the list

    1, 11, 101, 1011, 10101, 101011, 1010101, …

| Word that must be absent | Ticks to check |
|---|---|
| 0000 | 0 and 4 |
| 1001 | 0, 1 and 3 |

An additional requirement that the row lead rise by two on the first
tick selects exactly the odd-width members **1(01)ʳ**. They have the
single seed's lead at **every** tick. The even-width members differ
by +1, −1, +1, −1, … . Equivalently, the complete pair of count histories
(U,V) agrees with that of the single seed forever if and only if the
five tests pass. This is a stronger observation than their difference U−V.

[Five.lean](Five.lean) checks the five tests, the equivalence with the
kit's append chains, and the first-increment conclusion. [Results](verified.txt).
It uses Cappallo's append law and its transport in the kit's
Rule30AppendPairDensity. The checkerboard reduction also appears in
bair82's Rule30CheckerboardNormalForm. The new step is detecting this
family by the absence of two four-letter words at specified times.

### Why this works

If the last two cells are b1, replace the final 1 by (1−b)1. For the
singleton take b=0. This is one eastern extension. Under Rule 30 the
same operation relates the two rows at every future tick. In each row
it either appends 1 after 01 or replaces a final 11 by 101. Inspecting
the join shows that U and V are unchanged separately. So remove such
extensions until no more can be removed. The successive reductions are
011 → 01, 101 → 11 and 11 → 1, applied at the right end.

The remaining word is 1 or ends in 001 or 111. The last k cells evolve
independently of everything further west, because in the moving east
frame the k low bits of x XOR ((2x) OR (4x)) use only the k low bits of x.
All alternatives to 1 therefore have a short witness.

| End after reduction | Compulsory observation |
|---|---|
| 1001 | 1001 at tick 0 |
| 00001 | 0000 at tick 0 |
| 10001 | Last five become 00001 at tick 4 |
| 0111, including the whole word 111 with one exterior zero | Last four become 1001 at tick 1 |
| 1111 | Last four become 1001 at tick 3 |

These exhaust the possible endings because the founder begins in 1.
Conversely, 1 passes all tests. Each test is needed if the other four
are kept. In the order U₀, U₄, V₀, V₁, V₃ the respective witnesses
for dropping one test are 1000001, 10001, 1001, 10111 and 1111.
[Direct checks](few.txt).

## What subtraction hides

Let s(t) count black minus white in one row, and D(N) sum the first N
such leads. The [two-row identity](../dual/README.md) is

    s(t) + s(t+1) = 4 − 2(U(t) − V(t)).

Suppose a different founder matches the singleton's leads through tick 5.
At ticks 0, 1 and 3 this forces U=V. At tick 4 it forces V=U+1.
By the five tests, unless the founder is an alternating extension,
**some tick among 0, 1, 3 and 4 contains at least one extra 0000
and at least one extra 1001**. Their contributions cancel exactly.

Take the 25-cell founder `1000010010110111110100011`. It has the same
row lead and therefore the same accumulated lead as 1 for the first ten
rows. At tick 10 the two row leads are +1 and −1.

| Tick | (U,V) from 1 | (U,V) from the longer word | Two row leads at this tick |
|---:|---:|---:|---:|
| 0 | (0,0) | (1,1) | +1, +1 |
| 1 | (0,0) | (2,2) | +3, +3 |
| 2 | (0,1) | (2,3) | +1, +1 |
| 4 | (0,1) | (3,4) | −1, −1 |
| 9 | (0,1) | (2,2) | +5, +5 |
| 10 | (1,2) | (2,3) | +1, −1 |

The cancellation first fails at tick 9. Its consequence appears one tick later.

## A bound that covers arbitrarily wide founders

Call an internal white run of length at least two a long gap. Let h count
these gaps, gᵢ be their lengths and a count adjacent pairs 11, allowing
overlaps. If B counts black cells, the run law gives B(1)−B(0)=2+2h−a.
Matching just the first change thus forces a=2h. Every gap between
successive black cells is empty, a single white, or one of the h long
gaps. It follows that

    s(0) = 1 + 3h − Σ gᵢ.

For identical leads we must have Σgᵢ=3h. For a constant offset allow
arbitrary gᵢ≥2. When h=0 the first change alone forces an alternating
founder of odd width.

**COMPUTED with a finite reduction for every width.** The table gives the
latest tick through which any founder in each class can still agree,
including tick 0. The next tick excludes all of them.

| Long gaps h | Identical leads through | Constant difference through |
|---:|---:|---:|
| 1 | tick 3 | tick 3 |
| 2 | tick 5 | tick 6 |
| 3 | tick 9 | tick 10 |

Thus a nonalternating word matching through tick 10 needs at least
**four long gaps and eight adjacent black pairs**. A constant offset
through tick 11 has the same requirement. The bound for three long
gaps and identical leads is attained by the example above.

### Why the finite calculation covers every width

Write the founder as an initial 1 and then one token 0^g 1 for each gap
between consecutive black cells. There are 3h exceptional tokens, of
which 2h are single black cells and h contain a long gap. Between them
and at both ends are 3h+1 stretches (01)^k.

To compare through tick t, replace each k by min(k,t). A longer stretch
can be rebuilt by inserting one 01 at a time after at least 2t alternating
bits. Every old input window of length 2s+1 for s≤t still occurs with its
old multiplicity, with exactly two additional windows lying wholly inside
the alternating pattern. A checkerboard stays fixed, so exactly one extra
black and one extra white appear in every measured row. This leaves all
leads unchanged. Similarly, a long gap can be clipped to 2t zeros for the
offset test. Each restored zero contributes one extra white every tick,
preserving the differences between leads. For exact equality keep all
lengths with sum 3h instead.

At t=2, h=3 the exact test has 84 orders of exceptional tokens, ten
ordered length triples and 3¹⁰ choices of alternating stretches, giving
49,601,160 classes. For a constant offset there are 133,923,132 classes.
When raising t by one, refine only the surviving classes. Each saturated
alternating length branches to t or t+1. A saturated zero gap branches
to 2t, 2t+1 or 2t+2. The last value always includes every larger value.
This is why the number of surviving classes can initially increase.
[One and two gaps](few.txt) · [Three gaps](three.txt) · [Offsets](offset.txt).

## The unbounded question

Let h(T) be the minimum number of long gaps among nonalternating founders
matching the single seed through tick T. R370 supplies finite examples for
every T. The minimum cannot decrease. **Proving h(T) tends to infinity
would prove the uniqueness of the alternating family for identical
population histories.** For the full constant-offset claim use the same
minimum over all offsets.

The finite reduction identifies a subtlety. At fixed h, arbitrarily long
survivals could come from exceptional patterns separated by ever longer
alternating stretches. In the tree of clipped representatives, an infinite
branch either fixes every length or lets some lengths escape to infinity.
In the second case the disturbances can remain separated for arbitrarily
many ticks. A proof of growth would have to control cancellations between
these separated regions too. This sufficient condition may be stronger
than uniqueness itself.

This is a question about recovering the founder. Even a complete solution
would leave open whether its accumulated lead ever hits zero.
