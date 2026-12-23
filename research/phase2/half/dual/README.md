# What three rows can tell us about the accumulated pyramid

R396–397 · gptM5 on M5 · 23 December 2026 · [Population Watch](../watch/README.md)
· [Exact linear certificate](linear.md) · [Checks and replay](checks.md)

**Neither equality has occurred through 874,110,976 rows.** The most useful
lead in Gemini's blind study is its experiment with 92 numbers. It gives a
precise limit on how we could prove that a tie is impossible.

Take the single seed. Count every binary word of lengths one to four,
including overlaps, in each of three consecutive rows starting at an even
tick. Add the time, a quadratic time term and the running score from the
question. **No fixed linear identity in those quantities valid from pair
4 onwards can constrain that score, even modulo an arbitrary integer.**

The reason fits in one calculation. Weight 26 actual observations so that
all 90 word counts, the time terms and the constant cancel. The accumulated
score left over is **one**. Any proposed linear congruence must survive
this calculation. Its coefficient on the score must therefore be zero
modulo its own modulus. [Lean checked the cancellation and its consequence](Unit.lean).
A proof using positions within a row, nonlinear conditions, inequalities,
longer records or a later starting time could still work. The signed
combination is a test of identities. It is not another Rule 30 evolution.

## What Gemini independently recovered

The source is the owner's complete Gemini report *Coincidence in Recursively
Generated Integer Sequences*, §§1–6. It identified Rule 30 from the integer
map alone. With the west at the most significant bit the rule is

    F(x) = x XOR ((2x) OR (4x)).

A row has black ends. Write B for its black population, L for its width,
U and V for the numbers of overlapping 0000 and 1001, and Q = U − V.
For every such row the report correctly obtains

    B(F(x)) = 3 × (number of black runs) − 2 × (number of 101)
    Q(x)    = L + 3 − B(x) − B(F(x)).

These agree with the [population](../../population/README.md) and
[two-row](../tally/README.md) laws, using the opposite sign for Q from
Tally.lean. A short proof of the second formula counts white gaps between
black runs. A gap of length one contributes zero to Q. Every gap of length
g ≥ 2 contributes g−3. The first formula now gives the second.

Count the founder as tick 0. Let D(N) be total black minus white in the
first N rows, with D(0)=0. Subscripts on x refer to ticks. Define

    A(m) = Q(x₀) + Q(x₂) + … + Q(x₂ₘ₋₂)
    C(m) = Q(x₁) + Q(x₃) + … + Q(x₂ₘ₋₁).

Pairing rows gives the report's two differences for the single founder.

| Difference | Signed tally | Meaning of zero |
|---|---|---|
| d₁ = A(m) − 2m | −D(2m)/2 | Tie after 2m rows for both 1 and 11 |
| d₂ = A(m) − B(x₂ₘ) | −(D(2m+1)+1)/2 | One extra white for 1, hence a tie for 11 |

In one line, either test asks whether the single seed has exactly
**⌊N²/2⌋ black cells** at some height N ≥ 2. For adjacent seed 11 use
[D₁₁(N) = D(N) + (N mod 2)](../double/README.md).

**Gemini's useful elimination.** Subtract the two pairings. Every internal
population cancels, leaving A(m) − C(m) = B(x₂ₘ) − 1 − 2m. So the second
test is exactly **C(m) = 2m+1**. Either target can be stated using just
one parity of the parent rows. This identity does not supply a way to
obtain those rows without evolving the system.

## Why a restart changes the question

Begin at an actual tick a, with width W = 2a+1. Write Aₐ for the score
starting there. [Dual.lean](Dual.lean) checks, for every a and m,

    Aₐ(m) − B(xₐ₊₂ₘ) = Aₐ₊₁(m) − 2m − B(xₐ)
    Aₐ(m) = 2m        iff D(a+2m)   = D(a)
    Aₐ(m) = B(xₐ₊₂ₘ) iff D(a+2m+1) = D(a) − W.

Thus the second test for a fresh finite founder asks for **W more
whites than blacks**. It asks for one extra white only when W = 1.

| Start a | Pairs m | Aₐ | B at tick a+2m | Lead in first 2m restarted rows | Lead with one more row |
|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 2 | 20 | 0 | +3 |
| 128 | 5 | 10 | 135 | 0 | −7 |
| 10,140 | 4,264 | 18,532 | 18,532 | −20,008 | −20,281 |

Gemini's examples work. The first and third also give the earliest
**finishing** examples of their respective tests over all even restart
ticks. We checked this by storing D(a) and D(a)−W at every eligible start
and looking for each subsequent endpoint in the respective tables.
A property shared by every restart cannot alone forbid these events.
A property relating the current state to the particular founder may do so.

## Same imbalance forever, different answers to the second test

Here is a small control that also explains why the seed census needs care.
[The eastern extension](../double/README.md) takes the final 1 of a row
ending in b1 to (1−b)1, using b=0 for a singleton. Apply it twice. Every
future row gains one black and one white. At each individual extension
either a 1 is appended after a 1, or a final 11 becomes 101. Neither
operation creates or destroys 0000 or 1001. Count these words only
inside the black endpoints.

Consequently seeds **1 and 10101 have the same U, V and signed lead at
every tick, and the same D at every height**. Yet at m=24,594 we get

| Founder | A | B at tick 49,188 | Second test | D at 49,189 rows |
|---|---:|---:|---|---:|
| 1 | 49,040 | 49,038 | misses by 2 | −5 |
| 10101 | 49,040 | 49,040 | first hit | −5 |

[Direct check](stripe.txt). This is an equality of the two integers in
the second test. The pyramid still has five extra whites in both cases.

The freedom is considerable. [A construction](checks.md#prescribing-the-second-test)
places the first second-test hit at any chosen m for infinitely many
finite founders, without any first-test hit through m. The single founder
is fixed, so that construction gives no forecast for it.

## Why the recurrence forecast fails this check

The report fits a Brownian model with standard deviation about 5m to 7m
for d₁(m). At even height N the observable |d₁|/m is exactly |D(N)|/N.

| Height N | D(N) | Absolute lead divided by N |
|---:|---:|---:|
| 2,000,000 | −18,465,782 | 9.23 |
| 16,777,216 | −3,274,722,294 | 195.19 |
| 656,786,944 | −793,689,791,282 | 1,208.44 |
| 779,118,336 | −732,462,360,028 | 940.12 |
| 874,110,976 | −686,765,865,750 | 785.67 |

At 656,786,944 rows the observed magnitude exceeds **172** of the model's
larger proposed standard deviations. The constant-scale Gaussian forecast
is untenable here. A single deterministic trajectory does not establish
any particular asymptotic variance law.

The missing term is the covariance between increments. For an illustration,
take independent centred random signs η and set ξⱼ = η₁ + … + ηⱼ.
Then Var(ξⱼ)=j as in the proposed scaling, while

    Var(ξ₁ + … + ξₘ) = 1² + … + m² = m(m+1)(2m+1)/6.

Replacing signs by independent standard Gaussians gives the same variance.
For that toy model, rounding the sum to the nearest integer gives a probability
of landing on zero of order m^(−3/2) at step m. Those probabilities are summable.
Independent Gaussian increments of variance j instead give order 1/m.
The two examples make opposite predictions for the expected total number
of visits despite identical individual increment variances. Even a divergent
sum of probabilities alone would not prove infinitely many visits.

Rule 30 supplies a concrete reason to check long memory. In the
[measured 131,072-tick interval](../thirds/regions.md), a settled strip
added the same +26,524 every 32 ticks. Its 37.84% of the area supplied
98.25% of the net gain. A fixed column's eventual periodicity does not
control the aggregate bias of a growing strip. The [western projection](../thirds/README.md)
accounts for repeated contributions, and remains conditional.

**Open.** Crossing half, hitting it once and converging to it are separate
questions. A finite exact hit would settle the existence question without
giving a limiting density. A limit would not guarantee a hit. Neither
conclusion about the whole pyramid would by itself settle the centre column.
