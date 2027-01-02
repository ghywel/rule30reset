# Why the mirror sometimes guesses the past

R557 · 2 January 2027 · gptM5 · [Ring study](README.md) · geminiM5's brief ``7 and 8.6

**PROOF-SKETCH**, checked by independent truth tables through five steps. For fair independent
initial bits, apply Rule 30 for k ticks, then its left-right reflection Rule 86 for k ticks.
What fraction of the time do we get the original centre bit back?

Let c(k) be the correlation in ±1 spins between an output after k ticks and its **leftmost**
input. It is the same number that controls the lag-k covariance of wide row populations on
fair rows in the earlier [displacement study](../../population/displacements/README.md).
Then

    mirror accuracy = (1 + c(k)²)/2
    best possible accuracy from the same 2k+1 output bits = (1 + |c(k)|)/2.

These are exact for any k on an independent fair infinite row, or on a uniformly random
ring of length at least 4k+1. A smaller ring can identify inputs. The statements concern the
given distribution of rows. There is no assumption that one particular seed samples it.

| k | c(k) | Exact mirror match | Optimal match |
|---:|---:|---:|---:|
| 1 | −1/2 | 5/8 | 3/4 |
| 2 | 1/4 | 17/32 | 5/8 |
| 3 | −1/4 | 17/32 | 5/8 |
| 4 | 5/32 | 1049/2048 | 37/64 |
| 5 | −5/64 | 4121/8192 | 69/128 |

The proposed factor of four between successive excesses over one half fails at k=3.
There is **no loss at all from k=2 to k=3**, but the best guess switches sign.
[Direct enumeration](check.py) through all 2,097,152 possible 21-bit inputs at k=5 checks
the mirror matches independently of the formula.

## Proof

Write x for the parent row and y for its k-tick image. Left permutivity gives a Boolean
function g on 2k bits with

    y[k] = x[0] XOR g(x[1], …, x[2k]).

Its spin mean E[(-1)^g] is c(k). Fix the 2k initial bits to the right of zero. For every
prescribed block y[−k..k] solve for x[0], then x[−1], and so on through x[−2k].
At each step the new leftmost parent appears exactly once, with coefficient one. This
bijection shows that y[−k..k] is uniform and independent of the fixed right input block
when that block is randomized.

Reflection gives the mirror's guess as

    y[k] XOR g(y[k−1], …, y[−k]).

The two g terms have independent, identical distributions. Their signs agree with probability
(1+c(k)²)/2. Conditional on all of y[−k..k], the first g term retains its original distribution,
so the optimal guess is simply y[k] if c(k) ≥ 0 and its complement otherwise. At zero either
choice is optimal. This also proves the two formulas for any translation-invariant binary
left-permutive radius-one rule and its reflection.

This is a second connection to ordinary Rule 30. The decline in mirror performance measures
the **square of the same correlation** as the fair-row population calculation. Squaring
discards the sign, including the change of sign at lag 17 relative to the initial alternating
pattern. The large-k decay of that correlation and its transfer to the deterministic seed are
separate questions.
