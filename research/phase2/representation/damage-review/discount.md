# When does the future sum of 101 changes recover the damage?

**KERNEL CHECKED** in [Discount.lean](Discount.lean), using the integer tests below.
The argument here gives a hand derivation of the bounds. The Lean proof uses integer
powers at ticks 0, 80 and 95 in place of logarithms and shifts the potential by one.
For any two different finite rows use one common frame moving east
one site per tick. Write `D` for their signed base −2 difference, `ΔB` for the same
difference of the 101 masks, and `K` for the depth of the leftmost mismatch.
The easternmost mismatch moves east one site per tick, so the rows stay distinct.
The [one-tick laws](../damage-pyramid/README.md) and [two-row bound](Growth.lean)
give

    D′ = 3D − 2ΔB,    |D| < 2^(K+1),    2^K < 2 max(|D|, |D′|).

The following three conditions are equivalent.

1. The series `Σ ΔB_t / 3^t` converges.
2. Its terms tend to zero.
3. `2^(K_t) / 3^t → 0`.

Whenever they hold, `D_0 = (2/3) Σ ΔB_t / 3^t`. Absolute convergence is equivalent
to `Σ 2^(K_t) / 3^t < ∞`. In particular a finite nonzero limit of `D_t / 3^t` is
impossible. This includes the borderline speed where an exponential rate alone
cannot decide convergence.

## A finite bound

Restart the clock at any row. We claim

    |D_0| < 16 Σ_{0 ≤ j < 96} |ΔB_j| / 3^j.

Suppose the bound fails. Iterating the one-tick law gives, through tick 96,

    D_j / 3^j = D_0 − (2/3) Σ_{i<j} ΔB_i / 3^i.

Thus `D_j / (3^j D_0)` lies in [23/24, 25/24]. The sign is fixed and successive
magnitude ratios exceed 2. For each j from 0 through 95 the two bounds on D give

    23/48 < 2^(K_j) / (3^j |D_0|) < 25/4.

The ratio of the endpoints is less than 16. On every interval of m steps within
these 96 rows, the depth gain therefore differs from `m log₂ 3` by less than 4.

**Separation of marks.** If the deepest differing mark is at J ≥ 1, the next
digit cannot differ in the same direction. A 101 mark cannot start on two
adjacent cells of one row. The two leading terms therefore reinforce or the
second vanishes. Lower terms cost at most `2^(J−1) − 1`, so `|ΔB| ≥ 2^(J−1) + 1`.
At J = 0 the magnitude is 1. Here `|ΔB_j| ≤ 3^j |D_0| / 16 < 2^K_j / 4`.
Hence the masks agree at the front and one site east. Pad the east with white.

**Motion.** Name the copies W and B by their white and black bits at the current
front. Subscripts count sites east from it, so W₀ = 0 and B₀ = 1. A prime
uses the new front and the new copy labels. Any retreat
requires W₁ = 1. The next signed digit then cannot cancel the leading one,
so `|D| ≥ 2^(K−1)`. Retreating at least two sites gives `K′ ≤ K−1`, contrary to
the magnitude ratio. A one-site retreat or an advance over black reverses sign.
The only possibilities left are a hold (depth gain 1) and an advance with
both western controls white (depth gain 2).

On such an advance W₁ stays unchanged. A hold requires W₁ = 0. Thus W₁ = 1,
once reached, gives a final stretch of advances, with depth gain 2 per tick.
It has fewer than 10 steps since `log₂ 3 < 8/5`.

**Before that stretch**, consider steps with W₁ = W₁′ = 0. Put x = W₂, b = B₁,
y = B₂. Agreement of the marks at offsets 0 and 1 gives `y ≤ b` and
`(b,y) = (1,0) ⇒ B₃ = 0`. Rule 30 gives two updates.

- An advance gives `(x′,b′,y′) = (x,1,1−b)`. If (b,y) were (1,0), this would
  give (b′,y′) = (1,0) and B₃′ = 1, forbidden. Hence y = b on an advance.
- A hold swaps the labels. W₁′ = 0 forces b = 1. Then `x′ = 1−(y OR B₃) = 1−y`,
  `b′ = x` and `y′ = x OR W₃ = x`, the last equality by y′ ≤ b′.

So `P = x + 2b − y` increases by 1 on an advance and decreases by 1 on a hold.
It lies between 0 and 3. Over m steps the depth gain is `(3m + ΔP)/2`.
Thus `m (log₂ 3 − 3/2) < 4 + 3/2`, giving m < 77 since `3^7 > 2^11`.
Even allowing one transition to W₁ = 1, these stretches cannot cover 95 steps.
This proves the finite bound.

## Consequences

Divide the restarted bound by `3^t`. Vanishing terms force `D_t / 3^t → 0`,
and the two-row bound gives condition 3. Conversely 3 makes the finite-sum
remainder vanish. Convergence always forces vanishing terms. The same bounds
sum absolutely in the forward direction since each term enters at most 96
windows. In reverse, a mark can differ only at depth at most K+2, so
`|ΔB| < 2^(K+3)`. No assumption about typical speeds enters the argument.

## Reading the Lean statements

For two distinct rows agreeing from depth n westward, `tracks_exist` supplies the depth
of the last disagreement at every tick. The common western part may be infinite. Read
the differences with width n+2t and the mark differences with two additional places.
The higher terms cancel. The class of rows always has a fixed initial right boundary.

* `discount96` multiplies the finite bound by 3^96, so its right side is
  48 times the sum of the 96 absolute changes weighted by 3^(95−j).
* `convergence_iff` uses the Cauchy criterion on every interval [i,i+r), for every
  positive tolerance 1/m, with denominators cleared. `Vanishes f` means that for
  every fixed natural m, eventually m f(i) < 3^i. The m=0 test is vacuous.
* `absolute_iff` uses boundedness of all partial sums of the nonnegative series.
* `sum_recovers` bounds the error between the partial sum times 2/3 and the initial
  damage. Interpreting the rational Cauchy test as convergence in the reals uses
  completeness of the reals. The Lean file needs only the integer tests.

The [sharp six- and nine-mask results](README.md) force a nonzero term much sooner.
The 96-tick estimate controls size as well. No optimality is claimed for 96 or 16.
