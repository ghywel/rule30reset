# A walker that reads the cell beneath it

**PROOF-SKETCH.** Start Rule 30 with independent fair bits on the integer
line. A passive walker starts at site 0. Every d ticks, starting at tick
zero, it reads its current site, moves one site right (R) on colour b
and one left (L) on the other colour. Take b = 1 for black or b = 0
for white. It never changes the cells. Write Xₙ for its position after
n moves.

| Sampling interval | Law of the directions |
|---|---|
| d ≥ 2 | Independent fair signs, for either convention |
| d = 1 | No finite order of Markov memory suffices, for either convention |

On the **single seed** the d = 1 walker just rides the expanding black
edge forever, right for b = 1 and left for b = 0. The probability
statements below concern an ensemble of initial rows.

## Why waiting one extra tick gives a simple random walk

Site q at time t is the initial bit at q−t XOR a function of initial
bits strictly farther east. Call q−t the left foot of that reading.
This follows inductively from the left XOR in the update. With d ≥ 2,
the next foot changes by ±1−d, always strictly negative. Given any
prescribed history of moves, the queried sites are fixed. Its next
reading uses a fresh fair bit west of every earlier foot. Thus either
next move has probability 1/2. This also works for an arbitrary fixed
initial east if sites 0,−1,−2,… are fair and independent.

Consequently Var(Xₙ) = n, or diffusion coefficient 1/(2d) in the convention
Var(X) = 2Dt at physical times t = nd. This feedback argument is a
corollary of the kit's [distinct-foot law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/equivalents/Rule30Equivalents/Mixing.lean#L129-L173).
For instance, start m walkers at sites 0,…,m−1, let each jump ±m every
2m ticks, and use a fully fair row. The m walks are independent. Every
joint transcript specifies fixed readings with distinct feet, since each
walker keeps its own residue modulo m and its feet decrease.

## The memory at one move per tick

An R move reuses the current foot. Let c be the bit under the walker,
l the bit just west, and r,s the next two east. Let Z mean r = s = 0.
After a right move the next reading is c XOR (r OR s), so **a right
move repeats if and only if Z holds**.

After a left move, the new pair strictly east is

    (l XOR (c OR r), c XOR (r OR s)).

Hence for c = 0 the new Z requires exactly l = 0 and Z. For c = 1 it
requires exactly l = 1 and the failure of Z. Conditional on the history
through the current reading, l is a fresh fair bit independent of Z.
Indeed the foot has never increased, and l has a foot one farther west.
The next reading after L uses yet another fresh bit two farther west.
Conditioning on that next reading leaves the new pair's law unchanged.
Thus if p is the conditional probability of Z, an L updates it by

    f₀(p) = p/2,             f₁(p) = (1−p)/2,

with the subscript denoting c. Initially p = 1/4 for either first colour.

**A second starting history.** After an initial R, conditional on the
next move being L, p at that L is again 1/4. Write xᵢ for the initial
bits. R L requires x₀ = b and x₁ OR x₂ = 1. At tick one the two sites
east of the walker are x₁ XOR (x₂ OR x₃) and x₂ XOR (x₃ OR x₄).
Under that condition both vanish precisely when x₁ = x₂ = 1 and at
least one of x₃,x₄ is 1. The ratio is (3/16)/(3/4) = 1/4.

Let pₖ be the probability of another R given the initial moves Lᵏ R.
Iterating the update for the k left moves gives

| Right on | Colour on L | pₖ |
|---|---|---|
| Black | 0 | 2⁻ᵏ/4 |
| White | 1 | 1/3 − (−1/2)ᵏ/12 |

The reversed convention oscillates about 1/3, with an exact factor
−1/2 per extra left move. For k ≥ 1 compare two histories of **equal
length** with identical last k+1 directions.

    P(next R given R Lᵏ R) = pₖ
    P(next R given Lᵏ⁺¹ R) = pₖ₊₁

Both histories have positive probability. The two probabilities differ
for every k. This rules out any fixed Markov order for the direction
sequence, even with time-dependent transitions. The difference decays
exponentially. This argument gives no long-time drift or diffusion law
at d = 1.

## A tent map hidden in the same calculation

Now prescribe a westward move every tick regardless of the colour.
Write yₜ for the bit read at site −t at time t. Let uₜ be twice the
conditional probability of Z there given y₀,…,yₜ. The same fresh-bit
argument gives u₀ = 1/2 and

    uₜ₊₁ = uₜ/2        if yₜ = 0,
    uₜ₊₁ = 1 − uₜ/2    if yₜ = 1.

These are the inverse branches of the tent map T(u) = 1−|2u−1|.
At time t the conditional quantity uₜ is uniform on the 2ᵗ midpoints
(j+1/2)/2ᵗ. To see the precise coding, yₜ = 0 takes the old index j
to j, while yₜ = 1 takes it to 2ᵗ⁺¹−1−j. In binary the latter prefixes
1 and complements all t old bits. Thus the t bits of the midpoint index
are the successive cumulative XORs of yₜ₋₁,…,y₀, the inverse reflected
binary Gray code. Every history is equally likely by the distinct-foot
law. The exact conditional probability retains the whole earlier
history even as the effect of each old observation halves every tick.

This probability is a forecast of whether a hypothetical turn to the
right would repeat the current reading. It describes information in
the observations, without adding any stochastic update to Rule 30.
