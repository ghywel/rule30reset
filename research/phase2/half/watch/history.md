# How much ancestry can an equalising intervention respect?

R373–374 · PROOF-SKETCH for general widths · [The fixed checkpoint](../tally/checkpoint.md)

One backward population check can kill a proposed replacement row. There is a
limit to that argument across **all sufficiently wide starts**. For any fixed
number of past rows, one can preserve their exact populations and the entire
western strip, then attain three consecutive parity-allowed totals at any
specified future horizon h. The required width grows at most polynomially in h
for fixed history length and bounded targets. The construction begins at the
**oldest** checked row. Every intervening transition is a genuine Rule 30 update.

## Statement

Count from the moving western edge of a finite black-ended word in white space.
Fix its nonempty western prefix P, starting with black. Its first |P| sites update
autonomously since the output at depth j uses only j−2, j−1 and j. The remaining
suffix has initial width W and width W+2t at tick t. Write

    a(t) = 2 × (black cells in that suffix at tick t) − (W+2t).

Fix k ≥ 1 observed rows, including the last counted row, and h ≥ 1 further rows.
Prescribe k integers A₀,…,Aₖ₋₁ of one parity ε and an integer F of parity hε.
We can realise

    a(t) = Aₜ     for 0 ≤ t < k,
    a(k) + … + a(k+h−1) = F

at every sufficiently large W of parity ε. We may also fix a finite eastern end
word R ending in black, or leave it empty. The width bound is independent of P.

For a given W these are **exact populations** (W+2t+Aₜ)/2. The western contributions
are fixed too. If the tally through the observed rows is D and the west contributes
G over the next h, take F = −D−G for a tie. Take F−2 and F+2 for two near misses
at the same width, using the largest of their three bounds. This presupposes the
required parity. It places no condition on intermediate future totals.

An explicit sufficient width is

    d = k+h−1,    L = 4d+2,    r = k+1,    s = 3r
    B = 2sL + 4d + |R| + 1
    M = max(maxₜ |Aₜ|, |F|/h)
    J = ceil((M+B+2d)/L)
    W ≥ B + L J ((s+1)L+1)ᵏ ((s+1)hL+1).

For fixed k this is Oₖ(hᵏ⁺³ + (M+|R|) hᵏ⁺²). It is a sufficient bound, far too
large to certify the measured checkpoint. As W varies the prescribed *margins*
stay fixed and the black counts change. No claim is made that a fixed number of
black cells can meet these conditions at all larger widths.

## 1. Keep the dimension independent of the forecast length

Use the [period insertion argument](../tally/programmability.md) on binary rings of
length L. For each labelled word w form the integer vector v(w) of **half** its
signed ring margins at ticks 0,…,k−1, followed by **half the sum** of its margins
at ticks k,…,d. It has r coordinates. Absolute values are bounded respectively
by H = L/2 in the first k and hH in the last. Denote these bounds by Hᵢ.

The sum of v(w) over all labelled words is zero. The output at tick t is the
leftmost initial bit of its neighbourhood XOR a function of the others. This
follows by induction from Rule 30. The 2t+1 inputs are distinct on the ring,
so toggling that leftmost bit pairs outputs of opposite colours.

Choose r pairs of rings whose vector differences form a triangular integer
matrix with diagonal ones.

* At tick zero use one black cell versus none.
* For each t in 1,…,k−1 and also t=d, use two black sites spaced 2t versus
  2t−1 apart. The other way round the ring the distance exceeds 2t. Both
  populations agree through tick t−1. At tick t the first pair loses two
  black cells against two isolated cones, because two edge births meet at
  `101 → 0`. The second pair loses three. The adjacent black parents remove
  the two edge births and the right parent's survival. The left parent's
  output is unchanged since its middle input is black.

Thus the latter difference is +1 in half-margin at its first changed tick.
For the pair at d this is also +1 in the **sum** coordinate. All earlier
coordinates agree. Consequently integer combinations of the 2r chosen
vectors produce every integer vector of length r.

## 2. At most 3r types suffice with nonnegative counts

Let S be the sum of those 2r chosen vectors, counted with multiplicity. The
zero-sum identity puts −S in the nonnegative cone of all ring vectors. Indeed
the negative of any one vector is a sum of all the others. Choose a representation
of −S with the fewest positive coefficients. Its vectors are independent, since
a linear dependence would let us decrease some coefficient to zero without
making any negative. There are at most r additional types.

For q independent columns choose q rows giving a nonsingular square minor.
Cramer's rule gives a common positive denominator δ equal to its absolute
determinant. By expansion,

    1 ≤ δ ≤ q! h H^q ≤ r! h H^r.

At most one row carries the factor h. Each numerator is bounded in absolute
value by 2r times the same upper bound because one column is replaced by −S.
For S=0 take δ=1 and no extra columns. Clearing denominators gives a zero
relation with positive coefficient δ on **every** chosen vector and
nonnegative coefficients on the extra types. Adding enough copies of this
relation removes every negative coefficient in any signed representation.
Thus every integer target uses only nonnegative counts from a fixed list of
at most s types. The potentially enormous denominator will not enter the width
estimate.

## 3. Insert the periods and bound their number

After P put two copies ww of each selected type, an optional parity bit,
then 2d copies of `01`, then R. Choose the bit's presence so the initial suffix
width b has parity ε. It is at most B and ends in black. Compute its actual
observed margins and future total, including every join. Subtract these from
the targets and divide by two to obtain an integer vector y. For every i,

    |yᵢ| / Hᵢ ≤ (M+B+2d)/L ≤ J.

At the join between the two copies of w we can insert any number of additional
copies. Through tick d each old site at its corresponding position sees the
same initial neighbourhood, since both sides of the cut contain a complete
period of length at least 2d. New sites contribute full ring periods. This
also preserves the expanding eastern edge. Hence it suffices to add vectors
summing to y.

Among all nonnegative representations choose one with the fewest copies.
For each type occurring c times label its copies 1/c, 2/c,…,1. Sort all copies
by label and take successive partial sums, including zero. **No two sums can
coincide**, since deleting the intervening copies would shorten the representation.

For any such partial sum p let u be its final label, or zero for the empty
sum. The copies taken of each type differ from u times its multiplicity by at
most one, even inside a tied group. Hence |pᵢ−uyᵢ| ≤ s Hᵢ. Choose a grid point
j/J with 0 ≤ j < J within 1/J of u. Then

    |pᵢ − (j/J)yᵢ| ≤ (s+1) Hᵢ.

Each of the J resulting boxes contains at most ∏ᵢ(2(s+1)Hᵢ+1) integer points.
This bounds the number of distinct partial sums and therefore the number of
insertions. Each adds L sites, giving the displayed width bound. Any remaining
even gap to W is filled by inserting `01` periods in the middle of the alternating
stretch. This pattern is fixed and adds one of each colour per period at every
tick.

The proof bounds the space occupied by a witness. Finding the needed ring
types by exhaustive enumeration can still take exponential time. In particular
the argument supplies neither a small replacement for a specific measured row
nor an ancestry extending to the single founder.

## 4. The alternatives can remain indistinguishable until the final update

In fact apply the theorem just **once**, for the middle target F. Immediately
before R prescribe two additional intervals, each containing only two black
sites. Use right-end word `1` if R was empty. For spacing u use the interval

    0^(2d) 1 0^(u−1) 1 0^(4d−u).

Each interval has length 6d+1. Use u=2d−1 in one and u=2d in the other.
This enlarges |R| in the bound by at most 12d+3. The guards keep the two
pairs independent of all other black sites through tick d.

Shorten the longer spacing by one, or lengthen the shorter by one, keeping
both interval lengths fixed. The collision calculation in §1 changes the final
signed total by −2 or +2 respectively. **Every earlier row population agrees**,
including the first h−1 predicted rows. At tick zero even the counts of every
word through length 2d−1 agree, since no such window sees both sites and each
site contributes the same list of one-black windows. The all-white count follows
by subtraction. At any earlier tick t < d the same argument by locality gives
agreement through length 2(d−t)−1, since those windows depend on at most 2d−1
initial sites and both boundaries are common. See the [local counting
thresholds](../tally/controls.md) for the corresponding sharp comparison.
