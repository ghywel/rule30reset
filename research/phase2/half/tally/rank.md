# How large would the recurrence have to be?

R370 · COMPUTED on the actual single seed · PROOF-SKETCH of the reduction

Opus's example uses three signed counts. A fixed linear update on d counts, with the tally a
linear combination of them, gives a homogeneous constant-coefficient recurrence of order at most
d by Cayley–Hamilton. Here are lower bounds on d for two different targets. Coefficients may
even be real. This test concerns exact numerical output, with one fixed matrix per step.

| Output | Starting at | Minimum order forced by the data |
|---|---:|---:|
| D(N), every height | N = 0 | 8,388,608 |
| D(N), every height | N = 8,388,608 | 4,194,303 |
| D(2m)/2, only even heights | m = 1 | 4,194,304 |
| D(2m)/2, only even heights | m = 4,194,305 | 2,097,152 |

Here D(0) = 0. For a law starting with the founder at N = 1 one can lose at most one
dimension from the first bound. More generally a transient of T terms can be included by
multiplying the recurrence polynomial by the T-th power of the shift. Thus order plus
transient is at least the corresponding bound. In particular if B(t) becomes affine by
residue class mod q from tick T, then **T + 2q ≥ 8,388,608**. Apply the order-2q
second difference at lag q directly to B, then to V below. A model with a separate constant
term can include a constant coordinate. Counting cells one by one is a different question
from linear state dimension.

## Integer data before reduction modulo two

The parity of D(N) alone just reads the parity of N. Use instead

    V(t) = [D(t+2) − 2D(t+1) + D(t)]/2 = B(t+1) − B(t) − 1.

Every recurrence for D applies unchanged to V with the same start index. In fact V modulo
two is one plus the parity of the number of adjacent black pairs at t. Over the two-element
field Rule 30 is L+C+R+CR. Summing in the white background counts B three times and
the black pairs once. This gives an independent way to read the bits from the R364 record.

The second analysis uses Z(m) = D(2m)/2 directly. Its parity is that of the black census over
the first 2m rows, equivalently that of the total number of black pairs across the even ticks.

## Checking the dimension without constructing an enormous matrix

For a finite integer sequence of n terms s₀,…,sₙ₋₁ form the Hankel matrix with entries
sᵢ₊ⱼ, **k columns and n−k+1 rows**, starting at zero. A recurrence of order less than k
makes its columns dependent. If it has full column rank modulo two, some integer minor
is odd and thus nonzero over the reals. This avoids division by any recurrence coefficient.

[rank.cpp](rank.cpp) constructs two polynomial pairs (qᵢ,vᵢ) over the two-element field.
For S(x) = ∑ (sⱼ mod 2) xʲ it checks all three identities by multiplication.

    q₀ S + v₀ = q₁ S + v₁ = 0 mod xⁿ
    q₀ v₁ + q₁ v₀ = xⁿ exactly.

Set d to the maximum of deg qᵢ and 1+deg vᵢ over both pairs, and k = n+1−d.
Suppose the Hankel matrix has a nonzero kernel vector. Reverse its k coefficients to
form a polynomial q of degree at most k−1. The coefficients of qS in positions k−1
through n−1 vanish. Thus qS = v mod xⁿ for a polynomial v of degree at most k−2.
For each i, qvᵢ+vqᵢ vanishes mod xⁿ and has degree at most k+d−2 = n−1. So both
determinants are exactly zero. This contradicts the nonzero determinant of the two
computed rows. Hence the matrix has rank k.

For the first row of the table n = 16,777,215. The two degree pairs are
(8,388,608, 8,388,606) and (8,388,608, 8,388,607). The corresponding **square**
matrix has full rank, the strongest possible square test from this sample.
The other tests use rectangular matrices. [All degree checks](rank.txt).

The solver begins with the identity. At each coefficient it chooses a row with nonzero
discrepancy and smaller available degree cost, adds it to the other row if necessary to
cancel that discrepancy, then multiplies the chosen row by x. This raises the modulus by
one power and multiplies the determinant by x. Blocks of steps are composed by polynomial
matrix multiplication. The three checks above suffice independently of the pivot policy.

The kit's [Rule30BerlekampMassey](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30BerlekampMassey.lean)
treats binary linear complexity of the centre. This test uses integer population data.
It cannot rule out all eventual recurrences, low-dimensional nonlinear rules, or a much
simpler test of the zero set. See [what a recurrence would imply](skolem.md).
