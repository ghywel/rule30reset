# An integer certificate for the three-row test

[Review](README.md) · [Formal certificate](Unit.lean) · [Rank calculation](span.py)
· [Exact determinants](span.txt)

## The part that needs no dimension count

Use the single founder, with x₀ = 1. At pair j take the vector

    v(j) = (A(j), 1, j, j(j−1)/2, H(x₂ⱼ), H(x₂ⱼ₊₁), H(x₂ⱼ₊₂)).

H counts all 30 nonempty binary words of lengths at most four, allowing
overlaps. The first coordinate is the cumulative count of 0000 minus
1001 over the even rows strictly before tick 2j. There are 94 entries.
Dropping the first and fourth gives the report's 92.

**Certificate.** There exist 26 signed integers c₄,…,c₂₉ with

    Σ cⱼ v(j) = (1, 0, …, 0).

[Unit.lean](Unit.lean) gives the coefficients in order. It regenerates
the rows by the supplied integer recurrence and counts all overlapping
windows by shifts and remainders. The Lean kernel checks this vector
equality directly. It does not take the Python output or a rank bound
as a premise.

**Consequence.** Suppose a fixed integer linear equation or congruence
holds at these 26 observations. Move its constant to the slot of 1.
Multiply each instance by cⱼ and add. Every term cancels except the
coefficient of A. This coefficient must be zero as an integer for an
equation, or zero modulo the given modulus for a congruence. This also
works for simultaneous laws with different moduli. The equation version
works with real coefficients as well.

Equivalently, at any 93 remaining values allowed by those laws, replacing
A by *any* integer preserves them. In particular both 2j and B(x₂ⱼ)
pass whenever the actual A does. Replacing A by d₁ or d₂ gives the same
conclusion since the subtracted quantities are already linear in the
other coordinates. Including j(j−1)/2 covers any integer-valued quadratic
time adjustment. This also covers the total black population to tick
2j−1, equal to 2j(j+1)−A(j).

Lean's `replaceA` states the result for predicates which contain zero
and are closed under kx+y with integer k. The 1 slot homogenises affine
laws. Restrict back to vectors with that slot equal to 1 after adding
a multiple of the certified unit.

The certificate constrains **laws**, not what can be reached. It requires
neither a fictitious founder nor a claim that two actual histories with
the same j could differ. In particular, the assertion “A avoids 2j
modulo q” is an *inequality* of residues, outside this theorem. A law
restricted to some phases, or starting after the certificate's first
observation, need not hold on all 26 observations.

## Why rank 22 is exact in every characteristic

COMPUTED minors and PROOF-SKETCH of the dimension bound. This supplies
the missing upper bound in Gemini's comparison to random rows.

Consider any triple of successive Rule 30 rows with first length 4j+1,
j ≥ 4, black endpoints and the three-bit ends below.

| Tick | First three | Last three |
|---|---|---|
| 2j | 110 | 001 |
| 2j+1 | 110 | 111 |
| 2j+2 | 110 | 001 |

The actual orbit has these ends. With two exterior whites the western
first two child bits are 11, and thereafter the first three are 110.
At the eastern end bits one and two counting from bit zero both toggle
because the tip is 1. The calculation uses no assumption about six-bit
ends or the interior.

1. Given the last three bits, the sixteen four-letter counts determine
   the shorter counts. Count all right extensions of a word and add back
   its possible occurrence at the very end. Repeat downwards.
2. Regard each four-letter word as an edge from its first three bits to
   its last three. The observed counts describe a walk. Net outgoing
   counts minus incoming ones are fixed by the two ends. Seven of these
   eight equations are independent over any field. The underlying graph
   is connected since appending any desired three bits reaches the
   corresponding vertex, so a spanning tree gives seven independent
   columns. The number of edges is fixed by j and supplies one further
   equation, independent by the loop 0000. This leaves eight degrees
   of freedom per row once 1 and j are given.
3. Each later row loses two more. Its black count and its 11 count are
   fixed by the previous row's triple and quadruple counts respectively.
   Sum the local update on triples, and the product of updates on the
   two triples of a quadruple. Exterior windows are fixed by the ends.
   These two equations are independent on the later row's eight remaining
   coordinates. In a long internal block of zeros one can replace zeros
   by an isolated 1 or an isolated 11. The changes to (B, #11) are (1,0)
   and (2,1), of determinant one. These edits are used only to test
   independence on a single row with prescribed ends and length.

Thus the rank of the original vectors is at most 2+8+6+6 = 22. The
constraints in step 3 are triangular by row. For the enlarged vectors
the upper bound is 24.

For the lower bounds select columns 1 and j and the following word counts.

| Row | Words |
|---|---|
| First | 0, 00, 000, 010, 0000, 0010, 0100, 0110 |
| Second and third, separately | 000, 010, 0000, 0010, 0100, 0110 |

For the enlarged calculation append j(j−1)/2 and A in that order.

| Columns | Inclusive j ranges | Signed determinants |
|---:|---|---|
| 22 | 4–25, 8–29 | 738127396, 142191329 |
| 24 | 4–27, 5–28, 6–29 | 172227701037, 237343476146, −665788950356 |

The gcd in each row is one. Hence at least one determinant stays nonzero
over every field. There is also an integral conclusion. For a square
minor, multiplying by its adjugate gives its determinant times the
identity on the selected columns. Combine these products using Bézout
coefficients. This constructs integer combinations of the observations
giving each coordinate unit on the selected columns. Since those columns
already attain the upper rank over the rationals, there is only one way
to fill in the remaining columns in their linear span. Every integral
observation in that span therefore belongs to the integer span too.
For the original 92 entries, no extra linear congruence distinguishes
this single-founder sequence from the class of triples specified above.

[span.py](span.py) verifies the matrix products over the integers and
reconstructs all observations j=4,…,89. It also checks the isolated A
coordinate. The signed combination used by Lean can differ from the
one obtained by this calculation.
