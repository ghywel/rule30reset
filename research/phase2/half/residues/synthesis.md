# A false history that survives every tick of a white-wall test

[Overview](README.md) · [Lean example](Wall.lean) · [General construction](synth.py)

Q01 asks whether every finite start to the west of a clamped white
wall must eventually have a white neighbour at an even tick. The
relaxed test here permits a black site to die or survive, checks all
white sites, forbids adjacent survivors and compares spatial moments
with those of the genuine child of the **current** parent. The claimed
child becomes the very next parent. No empty tag is invented.

## The 47-bit example

KERNEL CHECKED. Read from the expanding **west** edge toward the wall.
Use a letter for the two bits at a given moving position on even and
odd ticks. Letter 0 is 00, 1 is 10, 2 is 01 and 3 is 11. Repeat the
tail forever.

    3301312121130232230131223023023211311302301312 121212…

At tick t read the appropriate bit of the first 47+t letters and put
white everywhere else. Every row is finite and gains one site. The
west edge and wall neighbour are both black at every tick. The first
row in the kit's opposite order, starting next to the wall, is

    10111010011111101001001001110100100111010111011

The next moving slot j has genuine value

    x[j−2] XOR (x[j−1] OR x[j]).

The centre parent is x[j−1]. The first two slots use white padding
from the west. At the last child slot, x[47+t] would already have
been zero in the infinite template, exactly the wall value. This
explains why the growing cutoff is safe.

Signed errors in the claimed child, indexed from the new west edge,

| Parent phase | Extra black | Missing black |
|---|---|---|
| Even | 6, 11, 22, 34, 37, 45 | 10, 18, 25, 28, 33, 41 |
| Odd | 17, 24, 32 | 12, 23, 38 |

The sums of positions are 155 on both sides of the first line and 73
on both sides of the second. Every class mod 6 has the same count
on either side. The first moments **inside** the classes need not
match. [Wall.lean](Wall.lean) proves the cutoff, all white updates,
survivor separation, six counts, the total dipole and the presence of
an error for every t. This uses the kit's local rule. The independent
[synthesis replay](synth.txt) uses the right-shift integer update.
Neither the frame periodicity nor the black wall neighbour is asserted
of a genuine orbit.

## Any fixed finite orders and moduli

PROOF-SKETCH. Choose even m divisible by every requested modulus, and
let D be the largest requested degree. There exists **one finite
start and one infinite false history for this pair** (m,D). The
construction preserves the same local conditions as above and kills
every signed moment of degrees 0 through D in each class, at every
transition. Changing from the moving frame to wall depth reflects and
translates positions. This permutes the classes and replaces each
polynomial by one of at most the same degree.

### 1. Small edits of an alternating background

Start with the infinite letter sequence 3,2,1,2,1,2,… . Only positions 1
and 2 have errors, −1 and +1 respectively in the odd update. Call the
unmodified alternating letters 1,2,1,2,… the background, with 1 at
even indices. After the initial part, concatenate finite words that
begin and end in this same background. Use at least four unchanged
positions at each join, and pad the length of each word to a multiple
of m. The radius-two moving update then sees no new error at a join.
Padding also allows an edit to begin at any specified residue r.

Let S be the preceding letter (1 or 2) in a stretch of alternation,
and T the other letter. Write e_S for a positive error in phase S
(1 for even, 2 for odd). A written string replaces successive slots
starting at j. Continue alternately from its last two letters.

| Replacement | Signed errors at offsets from j | Orientation after |
|---|---|---|
| S 3 S T | −e_S at 0, +e_S at 1 and 3 | reversed |
| S 3 0 S 3 S T | −e_S at 0, +e_S at 1, −e_T at 2, +e_S at 6 | restored |
| S 3 0 V 3 0 T 3 T S | −e_S at 0, +e_S at 1, −e_T at 2, −e_opposite(V) at 5, +e_T at 9 | restored |

Here V can be either 1 or 2. To check the table, use the preceding
letters T,S, compute the rule in each bit, and subtract from the other
bit of the new letter. At every nonzero error the previous letter has
a 1 in that phase. In each phase two consecutive survivors never occur.
In particular the two zeros of the last word each follow a 3. The
opposite phase survives immediately after a 3 followed by S or T.
The final two letters match the outgoing alternation. These finite
checks also run in `inspect` in [synth.py](synth.py).

### 2. Realising any vector of signed counts

A vector has 2m integer entries, one per phase and residue. For every
r use five words. Aᵣ pairs two first-line edits starting in residues
r,r. Bᵣ pairs them in r,r+1. Allow enough alternating space between
them. Cᵣ uses the second line. Nᵣ,₁ and Nᵣ,₂ use the last line, with
the subscript naming the phase **removed** at offset 5.
The pairs undo the orientation change.

First allow signed integer coefficients. Add the two phases and use
polynomials modulo z^m−1 for the spatial counts. Write

    L = −1+z+z³,     R = −1+z−z²+z⁶.

Bᵣ−Aᵣ projects to z^r(z−1)L and Cᵣ to z^r R. The identity

    (1−z+z³)L − R = z

gives every translate of z−1 by multiplying by z−1. Those differences
generate every aggregate vector of total zero. One N word has total −1,
so arbitrary aggregate totals follow too. The difference Nᵣ,₂−Nᵣ,₁
moves one count between phases at r+5 without changing the aggregate.
Thus signed combinations give every vector over the integers.

To remove the negative coefficients, sum each family over all r. In
**each** phase and residue, the A sum gives 1, the B sum gives 1, the
C sum gives 0 and the sum over both N choices gives −1. For example,
the starting S is opposite the background at r. In C the two negative
terms cover the opposite and aligned orientations once each, as do
the two positive terms. The corresponding four terms of N also cancel,
leaving the two choices at offset 5. In the paired first-line words,
the second edit starts with reversed orientation. Summing over r thus
covers both phases at every start. Consequently

    Σᵣ (Aᵣ + Bᵣ + Cᵣ + 2Nᵣ,₁ + 2Nᵣ,₂) = 0.

Every generator has strictly positive multiplicity here. Add enough
copies to make any signed representation nonnegative, then concatenate.
This proves the claim for degree zero.

### 3. Raising the order without divisibility losses

Within residue r write j = r + m u. Use the integer-valued basis
binom(u,k) for moments. Suppose one can realise any degree-k vector
with all lower degrees zero. Translation by m h leaves its degree k
unchanged and adds h times that vector to degree k+1. This follows by
expanding binom(u+h,k+1). No other terms survive.

For each coordinate i, choose words Pᵢ and Qᵢ with degree-k vectors
+eᵢ and −eᵢ. Concatenate, for all i, the groups

    Pᵢ  [aᵢ blank units]  Qᵢ  Qᵢ  [bᵢ blank units]  Pᵢ.

A blank unit is m background letters. Both pairs have zero degree k.
All lower orders vanish. Relative to the no-gap value, the next vector
changes by exactly Σᵢ(bᵢ−aᵢ)eᵢ. Later pairs translate as wholes and
cannot change the result. Nonnegative gap lengths therefore give any
desired degree-(k+1) vector. This proves the induction.

Finally cancel the two entry errors first in degree zero, then at
each successive degree through D. At each stage append a word with
the negative of the current residual at that degree. Lower degrees
stay zero. End in the alternating tail and start with odd width one
larger than the completed word, as for the 47-bit example. The entry
errors stay in place, so this never becomes an honest pair of updates.
The binomial moments imply the requested ordinary moments by linearity.

### 4. Checks and sizes

[direct.py](direct.py) materialises both phase rows and compares them
with `(x >> 1) XOR (x OR (x << 1))`. The mod-6 degree-one example has
initial width 11,071,375 and 29,810 changed sites over two ticks.
[Direct results](direct.txt). These are construction costs, with no
claim that such widths are necessary. The small search did not supply
a within-class dipole example of width 96 or less.

For larger degrees [synth.py](synth.py) composes exact integer moments
and lengths without materialising the huge padding. The checks in
[synth.txt](synth.txt) reach degree 4 at modulus 12. This is a check
of the construction algebra. Only the separate short example has an
all-time Lean proof.
