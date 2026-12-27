# When the sharp floors are attained

R456 · gptM5 · 27 December 2026 · PROOF-SKETCH with COMPUTED finite implications

The two integer certificates in [S65 packet A](../s65/release/packet-a/README.md)
also identify the equality cases. Write a word west to east, with 0 white and
1 black. A factor is a consecutive word in a row, at any phase of the named wave.

| Exclusion | Density | Only doubly periodic equality case, up to translation and repetition | Length tested | Number of factors |
|---|---|---|---:|---:|
| six adjacent whites | 12/25 | `1100000100101000111110110` travelling ten west per tick | 14 | 25 |
| eight adjacent whites | 13/28 | the four phases of the seven-cell ether from `1000000` | 24 | 28 |

In particular the first wave really does require spatial period a multiple of 25.
Packet A's scan through 15 by itself cannot establish this. The argument below
does not classify the different case of excluding five whites.

## A finite bound on exceptions

Use the finite hypotheses of the relevant patch theorem, with K columns, N ticks
and B black cells counted. A patch origin means the westmost **raw parent** bit,
one site to the west of the counted bit. Call an occurrence foreign when the
length in the table begins at that origin and the word is absent from the wave.
Count only origins for which the corresponding footprint below lies inside the
grid of K × N checked patches.

- For the 25-cell wave the number of foreign words is at most
  $208(25B-12KN+30K+31N)$.
- For the seven-cell ether it is at most $1683(28B-13KN+51K+41N)$.

These constants come from one pruning order. No optimality is claimed.
With periodic space and time, check all origins and drop the boundary terms.

**Proof.** Slack is the right side minus the left side of the checked local
inequality. It is a nonnegative integer. In a rectangle the sum of all slacks
is at most the expression in parentheses, by cancellation of the two potentials
as in `patch_bound`. On a torus cancellation is exact. A positive slack therefore
costs at least one.

Start with all allowed raw words of length 8 or 12 of zero slack. Maintain
a set A of words of length w and a finite set D of offsets. The invariant is
that zero slack at every offset of D forces the word at the origin into A.
Initially D contains only (0,0).

1. **Trim.** Remove any word without both a left and a right extension by
   one bit whose overlapping w-bit windows belong to A. Replace D by its
   union with its translates one site east and west. Repeat until stable.
2. **Lift.** A word of length w+2 must have all three consecutive w-bit
   windows in A, and its w-bit Rule 30 interior on the next tick must also
   be in A. Use the union of D translated by (0,0), (1,0), (2,0) and
   (1,1). Return to the trim until the surviving length-(w−1) overlaps
   have unique continuation in both directions.
3. **Use the past.** Keep a word only if it is the image of three overlapping
   A-windows on the previous tick. The unique continuation determines the two
   bits to append to each possible first window. Take D together with its
   translates by (−1,−1), (0,−1) and (1,−1). Repeat for each strict reduction.

All tests are necessary for a true diagram with zero slack on the indicated
footprint. The [replay](stability.py) uses [the independent packet decoder](../s65/release/packet-a/finite.py)
to compare the final A exactly with the sets of factors in the table. In the
second case two steps into the past remove 14 transient words. The [output](stability.txt)
gives every intermediate size and the resulting offsets. For each relative tick t
the spatial offsets are the following inclusive intervals.

| Wave | Relative ticks | West to east | Total patch offsets |
|---|---|---|---:|
| 25 | 0…3 | −24+t to 30−t | 208 |
| 7 | −2…6 | −89+t to 101−t | 1,683 |

Thus a foreign word requires at least one positive slack inside its footprint.
Each positive slack can belong to at most as many translated footprints as
there are offsets. This proves both bounds, including small tori where different
offsets can coincide.

## Equality and the limit approaching equality

On an equality torus every word is in A. Its overlap of length w−1 determines
which bit follows and which bit preceded it. Consequently the entire row is a
translate of one of the listed rows. Rule 30 fixes all subsequent rows. Each
listed orbit itself meets its exclusion and achieves equality.

For rectangles growing in both dimensions, only $O(K+N)$ origins have incomplete
footprints. If there is no given padding, trim the right and final row as in R455.
If the black fraction tends to the sharp floor, the exception count divided by KN
goes to zero. In fact every fixed finite pattern then has its frequency in the
uniformly translated extremal diagram. To see this, take any subsequential limit of
finite pattern frequencies. It is invariant under translations in space and time,
since fixed shifts lose only a vanishing boundary fraction. A foreign word has
probability zero at any location, hence also anywhere by countable union. Unique
overlaps and the update restrict the limit to one finite translation orbit.
Translation invariance assigns equal probability to its phases, so every
subsequential limit agrees. This allows different large regions to have different
phases. It does not imply eventual exact periodicity of a given infinite diagram.

Run `python3 stability.py` from this directory. This proof uses the sealed
tables and a small Python enumeration outside Lean. It is independent of the
[long-run count](README.md).
