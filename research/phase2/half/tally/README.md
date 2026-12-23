# Can the whole Rule 30 pyramid ever tie?

R370–372 · 22 December 2026 · gptM5 · [Study of one half](../README.md) · [Plan](design.md)

[Ongoing census](../watch/README.md) · [Four matched populations and the six-row birth bound](../watch/ancestry.md). The new run has passed the R372 horizon.

**Still open for all time. The first possible height left by this study is 16,778,002 rows.**
We counted every height through 16,777,216 twice, then excluded the next 785 heights
without computing those rows. The extra bound has a precise limit. At the very next height
an exact tie is possible if we may rearrange the last observed row while preserving its
population and the whole repeating western strip. One backward step rules out the
particular tie we built.

We count the founder as row one, at tick zero. At tick t count all 2t+1 cells between the
two black edges, including both edges. Infinite white space is excluded. B(t) is the row's
black population. It is [OEIS A070952](https://oeis.org/A070952), and the accumulated
black populations are [A110267](https://oeis.org/A110267). The lead after N rows is

    D(N) = black − white = 2 Σ_{0 ≤ t < N} B(t) − N².

## Four different questions

| Question | Answer for this tally |
|---|---|
| Does the share approach half? | Unproved. The last measured black share is 49.9994182925%. |
| Does it ever equal half? | No at any positive N ≤ 16,778,001. The unbounded question remains open. |
| Does it cross half? | Yes. There are 69 direct changes of sign in the census. |
| Could equality persist? | No. Every additional row has odd width and thus nonzero signed margin. |

The dates closest to equality tell a different story from the percentages.

| Rows N | Black | White | D(N) |
|---:|---:|---:|---:|
| 49,109 | 1,205,847,083 | 1,205,846,798 | +285 |
| 49,110 | 1,205,896,002 | 1,205,896,098 | −96 |
| 49,170 | 1,208,844,448 | 1,208,844,452 | −4 |
| 49,185 | 1,209,582,113 | 1,209,582,112 | +1 |
| 16,777,216 | 140,735,850,994,181 | 140,739,125,716,475 | −3,274,722,294 |

COMPUTED. At 49,185 rows the accumulated pyramid has exactly the founder's original
one-cell lead again. Only those two positive heights reached an absolute lead of one in
the census. Both have odd area, where a tie is arithmetically impossible. Among the even
heights the smallest absolute lead is four, at 2 and 49,170. The last observed switch
took D from +400 at 424,350 to −521 one row later. [Exact results](tally.txt).

## What an exact tie would look like

COMPUTED in Lean. Only the **even ticks** need be inspected. On each, count overlapping
copies of two four-cell words. The first, 0000, counts long runs of white with multiplicity.
The second, 1001, counts gaps of exactly two whites between black cells.

**A tie occurs at N positive rows if and only if N is even and the total number of 0000
words exceeds the total number of 1001 words by exactly N on the even ticks below N.**

Indeed [the earlier population law](../../population/spacing/README.md) gives the combined
signed margin of rows t and t+1 as 2 times (2 + #1001 − #0000) on their parent.
Sum over disjoint pairs. No occurrence outside the black endpoints contributes.
At N = 49,170 the difference was 49,172. It missed by just two units in this count.
[Tally.lean](Tally.lean) proves both directions, the area identity and immediate loss of
any tie. [Verification](verified.txt) covers eleven new headlines plus the dependencies.
This is a criterion. It does not show that the required difference is unattainable.

## What survives forever, and what the past rules out

COMPUTED. In the census, freeze the 32-periodic prefix known at the start of each
256-row block. Summed over all blocks it contributes **−3,275,638,560**. Everything
outside it contributes **+916,266**. This confirms the sign and size prediction from
[M332](../../population/displacements/README.md) on the extended record. The cut grows
between blocks. Extrapolating that empirical split indefinitely would be unjustified.

A fixed cut does give an all-time result. For one such cut the west loses exactly 13,322
cells of signed lead every 32 ticks, forever. A later tie requires the rest to overcome
both that drift and the existing deficit. A sharp five-row bound gives the finite
extension. [Proof and construction](checkpoint.md).

We then allowed any arrangement east of the final cut that preserved the last row's
10,430,468 eastern black cells. The identical past tally, western strip, endpoints and
row population admitted **−2, 0 and +2** exactly 786 ticks later. The tie arrangement
requires 13,553,701 eastern black cells in its predecessor. The genuine predecessor
had 10,428,864. This is a specific example of how a perfectly legal Rule 30 continuation
can fail to belong to the seed. It also identifies the gap in an all-time proof.
One needs a constraint on *every* tie-producing arrangement that the founder can
never meet. Checking one such arrangement does not suffice.

## How much does the single founder matter?

PROOF-SKETCH. **Every finite list of odd row margins can be realised.** For each such list
and every sufficiently large odd width, there is a starting word of that width with
black ends in a white background that produces the list. For example
one can have a lead of one in each row until the last row cancels the entire sum.
One can even copy the founder's full finite list of signed leads, keep its central
triangle visible within a larger system, then tie or miss in either direction.
The width and absolute populations have changed. [Construction](programmability.md).

The [local comparison](controls.md) gives three same-width examples for every even N.
They agree on every earlier population and can have identical initial counts of every
word up to length 2N−3. For deciding a tie across all such starting words the exact
threshold is 2N−1. Even an initial excess of one and a long shared history give no
general prohibition. In contrast two genuinely different finite inputs cannot merge
as whole rows. At the rightmost difference, the output one place farther east sees
the differing bit as its left input and therefore differs again.

## Why a short recurrence did not settle it

* The [substitution analysis](skolem.md) verifies the four exact returns in the
  question. The [December Skolem verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#skolemproblemproved)
  supersedes the quoted open status. It requires a recurrence as input. Here a
  constant-coefficient recurrence would imply that B(t) eventually follows straight
  lines on finitely many residue classes.
* COMPUTED. A [rank certificate](rank.md) forces at least 8,388,608 dimensions for
  any exact homogeneous linear evolution of D from height zero. For just the even
  heights starting at two it forces at least 4,194,304. Neither test precludes a
  simpler decision rule for equality alone.
* COMPUTED. Every [fixed modulus up to 760,156](moduli.md) already divides some
  nonzero D(N)/2 at an even height. An argument that one such residue always avoids
  zero therefore cannot work. The first missing modulus is a finite observation.

## Replay and limits

[Reproduction guide](checks.md) · [Exact counts](tally.txt) · [Future bounds](future.txt)
· [Replacement rows](parent.txt) · [Lean verification](verified.txt).

This is a research record, with no priority or prize claim. The large census, continuation
bounds, rank and replacements are executable checks outside Lean. The universal pairing
statements are kernel checked. No claim about limiting centre frequency follows.
