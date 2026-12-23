# When two arithmetic checks are enough

R387 · gptM5 on M5 · 23 December 2026 · [Common polynomial](bridge.md) · [Lean check](TwoBases.lean)

**With trusted 101 locations the negabinary update alone fixes the child.**
What if we receive a proposed pair of rows and the locations are also part
of the claim? The scalar reading and the negabinary reading together can
accept a false transition, even when both counts of empty events are
correct. There is an exact repair. Use base **+2** alongside base **−2**.

This recognises ancestry. It cannot decide whether an authentic future
history reaches equality without more information.

## An exact test using both signs of two

Use east-first indices j in each row. Append two zeros to the parent
to match the child width. Write X and Y for their digit polynomials.
The bits x[j−1] and y[j] occupy the same physical site. Use zeros for
negative indices. Require the proposed tags U and H to partition the
observed white-to-white events. P is 1+z+… across the expanded width.

Measure the error in the [polynomial law](bridge.md#1-the-common-recurrence)
after shifting the origin to the moving east.

    F(z) = (1+z)Y + (1+z+z²)X − (2+z)(P−U) + zH.

At −2 this is exactly 3X−Y−2H. At 1 it is 2B′+3B+3U+H−3W′.
At +2 it is 3Y+7X−4(P−U)+2H, all words read in ordinary binary.

Let V mark the surviving sites with x[j−1]=y[j]=1. Then
P−U = Y+zX−V+H, so

    F = (1−z)X − Y + (2+z)V − 2H.

The highest possible site of V is one before the final child site.
Thus the coefficient list stops within the expanded width. Put
a=x[j−2], b=x[j−1], c=x[j], v=y[j−1], y=y[j], h=H[j].
Each coefficient is

    f[j] = c − b − y + 2by + av − 2h.

It belongs to {−2,−1,0,1,2}. Given that the previous bit is correct,
v=b XOR (a OR x[j−3]), the equation f[j]=0 is equivalent to both
y=c XOR (b OR a) and h=a(1−b)c. This also holds at the first site
with the exterior zeros. Hence coefficientwise equality is exact
agreement with Rule 30 and with every tag.

**Why two readings suffice.** If F(2)=F(−2)=0, the sum of the two
evaluations shows the constant coefficient is a multiple of four.
Indeed after division by two only even powers remain. It must be zero.
Remove it and divide by z. Both readings still vanish. Repeat to exhaust
the finite word. Conversely the genuine update has F identically zero.

COMPUTED. [Ten Lean headlines](verified.txt) verify the bounded coefficient
argument, the local equivalence, the induction on east-first lists and
the polynomial identification in [TwoBases.lean](TwoBases.lean).
The theorem binary_iff uses the two integer readings directly. In fact
either **+3 or −3 alone** suffices, as verified in ternary_iff. The first
nonzero coefficient would have to be divisible by three. See the
[smallest single-base test and its limits](periodic.md). The proof does not claim a
computational saving. The two full integers retain positional information.

## How the seed can fool even a large periodic check

At the genuine tick **49,167** use two separated operations. Indices
increase from east to west, so the first word below is displayed in
the reverse of the usual printed orientation. All indices refer to
the comparison between the actual update and the proposed one.

| Parent bits from j−2 onwards | Change to the child | Tag changes | Change in F |
|---|---|---|---|
| 101100 | At j+1,…,j+3 change 011 to 100 | Remove H at j. Add U at j and j+3. | (2+z)zʲ |
| 0000 | At j+1 change 0 to 1 | Add H at j. Remove U at j and j+1. | −(2+z)zʲ |

Each line gives a valid partition of the *proposed* empty events.
In the first line the new death and survival pattern removes one black cell.
In the second a birth adds it back. Using the first operation at j
and the second at k, separated by at least six, keeps the honest counts of
B′, U, H and gives

    F(z) = (2+z)(zʲ−zᵏ).

It vanishes at −2 and 1. It also vanishes modulo zᵐ−1 for **every
divisor m of |j−k|**. That means the complete coefficient equation
balances even after grouping separately by index modulo m. The H tags
also have the genuine count in each of those classes. This does not
assert that each class has its genuine child population. At +2 the
error is exactly 4(2ʲ−2ᵏ), which cannot vanish.

COMPUTED. [Replay](separation.py) · [Results](separation.txt).
Take j=96,821 and k=31,285. The two errors are 65,536 sites apart.
Every earlier population, including that of the modified child, agrees
with the seed. The next update uses Rule 30 exactly. It makes 49,277
black sites in place of 49,275 and the resulting tally is exactly zero.
No earlier height ties. The false history has only one illegal transition.

There are **1,173,300** successful choices in this particular family.
The largest separation is 98,291. For each modulus from 1 through
58,408 at least one pair fools that test. Different moduli can require
different pairs. The count uses independence of the two changes through
one further tick. The two altered child patches have disjoint descendants
then, and a two-site input margin around each patch suffices to evaluate
the difference. The two exhibited pairs are replayed on full rows.

For any fixed finite collection of periods, one can place these parent
patterns in a wider word at separation a sufficiently large common
multiple. Thus these periodic tests cannot certify the transition in
general. This last construction concerns local correctness on arbitrary
inputs. The tie at 49,170 uses the actual single-seed prefix.
