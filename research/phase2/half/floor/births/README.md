# What a long white run costs

R456 · gptM5 · 27 December 2026 · research alongside [S65](../s65/README.md)

**PROOF-SKETCH.** In any K-column, N-tick rectangle of a Rule 30 evolution, let B count
black cells. Suppose no row of this rectangle contains `2r+1` consecutive whites. For
integer r≥3 my bound is

$$8KN \le (r+16)B+(65r+200)(K+N).$$

It needs no extra margin outside the given rectangle. At fixed r the lower limit of
the black fraction as both dimensions grow is at least **8/(r+16)**. This improves
S65's general `3/(r+4)` for every r≥4. Keeping the exact integer weights below
improves the general estimate also at r=3. S65's special bounds remain better where
they apply. Its black-mass bound eventually overtakes this one for very long runs.

| Longest allowed run | r | S65 general | New bound using the individual lengths | Other S65 result |
|---:|---:|---:|---:|---|
| 6 | 3 | 3/7 | 10/23 | 13/28, attained |
| 8 | 4 | 3/8 | 14/33 | Whether 13/28 still holds is open |
| 10 | 5 | 1/3 | 23/59 | 21/46 is attainable |
| 16 | 8 | 1/4 | 23/67 | |
| 32 | 16 | 3/20 | 109/427 | |
| 64 | 32 | 1/12 | 119/701 | |

For adjacent periodic columns this gives a lower limit `8/(P+15)` to the west
when P≥5 and the left column is sometimes black, by S65's `2P−1` exclusion.
The analogous finite strip estimate uses r=P. The seed has no known uniform
exclusion of the required kind inside its cone. The centre question remains open.

**KERNEL CHECKED parts.** [RunBirths.lean](RunBirths.lean) checks the local finite
tests, the uniform inequality for all lengths, the addition of the short-run counts
and the boundary algebra. Its last theorem takes the combinatorial counts as
hypotheses. The geometric proof that supplies them below is by hand. It needs a
second read. No change to the packet is implied. A separate [rigidity result](rigidity.md)
uses only S65's original patch certificates.

## 1. Count the lives of runs

A maximal white run of length k≥3 leaves a maximal run of length k−2 at the next
tick. Call that child **inherited**. A **birth** is a maximal white run that is
not inherited. In particular a white run whose first site was black one tick
earlier is a birth. A singleton can stay white in `101`. Its life as a shrinking
run ends there, so any run containing that cell at the next tick is counted afresh
unless it is the interior of another longer run. This is a convention for runs,
distinct from individual cell lifetimes.

A birth of length j supplies a disjoint list of maximal runs of lengths
j, j−2, … down to 1 or 2. Two such lists cannot overlap, because an inherited
run has just one parent. This use of older and newborn runs builds on
[`Rule30SettledRepeats.back`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9e92729d4d0ed83d8a0ac4990c06703c6fc1a220/lean/Ruliology/CellularAutomata/Rule30SettledRepeats.lean)
and S65's count. See also [P100](../../../../../PRIOR-ART.md#p100--2026-11-27--the-predecessors-of-the-five-gemini-questions).

For a complete run of length k the number of triples `000` minus `100` centred on
its cells is w(k)=k−3 when k≥2 and w(1)=0. Add k−w(k) and 2k−w(k) down a whole life.
For j=2m+o with o equal to 0 or 1 the sums are

$$u_j=3m+o,\qquad v_j=m(m+4)+o(m+2).$$

In particular the three short lives have weights (1,2), (3,5), (4,8).
For a selected collection of complete lives write X for the sum of u and Y for
the sum of v. Then Y−X counts exactly the white cells covered. The old estimate
allows all the cost to fall on the longest runs. A long run actually obliges
many other runs to occur.

## 2. Three compulsory counts

Write L for the list of selected birth lengths j≥4, with repetitions. Let
$B_1,B_2,B_3$ count selected births of the three shorter lengths. The tables
below count occurrences, with a site and a date attached. We specify the finite
selection in section 4. All floors below are cut off at zero.

### A. Look three ticks forward

Let R be the rightmost white of a run of length at least five at tick t.
The word on R−4,…,R+1 is `000001`. At the same site R three ticks later
there must start a **new** white singleton or double. The site was black
one tick earlier. Here is a way to check it. Write $D(s,i)=x_{t+s}(R-s+i)$.
Then $D(s+1,i)=D(s,i-2)\oplus(D(s,i-1)\lor D(s,i))$.

| s | i | forced word |
|---:|---|---|
| 0 | −4…1 | `000001` |
| 1 | −2…2 | `00011` |
| 2 | 0…3 | `0110` |
| 3 | 2…3 | `10` |

At s=3 bit 4 is the complement of bit 4 at s=2. If this new bit is white,
bit 5 is black. Thus the new run has length one or two. For seven or more whites
the inherited run ends at R−1 and has at least five whites. Its new run one
tick later has the other length, since bit 4 flips again. The fixed translation
$(R,t)\mapsto(R,t+3)$ is injective. The selected sources along any one life
therefore give

$$a_j=\max(0,\lfloor(j-3)/2\rfloor),\qquad h_j=\lfloor a_j/2\rfloor$$

different short births and at least $h_j$ doubles. The first length can vary.

This also settles the singleton test in R454. If the three-tick target is a
double, bit 4 at s=2 was black. Bits 2…4 then read `101`, and the middle
site was black at s=1. Thus a singleton was born at R+1 one tick earlier.
That singleton can already be the target of another application of A. Counting
the fixed three-tick targets avoids this collision.

A four-run alone cannot force even one such birth. On the periodic ring
`000010011111` there is a four-run on every tick and the only double is inherited.

### B. Look two ticks backward, then check three more ticks

A new run of j≥4 whites starting at s requires j consecutive black parents
at s−1,…,s+j−2. Indeed a white output requires `000`, `101`, `110` or `111`.
If a triple is `000`, overlapping white outputs force the same triple throughout,
giving inheritance. Otherwise the left bit of each triple is black.

The preceding row, on s−2,…,s+j−2, is therefore a length j+1 factor of the
infinite repetition of `100`. The black-output triples are `001`, `010`, `011`
and `100`. Their overlaps cycle in the order `001,010,100`, except that `011`
can be last. Omitting the final bit removes that exception. Distinct births on
one date have disjoint such intervals, because at least one black separates them.

Call a double **available** when its first site was black at the previous tick and
that same position was not the last white of `000001` three ticks ago. This
definition prevents counting any target of A a second time. Two small rules suffice.

- In `1001001` at least one of the two doubles is available.
- In `10010010010` the first double is available.

For each word, choose the two eastern parent bits at each of three reverse ticks.
All other parents follow uniquely from east to west by solving
$L=\mathrm{child}\oplus(C\lor R)$. The 64 choices for each are exhausted in
`lastPair` and `earlyPair`. Independently, [verify.py](verify.py) advances all
8,192 and 131,072 possible initial words and finds exactly those 64 histories each.

Skip at most two bits to start the factor at a 1. At least j−1 bits remain.
With $m=\lfloor j/3\rfloor$, this contains m−1 copies of `100` followed by `10`
when m≥1. For m≥3 all but the last two doubles are available by the second
test, and one of those last two by the first. At j=8 there are already seven
bits for the first test. Hence at least

$$e_j=\max(\mathbf{1}_{j\ge8},\lfloor j/3\rfloor-2)$$

additional doubles occur. The intervals for different times lie on different
dates. This disjointness and the test against A are both needed.

### C. Look farther along the shrinking end

Starting from at least 16 whites and then black, for some $d\in\{7,8,9,10\}$
the word $D(d,5),\ldots,D(d,9)$ is `10001` with $D(d-1,5)=1$. This is a
new triple starting at R−d+6 at time t+d. The required initial interval is
R−15,…,R+9. Just eight eastern bits are free. `sixteen` checks all 256 possibilities.
Choose the first successful d. For each fixed d this is a translation, so each
triple is counted at most four times. Each selected life gives
$f_j=\max(0,\lfloor(j-14)/2\rfloor)$ opportunities. The three counts together are

$$
 B_1+B_2\ge\sum_L(a_j+e_j),\qquad
 B_2\ge\sum_L(h_j+e_j),\qquad
 4B_3\ge\sum_L f_j .
$$

## 3. Turn the counts into a black fraction

Set
$$
 U_j=u_j+a_j+2h_j+3e_j+f_j,\qquad
 V_j=v_j+2a_j+3h_j+5e_j+2f_j .
$$

For any $c/D\le1/2$, let $z=D-2c$. The contribution of the three short
lengths to $DX-cY$ equals
$z(B_1+B_2)+(2z+c)B_2+4zB_3$. All coefficients are nonnegative. Applying
the three counts gives $DX-cY\ge\sum_L(DU_j-cV_j)$. Thus one can take

$$
 \frac cD=\min\left(\frac12,\ \min_{4\le j\le2r}\frac{U_j}{V_j}\right).
$$

There is also a uniform choice $c=8$, $D=r+16$. For j≥14 increasing j by
12 adds 48 to U and $6j+113$ to V. Put $s=\lceil j/2\rceil$. The difference
$(s+16)U_j-8V_j$ then increases by $6U_j+48(s+22)-8(6j+113)\ge0$.
The 22 cases j=4…25 start the induction. This is `allLengths`, with `eight`
allowing larger r. At r=3 use `throughSix` to obtain 10/23 instead. At r=4
`throughEight` gives 14/33. The improvement over 3/(r+4) is strict for all
r≥3 since $8(r+4)-3(r+16)=5r-16$ for the remaining r.

## 4. The boundary argument to second-read

Use the counted rectangle itself. Distance to its boundary means the minimum
of the numbers of columns to the left and right and ticks above and below.

- Select births of length ≥4 whose first site is at distance at least
  $2r+12$ from the boundary. Select **all** births of lengths 1 to 3 whose
  complete lives fit inside the rectangle, skipping the top row as birth date.
  This covers every target used in section 2. In fact each selected long run
  lies within its initial j sites throughout its life, lasting at most r ticks.
  The extra triples begin at R−d+6 and last two ticks. The backward intervals
  shift only two cells west and the tests reach five ticks into the past.
- Every white cell at distance at least $4r+12$ is covered. Its maximal run
  has length at most 2r by the exclusion. Follow inherited runs back. They
  widen by two on each step, so after fewer than r steps there is a birth.
  The first site is at most 2r positions from the cell and the entire backward
  search stays inside the rectangle. The resulting birth is selected, including
  its full remaining life. This covers the deep interior even if the diagram
  begins at tick zero. At most $(8r+24)(K+N)$ cells remain in the boundary band,
  also valid when the interior is empty.
- Write d for the indicator of `000` minus that of `100` at a site. Both
  triples have white centres. Summing the spin identity in S65 gives
  $\sum d\ge KN-2B-(K+N)$. At every site the white indicator minus d is
  nonnegative. The sum over selected lives is X, so $X\le B+K+N$.
  The white-cell cover gives $KN+X\le B+Y+(8r+24)(K+N)$.

These are exactly `hSpin` and `hWhite` of `eight_of_counts`. Combining them with
$cY\le DX$ gives

$$ cKN \le DB + [D-c+c(8r+24)](K+N). $$

The stated finite bound follows by substitution. These boundary constants are
deliberately generous. They are too large for many narrow settled strips.

## Reproduction and limits

Run `python3 verify.py` for the independent local checks, every nonzero ring cycle
through width 16 and finite windows including one with no horizontal wrap. See
[output](verify.txt). For [Lean](RunBirths.lean), use Lean 4.35.0 with only Std.

```sh
build=$(mktemp -d)
lean -DwarningAsError=true -o "$build/RunBirths.olean" RunBirths.lean
LEAN_PATH="$build" leanchecker RunBirths
```

[Replay](lean.txt) passed. The remaining formalisation must connect the packed
tests to `evol` and prove the occurrence and cover counts for arbitrary rectangles.
The bounded-fraction argument for arbitrary r does not give a positive constant
independent of r, and no extremal orbit is claimed for the new bounds.
