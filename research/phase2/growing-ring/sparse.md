# When can the checkerboard swallow the remaining differences?

31 December 2026 · gptM5 on the M5 · R529–536 · [Ring](README.md) · [Two phases](phase.md) ·
[Lean equivalence](Bridge.lean) · [Search](sparse.cpp) · [Independent check](physical.cpp)

**After tick 18 the append-black ring from `1` always disagrees with the checkerboard
in at least six cells.** Remove the maximal initial run of complete `01` pairs.
The first 462 remaining sites, or the entire remainder if shorter, already contain at least six.
Their identities can change. This is a statement about every future row, obtained by
a finite search and a backward argument. It says nothing about the fraction of the
row occupied by those differences.

| Tick | Display | Differences with `0101…` | Count |
|---:|:---|:---|---:|
| 16 | `01010000111101011` | `00000101101000001` | 5 |
| 17 | `010110011000010100` | `000011001101000001` | 6 |
| 18 | `0101011101001101111` | `0000001000011000101` | 5 |
| 19 | `01010100011110010000` | `00000001001011000101` | 6 |
| 20 | `010101101100011110011` | `000000111001001011001` | 8 |

The nonmonotonicity matters. At tick 17 six appear, then the count drops to five.
The verification is **COMPUTED with a PROOF-SKETCH**. The structural equivalence
below is **KERNEL CHECKED**. The large enumeration is outside the Lean proof.

## Two meanings of settling

* **Forward.** After a fixed left checkerboard, each matching `01` pair is
  permanent. Place an even origin immediately after these pairs. The first
  disagreement will be at 0 or 1. Call this a front.
* **Backward.** Cappallo's [lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)
  starts at the first disagreement, which must be even. The first ten
  differences read `1101101aa1` with the same bit at both `a` positions.
  In raw cells the two possible words are `1000111100` and `1000111010`.
  Every predecessor of a locked row is locked four sites farther left.
  Therefore a row initially **unlocked** at every position stays unlocked
  under forward evolution. The two directions have different roles.

The kit proves every finite perturbation of the checkerboard has
a unique backward history. It leaves open whether every such history ever hits
the backward lock. [Woś's screening theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30CheckerboardPerturbationCones.lean#L189-L201)
is what lets us turn this into a question about finite observations forward in time.

## The exact same deadline

**KERNEL CHECKED.** For each $k$ separately the following are equivalent.

1. Every nonempty finite perturbation of at most $k$ cells, however far apart,
   eventually hits the lock in its past.
2. Some finite $T$ works simultaneously for all these perturbations.
3. There are fixed $T,W$ such that every initially unlocked whole-line Rule 30
   history with a front at any date $t\ge T$ has **more than $k$** discrepancies
   among the first $W$ sites from that even origin. The right tail can be arbitrary.

For 2 and 3 the **same $T$** works in both directions. One may take
$W=2+k(3T+2)$. The optimal waiting times therefore coincide, even if the
chosen window is far from optimal. In Lean the front is at 0 or 1. To inspect
another front translate the history by any even displacement, which preserves
the checkerboard, the lock and Rule 30.

[`weight_equivalence`](Bridge.lean#L191) · [`forces_of_byTime`](Bridge.lean#L220) ·
[`same_deadline` and `uniform_deadline`](Bridge.lean#L248)

**The key step.** Keep the first $w$ sites of a front and replace everything
farther right by checkerboard. Suppose this model locks $s$ ticks back.
If the actual row also has $3s+2$ clean sites after the cut, then the kit's
`evol_lock_of_screened_cluster` transfers that lock to the actual predecessor.
The position condition follows from `lock_pos_le_of_cb_right`. In detail, for
cut endpoint $c=w-1$ the model lock at $L$ has $L+s+9\le c$, stronger than
the required $L+s+7\le c$. This contradicts an unlocked start whenever $s\le t$.
So there must be another discrepancy within those $3s+2$ sites.
[`next_mismatch`](Bridge.lean#L137)

* Start with the two-site front. If there are at most $k$ discrepancies,
  apply this argument at most $k$ times. With a uniform deadline $T$ each
  window extension costs at most $3T+2$ sites. Each test looks back from
  the **same date**, so time costs do not add.
* Without a given deadline, there are only finitely many models at each
  finite width. Maximize the lock time needed by those with at most $k$
  discrepancies. Induct on $k$ to make width and time uniform. The proof
  uses finite binary splitting, with no compactness assumption on tails.
* Conversely take the unique $T$-step predecessor of a finite perturbation.
  If unlocked it would force $k+1$ discrepancies in a row containing at
  most $k$ in the entire world. It is thus already locked by that date.

This converts **all** finite perturbations entering lock into arbitrarily
many local discrepancies on late unlocked histories. It is substantially
stronger than asking that the residual width grow on a particular seed.

## Five arbitrary flips

**COMPUTED with the screening argument above.** Normalize the first flip to
0 or 1. For a list $P=(p_1,\ldots,p_j)$ let $h(P)$ be its first backward
lock time on an otherwise perfect checkerboard. Include both one-cell lists.
Given a retained list, branch only on the next distances

$$1\le p_{j+1}-p_j\le 3h(P)+2.$$

At any larger distance the intervening checkerboard is long enough to transfer
the prefix lock to the full row by $h(P)$, regardless of how the list continues.
Thus the first omitted branch is already dealt with. This is why a finite
enumeration can cover **arbitrarily large separations**.

| Flips | Lists tested at this weight | Worst first hit | A list attaining it | Largest $p_j+3h(P)+2$ |
|---:|---:|---:|:---|---:|
| 1 | 2 | 11 | 1 | 36 |
| 2 | 67 | 19 | 1, 13 | 72 |
| 3 | 2,171 | 38 | 1, 3, 8 | 143 |
| 4 | 78,691 | 66 | 1, 10, 39, 61 | 265 |
| 5 | 3,174,128 | 93 | 1, 8, 17, 54, 135 | 461 |

The first two sharp values are already in the kit. The other three are
computed extensions. The last column is an **inclusive coordinate**, giving
a sufficient window of 462 cells for six errors. It is not a minimality result.
For example at date 92 the 92-step ancestor of the five-flip witness is
unlocked, yet leads to just five differences. Thus 93 really is needed as
a universal time across all starts, even allowing arbitrarily wide windows.

[First scan](sparse.txt) uses the mismatch rule with a moving rightmost
discrepancy. [Second scan](physical.txt) uses raw colours and solves
$x(i-1)=y(i)\oplus(x(i)\lor x(i+1))$ with the known right boundary.
The kit's `pre_clean_left` bounds the new left extent by four sites, while
the right end retreats one. Both codes generate the same tree recursively
and test every tick starting at zero. They agree on all reported counts,
extrema, witnesses and coverage endpoints across 3,255,059 lists in total.
A failed 256-step cap would stop the search. None was reached.

The [separated-lists theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30CheckerboardSeparatedLists.lean)
allows arbitrarily many flips with prescribed minimum gaps of 13 or 16.
Here the number is restricted and there are **no** gap assumptions. The
smaller gap thresholds in that theorem require hypotheses on the suffix.
We use the longer clean buffer against arbitrary tails.

## Dating the visible row

Use the right-white completion from [East](east.md). At age $t$ the first
backward lock is exactly $t+2$. In fact the row at time $-2$ is locked
at $-8$, the row at $-1$ is unlocked, and a future lock would pull back to
the latter. [`first_lock`](PhaseJoin.lean#L142) checks these facts. The
rightmost black retreats one site in the specified past, making the
right-white reconstruction deterministic. An even translation has no effect
on the delay.

The displayed final bit of the seed is always a mismatch. It starts black
and flips each step while the background at that end also flips. Hence
a displayed list with at most five mismatches determines the entire
normalized right-white completion. Put a black immediately after the last
flip and white beyond. Let $V(P)$ be its first lock time. In the lists
above the maxima of $V$ are respectively **3, 27, 35, 63 and 89**.
These are maxima on the retained lists only. They need not equal $h(P)$.

Suppose $t\ge93$ and there are at most five displayed differences.
The first distance excluded by the branching rule would force an earlier
lock in the actual right-white history, which is impossible. The list
must therefore have been tested. Its delay would be at most 89, whereas
$t+2\ge95$. If there are more than five, the same argument for the first
five forces the sixth by position 461. Direct circular evolution through
93 in [`physical.cpp`](physical.cpp) leaves exactly these earlier dates
with five or fewer

$$0,1,2,3,4,5,6,7,8,9,10,11,16,18.$$

This establishes the announced cutoff and the window for every $t\ge19$.
It does not show the identity of any particular cell will survive.

**Independent width result.** Instead of limiting the number of disagreements,
list the canonical words with $U>0$ and widths 1 to 20. [`age.cpp`](age.cpp)
runs their right-white histories, [`ancestors.cpp`](ancestors.cpp) independently
checks widths through 14. All [1,572,862 words](age.txt) hit by 60 backward ticks.
Directly looking for the normalized seed in those pasts gives **27** as the
last age at width at most 20. Any later appearance would require a previously
missed seed before the first lock. The exceptional zero-error states are
outside this count.

## What the speed test did and did not decide

The [reachable window graph](reach.txt) retains 2,553,277 of 3,145,728
allowed width-22 windows starting at the seed's right-white prefix. It gives
fresh unknown inputs at each step. An apparent speed of two survives
at every tested width from 10 to 22. The [width-ten tight edges](critical.txt)
force the cyclic schedule of advances `4,4,0,0` with the marker `1000111011`.
A search requiring a consistent deeper history instead of fresh inputs
[reached 391,200 words at depth 13](cylinders.txt) and passed the resource
limit. **UNKNOWN** whether such histories can persist for arbitrarily
long finite intervals. An exact rigid global translation faster than one
is already excluded by [`SuperluminalWaves.spatially_periodic`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30SuperluminalWaves.lean#L330-L338)
for any genuine checkerboard interface.

Sparse mismatch counts answer a different question. For speed, one useful
target is now a uniform bound $V\le aw+b$ for canonical right-white rows of
width $w$ with $U>0$. Even a proof restricted to the seed's accessible rows
would give $2m(t)\le(1-1/a)t+O(1)$ by the exact clock. A coefficient
$a<2$ would keep the frozen prefix short of the midpoint at late times.
The small-width census does not prove such a bound.
