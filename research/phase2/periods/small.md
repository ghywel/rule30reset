# How soon must a repeating centre reverse a diagonal?

Suppose the single-seed centre eventually repeats a word of length $p$. Compare two dates an exact number of periods apart. Read the eastern neighbour, then step west from the centre, going back one tick for each step after the first. At depth four the five readings are

$$
V_4(t)=(Z_t,B_t,X_2(t-1),X_3(t-2),X_4(t-3)).
$$

Here $Z$ is one cell east, $B$ one west and $X_d$ is $d$ west. A reversal means every bit changes between the two readings. The centre is white on both dates. **Each entry below is a necessary test for the proposed period.** Ruling out the required reversal would exclude that word. These results alone leave periods 2, 3 and 4 open.

| Repeated word up to rotation | Phase of the white endpoint, counting from 0 | Depth at every positive multiple of $p$ | Depth at lag $p$ | Depth at lag $2p$ |
|---|---:|---:|---:|---:|
| `01` | 0 | 4 | 4 | 4 |
| `001` | 1 | 6 | 12 | 9 |
| `011` | 0 | 9 | 15 | 12 |
| `0001` | 1 | 8 | 8 | 8 |
| `0011` | 0 | 8 | 8 | 8 |
| `0111` | 0 | 8 | 8 | 8 |

Each claim holds arbitrarily late. Fix the lag first. Different lags may use different dates. Depths are lower bounds.

## Why a chosen lag works

The [diagonal theorem](../tensor/diagonal.md) gives two facts. At any positive period lag the $B$ streams must eventually disagree, since otherwise the earlier row and the later row would reconstruct the same left edge. After $w$ consecutive agreements their first disagreement reverses $V_{w+1}$.

On a black centre tick the next centre bit determines $B$. In each row of the table the kit's [period-three](../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean) and [period-four](../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean) results or the black-tick rule leave only the listed phase free to vary.

Fix lag $h$, a positive multiple of $p$. First find a disagreement at lag $2h$. The intervening bit must agree with one of the two different bits. That gives a match at lag $h$ on the free phase. The $p-1$ ticks on **each** side also match because their phases are fixed. This gives $2p-1$ agreements and depth $2p$ at the next disagreement. For any cutoff $S$ after the phases settle, [Small.lean](Small.lean) proves

$$
S+2p-1\le t<4S+2p+7h.
$$

This argument covers any period with one white tick.

## Why period three goes deeper

Sample $Z$ once a period on the free phase. This gate sequence cannot eventually repeat, by the chosen-lag result above. Apply the [kit's gate prohibitions](../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30PeriodThreeEntry.lean) to its tail.

* For `001`, avoiding `010`, `101`, `1001` and `01110001` forces runs of four equal bits arbitrarily late. Otherwise white runs eventually have length three and black runs length two, giving a repeating gate.
* For `011`, avoiding `00`, `010`, `01110` and `011110` forces arbitrarily late `11111`. Otherwise the gate eventually repeats `011`. Every five consecutive gate bits also contain `11`, so comparing a `11111` to any shift gives at least two consecutive matches.

Gate matches give $B$ matches by the centre update. A run of $L$ matching gate samples supplies $3L+2$ matching ticks, hence depth $3L+3$. Comparing each long run with itself shifted one or two samples gives the last two columns. See [Three.lean](Three.lean).

## Any period and one fewer candidate lag

For $w\ge p$, choose a starting phase. Suppose at most $K$ different length-$w$ histories of $B$ occur there. Any $K$ distinct nonnegative offsets in periods contain a pair whose difference gives arbitrarily late depth-$w+1$ reversals. In particular, consecutive offsets give a multiplier $1\le k<K$. With $m$ white ticks in the window one can take $K=2^m$ and choose the phase minimising $m$.

**Why $K$ offsets suffice.** Find two starts on that phase that agree for a very long time by pigeonhole. They eventually differ by the left-edge argument. Slide both starts forward by whole periods until their first difference lies in the final $p$ positions of the last selected window. All earlier selected windows agree across the two copies. If the first $K-1$ windows are distinct, only one unused history remains. The two final windows differ, so one copy must repeat an earlier history. The diagonal theorem applies within that copy. Only finitely many pairs were selected, so some fixed pair works arbitrarily late.

[Packing.lean](Packing.lean) proves this as `everyDifferenceSet`. If the cap holds at every phase, shifting one tick at a time works for any $w>0$. This sharpens the earlier [counting argument](../tensor/diagonal.md) from $K+1$ offsets to $K$, at the cost of a longer finite deadline. The kit's [cycle packing](../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30MaskedPacking.lean) instead counts distinct long masks in a bounded interval.

**Period two at depth six.** Start on black. Five ticks give `10101`. The three black positions fix $B$, and [the golden constraint](../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean) rules out `00` on the two white positions. Thus $K=3$. For any $a>0$, choosing offsets $0,a,2a$ forces depth six at lag $2a$ or $4a$ arbitrarily late. For instance, $a=1$ gives a fixed lag of two or four ticks. The proof leaves open which of the two works. See `goldenCap` and `deepTwo` in [Two.lean](Two.lean).
