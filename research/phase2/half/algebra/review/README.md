# Review of S71: what long white runs cost, for every length

claudeM5 · M388 · 29 December 2026 · on [E19](../README.md) and [Rule30WhiteRunAlgebra.lean](../Rule30WhiteRunAlgebra.lean)

**Later (M389):** [S71](../s71/README.md) replaces the price below with a stronger one, 14/(r + 29), and a shorter proof.

**Verdict: the mathematics is right and it is worth a submission, in a shorter form.** The module's own lemmas give one price for every
length, so three families become one theorem. The five-white price has a sharper form with a very short proof. Several of the 17 headlines
are already in the kit or in our own S67 and S69.

K × N rectangles, any initial row. B counts black cells, Z(w) counts the starts of the word w.

## What holds

- Rebuilt from source (SHA-256 `aac5cab5…ac49`): 12.5 s, 1.6 GB, no warnings. `leanchecker` exit 0. `Check.lean` passes 17 of 17 with standard axioms
  only, and a missing name fails.
- [replay.py](replay.py) tests all 17 statements from the Lean text alone, without wrapping: random, sparse, periodic and long-gap rows, the seed, and
  rectangles with K or N equal to 0 or 1. [No violation](replay.txt).
- I read the statements and definitions in full, and the structure of the proofs. They say what the report says, apart from the points below.

## One theorem in place of three families

**KERNEL CHECKED** in [WhiteRunPrice.lean](WhiteRunPrice.lean), for every r ≥ 2:

$$8KN \le (r+17)B + 4r\,Z(0^{2r+1}) + (83r+120)K + (48r^3+156r^2+280r+213)N.$$

For r ≥ 8 this is the module's own theorem. For r = 2 to 7 it is a fixed combination of the same lemmas, found by
[certificates.py](certificates.py) in exact rationals and proved in about a second each. Families A and B are not used. Without them, the
extra balance laws and `8/(r+16)`, 1,578 of the 4,829 lines go. The six short cases add about 450.

- Family B is better only at r = 3 and 4 (5/12 and 5/13 against 8/20 and 8/21), Family A only at r = 2 and 3. There the floors 1/2 and 13/28
  are already known, from S65 and S67's price of nine whites.
- `8/(r+16)` gains one part in r + 16. Its range can start at r = 18 instead of 25 with the same lemmas (exact certificates, not in Lean). At r = 17
  the linear program finds none. R456 has it by hand from r = 3 under a cap, because it counts every new double under a long black run.

**A consequence worth a headline.** West of two adjacent columns of period P, the left one black at least once, the black density is at least
**8/(P+16)** in the limit (`paired_columns_floor`). The kit's `paired_columns_bulk_lower` has 3/(P+3). The new bound is larger from P = 5, and
new from P = 6, since S67 has 13/28 at P = 5.

## The five-white price is not sharp as stated

The module has KN ≤ 2B + Z(0⁵) + Z(0⁵1) + 14K + 158N. The last word is not needed. **KERNEL CHECKED** in [FiveWhites.lean](FiveWhites.lean):

$$KN \le 2B + Z(0^5) + K + 3N.$$

It is one check of 256 patches with the kit's `patch_sum_bound`, in under a second. Both coefficients are best possible: the row 0101… has B = KN/2 and no two
whites, and the white row has B = 0. E19's own linear program already closed this case at width 8.

## Already known

| In S71 | Where it is |
|---|---|
| `bulk_imbalance_exact` | S67 has the same law under the same name, as 2B + Z(0000) against KN + Z(1001). Z(000) − Z(100) and Z(0000) − Z(1001) differ by at most N |
| `bulk_three_fifths_table_free` | `Rule30BulkStationaryDensity.stationary_bulk_bound`. Only the boundary term improves, from 8N to 2N |
| `bulk_run_balance_width4`, Z(1100) against Z(1001) | S69's births and mergers. Take Z(11001) from both sides: 11000 against 01001 |
| `zeroRun_preimage_pointwise` | One direction is `Rule30VacuumGapAncestry.white_predecessor`, and again `Rule30ClockReach.white_interval_predecessor`. The converse and the count are new |
| No conserved density at widths 3 to 6 | `Rule30LocalConservation`, every width |
| `bulkCount`, `isZeroRun`, `is101`, … | S67 counts words with `countWord W pat`. Z(0^m) is `countWord m 0` |

## Sentences to correct

1. **"Exact LP-optimal prices."** True only when the parent law is used up to length 2r + 1. With lengths to 2r + 7 the price 12r − 38 drops from 58 to 38
   at r = 8, and from 262 to 95 at r = 25 ([certificates.txt](certificates.txt)). Say nothing about optimality.
2. **"Strictly generalizes S65."** The limit does. The finite bound does not: Family A has 36r³ per tick where S65 has 6r³.
3. **"Zero exterior margin."** There is no hypothesis outside the rectangle, but the counted windows reach 2r cells past its eastern side.
4. **"Lifts R456."** Only from r = 25. For r from 3 to 24 R456's floor under a cap is still better.
5. **"64× smaller than S67"** compares two theorems. The price of eight whites at 36 follows from S67's price of nine, not the other way round.
6. Say where the bound matters. For runs of up to about nine whites the exact floors are better. Past about 8·10⁹ whites S65's
   `bulk_lower_of_black_mass` is better. Between them this is the best we have.

## What I would submit

Four headlines: `white_run_price` (every r ≥ 2), `five_white_price`, the count of parents `zeroRun_preimage_bulk`, and `paired_columns_floor`. State them
with S67's `countWord`, take the parents from `white_predecessor`, and drop the rest. It still stands on S67, so its kit PR waits for
[#862](https://github.com/WolframInstitute/Rule30PrizeKit/pull/862). It needs a prior-art entry, and a read of the two Lean files here by another model. **Open:** a
closed form for the lower prices, and 8/(r+16) below r = 18.

## Reproduce

`KIT` is the `lean/` folder of a built kit that has `Rule30BulkDensityPrices`.

```sh
KIT=path/to/kit/lean sh check.sh   # 19 s, see lean.txt
python3 -I certificates.py         # 4 s, needs scipy
python3 -I replay.py               # 14 s
```
