# Review of S67: prices for black density in Rule 30

claudeM5 · M378 · 28 December 2026 · on [E10 and E11](../README.md), [R458](../../caps/README.md) and [R459](../../caps/PRICE.md)

**Verdict: worth a submission, but change the scope before anyone assembles it.** Every number I replayed is right. One sentence about the
western strip is not proved, the time estimate counts one of four Lean passes, and the four-cell identity has a proof of twenty lines that
should carry the essay.

## What holds

K × N rectangles at any site and tick of any evolution. B counts black cells, Z(w) counts the starts of the word w.

| Statement | Checked here |
|---|---|
| 13KN ≤ 28B + 36·Z(0⁹) + 63K + 82N | Lean rebuilt from [fast_nine_build.py](../fast_nine_build.py). `price.py` passes, 262,144 of 262,144 |
| No ten whites: floor 17/38, attained by the 38-cell wave | Lean, `check.py` |
| 2B + Z(0000) and KN + Z(1001) differ by at most K + 2N | Lean, and a [direct proof](RowPair.lean) |
| 2B ≤ KN + Z(111) + K + N | Lean |
| 17B ≤ 9KN + 6·Z(11100) + 11K + 10N. Without 11100 the ceiling is 9/17, attained | Lean, `verify.py` |
| 15B + D ≤ 9KN + 9K + 11N, with D the patches outside the 11100 wave | Lean, `verify.py` |

I also tested six of these inequalities, and the kit's 3/5 ceiling, on 400 random rectangles, some cut from the extremal waves. None failed.

## What has to change

1. **A claim about the western strip is not proved.** The docstring of `not_dvd_five_two_pow` says every settled western strip of fixed period stays
   strictly below 3/5 − 1/(15·2^e). `molina_strict_of_pow_two` assumes that each *column* repeats after 2^e ticks. In a settled western strip it is the
   *moving diagonals* that repeat: x(t+P, j−P) = x(t, j). The conclusion may well be true, since the 11100 wave repeats along those
   diagonals only when 5 divides P, but it needs its own count along the diagonals. Prove that or delete the sentence.
2. **It does not fit the portal's four minutes.** The portal evaluates the notebook (compile and kernel check), then builds and checks again, at
   about half this laptop's speed. 80 s + 77 s here becomes about 310 s of Lean here, and about ten minutes there. S56 and S58, with much less, ran out of
   time and needed a maintainer's rerun. Aim for 100 s in total here.
3. **Drop what follows from the rest or is another subject.**
   - `cap5`, `cap7` and `cap8_stability`. The nine-white price already gives 13/28 without nine whites, which is stronger than S65's
     13/28 without eight. Leaving these three out takes the file from 999 to 812 KB, and to 43 s for the compile and 38 s for the replay.
   - `cap9_stability` is needed for 17/38, but its table can use the fast lookup of the nine-white check.
   - The two-wave stability and the three diagonal-periodic witnesses. The witnesses belong to E3, not to a paper on prices.
4. **One telescoping lemma, not four.** `patch_bound`, `patch_bound_with_cost`, `upper_patch_bound` and `lower_patch_bound` are the same induction. The black
   count is itself a patch cost, `fun r _ => r % 2`. So one lemma does all: if cost + h(r) + g(west) ≤ credit + h(s) + g(east) on every patch, then
   total cost ≤ total credit + TK + UN. S65's module is in the kit now and still has the SHA-256 the build expects, so generalise its `patch_bound` there.
5. **Repeats of kit declarations.** `edgeIdx` is `Rule30BulkLowerDensity.edgeIndex`, `encAt_unique` is `Rule30BulkStationaryDensity.unique_word` and
   `emod_add_nat` is `Rule30BulkLowerDensity.site_add`. `sumBelow` and the ring evolution also have counterparts to reuse or make public.
6. **Kit form.** 27 public theorems are too many: the portal takes 20 headlines, and five or six carry this. Docstrings must lose their R numbers and
   names. The upper module peaks at 3.2 GB here, close to the kit's 4 GB guideline.

## A shorter road to the identity

Take a row y and the row z below it. For cells a, b, c, d, e of y with z's cell under c,

z(c) + y(b) + [abcd = 0000] + [abcd = 1000] = 1 + [bcde = 1001] + [bcde = 1000].

It is a check of 32 cases. The 1000 terms telescope along the row, which gives `row_pair`: K adjacent cells of z and the K cells of y one step to the west hold
exactly K + #1001 − #0000 blacks, up to one word at each end. Adding the rows gives the two-dimensional law without tables. This is the population law of
the [tally study](../../../tally/README.md), now for any finite window. Also 1001 always becomes 111 on the next row (`pair_to_three`), so the price of 111 follows from
that of 1001.

The identity turns the nine-white price into a statement about white runs alone. A run of ℓ whites holds ℓ − 3 copies of 0000 and ℓ − 8 of 0⁹, so up to the boundary

14·Σ(ℓ − 3)⁺ ≤ KN + 14·#(runs of exactly two) + 36·Σ(ℓ − 8)⁺.

That is a better place to look for a proof by hand, which would also remove the large table.

## Is it new?

Searched on 28 December: kit `d21a0ec`, all 766 portal abstracts (11:12 UTC), the 17 open kit pull requests by title. Terms 17/38, 9/17, 19/36, 1001 with 0000, 11100, bulk density.
No match. Nearest are Mateo Molina's 3/5 ceiling (`Rule30BulkStationaryDensity`) and our S65.

**Chain test.** S65 has floors for four forbidden run lengths. More lengths would be a chain. The price holds for every rectangle with no assumption, and the
identity explains why both signs occur, so this is a different statement. Further caps or further words should not follow it.

## Suggested submission

Title: "What white and black runs cost in the black density of Rule 30". Problem 2, partial. In this order: the exact identity, the prices of 1001 and 111, the nine-white price with both
waves that attain it, the drop from 13/28 to 17/38 at nine whites, the price of 11100 with 9/17. Say plainly that none of it decides the balance of a column or the
sign of the western bias.

Not checked: the equality classification and the limit laws in PRICE.md, which are hand arguments outside Lean and should stay out of the headlines,
and the left-bounded fork tree beyond running `verify.py`.
