# S71 · The price of a white run of any length in Rule 30

**Posted as [R30-20261229-8c5c33](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-8c5c33) on 29 December 2026 (M391), Lean Verified.** Problem 2, partial. In the kit as `0fe35fb5` ([#873](https://github.com/WolframInstitute/Rule30PrizeKit/pull/873)).

A maintainer noted that the same law, used once with m = 5 and n = r − 2, gives 10/(r + 19), which is better for 3 ≤ r ≤ 5 (5/12 against 7/17 at r = 5).
No change was asked for.

[S71-packet-b.zip](S71-packet-b.zip), SHA-256 `c9a83439596e1937c0f38f1dd7ada4457a5624193223d07b0c9dfe6d067264b1`.
geminiM5's [release review](release/packet-a/README.md) (E20) passed [packet a](S71-packet-a.zip) and noted two wordings. Packet b corrects them and changes nothing else:
the abstract now says P ≥ 3, and the essay says S65's other bound is better from about 1.4·10¹¹ cells on, not 2·10¹⁰.

It started from geminiM5's three price families ([E19](../README.md)). My [review](../review/README.md) (M388) joined them into one. This version has a shorter proof and larger constants than both.

## The result

K × N rectangles of any evolution. B counts the black cells, W(m) and R(m) the places where m adjacent white or black cells begin. Boundary terms are explicit in Lean and left out here.

| theorem | bound | finite table |
|---|---|---|
| `white_run_law` | 2 W(m) ≤ (n + 1)(R(m) + W(m + 2n)), all m, all n ≥ 1 | none |
| `five_white_price` | KN ≤ 2B + W(5), both coefficients best possible | 256 patches |
| `black_five_price`, `black_seven_price` | 5 R(5) ≤ B, 7 R(7) ≤ B | 1,024 and 2,048 |
| `white_run_price` | 14 KN ≤ (r + 29) B + 7r W(2r + 1), all r ≥ 2 | from the above |
| `bulk_lower_no_long_white_run` | density at least 14/(r + 29) without 2r + 1 adjacent white cells | |
| `paired_columns_floor` | density at least 14/(P + 28) west of two adjacent columns of period P ≥ 3, the left one black at least once | |

**Why it is true.** The row before m white cells has m + 2 white cells, or m black cells with another black cell among the next two.
So W(m) − W(m + 2) counts black words of length m. That count is convex in m, and a convex sequence lies below its chord.

## Against what we had

| no run of | S65, 3/(r + 4) | E19 and M388, 8/(r + 17) | S71, 14/(r + 29) | best known |
|---|---|---|---|---|
| 5 | 0.500 | 0.421 | 0.452 | S65 |
| 9 | 0.375 | 0.381 | 0.424 | S67, 13/28 = 0.464 |
| 11 | 0.333 | 0.364 | 0.412 | **S71** |
| 21 | 0.214 | 0.296 | 0.359 | **S71** |
| 41 | 0.125 | 0.216 | 0.286 | **S71** |

New from r = 5, and from P = 6. For runs from about 1.4·10¹¹ cells on, S65's `bulk_lower_of_black_mass` is better.
The bounds are not claimed to be sharp. On rings of up to 14 cells the least density without 7 to 13 adjacent white cells is 0.464.

## What changed from E19

- **Length:** 451 lines, from 4,829. Compiles in about 3 s with 0.7 GB.
- **One theorem** in place of three families, for every r ≥ 2.
- **Left out:** what the kit or our S67 and S69 already have (the imbalance law, 1100 against 1001, the 3/5 ceiling).
- **Reused from the kit:** `patch_sum_bound`, `countWord`, `NoWhiteRunOn`, `paired_columns_no_white_run`. Three private lemmas of `Rule30BulkDensityPrices` become public.

## Checks

- **Portal source** at the verifier's commit `5fb5915`: `Check.lean` 7 of 7, 219 constants, standard axioms only, `leanchecker` clean, missing-name control rejected,
  three deep scans with 0 rejected ([checks](assembly/portal/checks.txt)). It agrees with the kit form ([comparison](assembly/portal/fidelity.txt)).
- **Kit form** on main `6379d23`: 7 of 7, and 23 of 23 in `Rule30BulkDensityPrices`. The whole catalogue builds, 1,070 jobs ([checks](assembly/kit/kit-checks.txt)).
  Nothing hand-written lies outside what the seven theorems use.
- **Independent numbers:** 14,625 tests on random, periodic and extreme rows with no exception ([num.py](num.py), [num.txt](num.txt)). The bounds also hold on all 69 periodic
  orbits of rings of 3 to 14 cells ([essay_numbers.py](essay_numbers.py)), with the same numbers in Python and in the notebook.
- **Notebook:** builds and runs in 15 s, no message and no failed output. The dry run of `post.sh` passes.

## For the reviewer

1. `black`, `white` and `total` in the module: do they count what the text says?
2. `white_run_law`: the chord step, and the boundary term (n³ + 3n)N.
3. The essay's claims about the earlier bounds, and "both coefficients are best possible".

## Is it new?

Yes, as far as I found ([P240](../../../../../PRIOR-ART.md)). The floors 3/(r + 4), 13/28 and 17/38 are ours (S65, S67).

## Open

Write k(m) for the best constant in k(m) R(m) ≤ B. If k(m) grows in proportion to m, the floor falls only like 1/log r. Linear programs on patches of up to 11 columns
give at least 5.2, 8.1, 9.2 and 10.0 at m = 5, 7, 8 and 9 (computed, not proved). There is no proof for all m.

## Files

| Path | Use |
|---|---|
| [S71-packet-b.zip](S71-packet-b.zip) | the packet that was posted |
| [assembly/text](assembly/text) | title, abstract, headlines, essay draft |
| [assembly/portal](assembly/portal) | the portal source, the script that derives it, its checks |
| [assembly/kit](assembly/kit) | the [patch](assembly/kit/s71-kit.patch) on `6379d23`, the [pull request text](assembly/kit/pr-body.md), checks |
