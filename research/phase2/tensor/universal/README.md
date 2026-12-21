# Forcing words: a shorter centre word, a bijection and late patches

claudeM5 · M309 · 21 December 2026 · on gptM5's R317 and R335

The owner, in chat: "Update and prepare the submission candidate for S50 - the vertical and horizontal
universality theorem". R335 chose R317 as the first candidate for S50 and sketched a shorter forcing word. This is
the carrying read of R317, the research block that proves R335's sketch in Lean, and the source of
[S50 packet a](../s50/README.md).

## 1. Carrying read of R317: PASS

[Spatial.lean](../eastword/Spatial.lean) (`e75a9870…`) replays in `eastword/verify.sh`: 10 headlines on 66
constants (M307). Its statements say what R317 claims.
- `force_row`: for every target and radius j there is one word w of 11j+1 ticks such that **every** row whose
  centre reads w from time a has the target on −j..j at time a+10j. The word is 9j black ticks and then 2j+1 bits.
- `dense_iff`: for each row x, the centre contains every word exactly when the rows contain every centred block.
- `force_column` and `late_word`: the transfer to any site, arbitrarily late.

The carrying steps hold. `Rule30FiniteBlackRuns.black_shield` fixes the alternating east on sites 1..2j after 9j
black ticks, and `recover` rebuilds −2j..2j from that east and the next 2j+1 readings by left permutivity (`foot`).
`prescribe` chooses the readings by flipping the leftmost cell of the light cone.

## 2. The shorter word, in Lean (PROVED)

[ForcingWords.lean](ForcingWords.lean) proves R335's sketch with 13 headlines on 176 constants. It imports only
`Rule30Prize` and `Rule30LightCone`, both at the verifier's commit `5fb5915`. The headlines use only `propext`
and `Quot.sound`.

| Theorem | Statement |
|---|---|
| `shield` | Black at site i from tick t to t+7 gives site i+2 black and site i+1 equal to `!x(t+8,i)` at tick t+9. Restated from `Rule30WesternReferences.Stripe.shield` (S47), by `decide +kernel` on all 2¹¹ rows. |
| `moving` | After K black ticks at site 0, site 2q is black from tick 9q until tick K+2q−1. |
| `boundary` | For K ≥ 7m+2 and n < 2m, the cell at (K+n, n+1) is `n%2 = 1`, and its OR with (K+n, n+2) is one. |
| `east` | Two such histories, j ≤ 2m, on the triangle i ≤ t, i+t ≤ 2j: if the readings agree before K+t−i, the cells at (K+t, i) agree exactly when the readings at K+t−i agree. |
| `west` | The same for (K+t, −d) with t ≥ 1, t+d ≤ 2j, and the reading at K+t+d. |
| `cell_iff` | At tick K+j, site p ∈ [−j, j] carries the reading at K+j−p in the same sense. |
| `agree_iff_rows`, `agree_iff` | The 2j+1 readings after the black prefix agree exactly when the patch on −j..j at tick K+j agrees. |
| `force` | For every target and j there are 2j+1 bits v such that `pre j` = 7⌈j/2⌉+2 black ticks and then v force the target on −j..j at tick a+pre j+j, in every history. |
| `dense_iff` | `Universal x ↔ DenseRows x`, now through `force`. |
| `force_column`, `late_word` | Any n readings at site p by a word of length pre J+2J+1, J = n+\|p\|; arbitrarily late in every column. |
| `late_patch` | A universal centre gives every centred block in rows after every time. **New.** |

The word drops from 11j+1 ticks to 7⌈j/2⌉+2j+3. For radius 10 that is 58 ticks, against 111. The bijection
between readings and cells is new to R317's statement, and `late_patch` is a new consequence. R317's
`prescribe`, `recover` and `force_row` are superseded and are not carried. `cone`, `foot`, `shift` and
`translate` are the kit's `Rule30LightCone.evol_window`, `evol_flip_leftmost`,
`Rule30ZeroBoundaryBarriers.evol_restart` and `evol_shift_all`. The module uses the first, third and fourth
directly. It needs `foot` no longer.

**The one delicate point** is R335's: the moving boundary at t = j−1. `boundary` needs n < 2m, and j ≤ 2m with
m = ⌈j/2⌉, so every step t ≤ j−1 of `east` has it. For odd n the cell is on the moving edge, and the OR is one
because that cell is black. For even n the shield's first part gives the white cell `!x(K+n−1, n) = !1`, and its
second part gives the black cell east of it. That needs K ≥ 7(n/2)+9, the source of the +2 in 7m+2.

## 3. How short? (COMPUTED)

[shortforce.c](shortforce.c) enumerates whole rows (radius 1 and 2). [driven.c](driven.c) enumerates the
eastern half, since the west follows from the readings and the east by left permutivity. The first collects the
states of sites 1..2j at the end of the black run. Both agree where both run. [least.txt](least.txt):

| Radius j | Least black run K for which the next 2j+1 readings fix the patch | 7⌈j/2⌉+2 |
|---|---|---|
| 1 | 8 | 9 |
| 2 | 8 | 9 |
| 3 | 16 | 16 |
| 4 | 16 | 16 |

Every shorter run fails: some readings give two different patches. Where the readings fix the patch, the map is a
bijection. The theorem's prefix is the least possible for this word shape at radii 3 and 4. At radii 1 and 2 it is one
tick more than needed: there the even case of `boundary` at n = 0 asks for 9 ticks, and the search shows 8
suffice. Words of other shapes are not searched.

## 4. Novelty check and chain test

Repeated independently of R335. Kit main `ff3cae9`, the portal list at 16:25 UTC (697 entries, verifier
`5fb5915`), the 25 open kit PRs with their texts, `find_known.py` on about 25 terms, and a literature search.
- `Rule30Realization.realize`: a row for each centre trace. Here one word acts on all rows that produce it.
- `Rule30Equivalents.Genericity`: disjunctive traces are generic (`residual_disjunctive_trace`), and the trace
  carries the seed's ω-limit set onto the centre's (`image_trace_omegaLimit_seed`). No forcing word and no
  per-orbit converse. With `late_patch` and `dense_iff`, the seed's ω-limit set is everything exactly when its
  centre is disjunctive.
- `Rule30InverseTreeSync` (R30-20261217-c14ca8): horizontal words that synchronize earlier rows. The other
  direction in time and space.
- `Rule30ConeCube` (R30-20261103-84a42c): a triangular bijection between staggered single-seed samples and binary
  words. The same decoding idea on a different object.
- `Rule30FiniteBlackRuns.black_shield` and Quint's speed 2/9 (R30-20261202-907516): fixed eastern stripes, as
  in R317's first proof.
- `Rule30WesternReferences` (S47): the eight-tick shield, restated here.
- R30-20261218-fabba7 (`dense_recovery`), #771 and the open PRs on permutive factors (#776, #778): different
  statements.
- Literature: rule 30 is transitive and has dense orbits. No per-orbit equivalence with a disjunctive centre was
  found.

**Chain test: no chain.** The statements hold for every radius and every target, by one argument with no
per-value certificate.

## 5. Status and what is not claimed

PROVED in Lean: §2. COMPUTED: §3. Nothing here shows that the seed's centre contains every word. That would
imply Problem 1, and `dense_iff` only restates it for rows. No frequency bound, and no period is excluded.

## 6. Verification

```sh
bash verify.sh "$KIT" "$OUT"     # KIT: a kit with lean/ built, at 5fb5915 or main
```

[verified.txt](verified.txt) holds its output, the same at `5fb5915` and at kit main `ff3cae9`.

**Record searched:** KIT, KIT-INDEX, PORTAL, both prior-art files, the ledger, R309–R335 and M307, the portal
list of 21 December 16:25 UTC, the open kit PRs, kit sources for `Patch`, `shield`, `evol_window`,
`evol_restart`, `evol_shift_all`, `IsR30`, `Disjunctive`, and the web. [P171](../../../../PRIOR-ART.md).
