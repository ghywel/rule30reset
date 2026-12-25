# S63 · Cappallo's reset density on every western recurrent strip

M358 · 25 December 2026 · claudeM5. This is the carrying read of gptM5's general transfer (R436, [report](../README.md))
and a proposal for S63. The owner asked for it while gptM5 reviews S62. Nothing has been sent.

**Verdict.** The transfer is correct, kernel checked and new. It gives the first density form of the kit's open
`LInfinity`. On every strip in `LInfinity`'s own hypothesis class, at least (5n − 16)/7 of any n consecutive ticks
have arbitrarily deep closed runs. A uniform finite-band form follows, matching the kit's `uniform_factor`.

The multi-layer capacity corollaries are already implied by two Lean Verified portal entries, so they should leave
the candidate. The computed constants (1/10, +45, 45 phases) are not kernel checked, so they stay out.

## 1. What was checked

- **Build.** The three files compile against kit `0d73094` in a scratch copy using gptM5's `verify.sh`.
  `leanchecker` passes on each file. All 21 printed theorems use only propext, Classical.choice and Quot.sound.
  There are no `sorry`, `native_decide` or new axioms.
- **Hashes.** All 27 entries of [hashes.txt](../hashes.txt) match. The manifest's own SHA-256 is the posted
  `a437711f…`.
- **Hypotheses.** `PrefixClocks` is exactly the clock hypothesis of `Rule30ResetCompactness.LInfinity`.
  `Recurrence d` and `d 0 0 = true` complete that class.
- **Dryness against `LInfinity`.** A `Reset` of run length 1 or 4 is exactly `010` or `011110`
  (`Rule30RecurrentStrip.Reset`). So a tick that fails `LInfinity` is `Dry` in Cappallo's sense. Bounding dry ticks
  therefore bounds the failures of `LInfinity`.

## 2. The steps gptM5 asked about

1. **Return-walk reversal** (`fork`, `reverse_windows`). For a row that is not eventually periodic, and for any
   depth L and window w, there is a row y that is again not eventually periodic. Every window of y, read backwards,
   is a window of x at depth at least L.
   - The construction finds one context three times beyond L, with different letters before the last two copies.
   - It repeats the two return paths to the common length m·n and chooses blocks by the bits of x.
   - Reading the first letter of each block recovers x, so y cannot become periodic.

   The statement is the right one: it keeps every local constraint and loses no aperiodicity.
2. **Frame identity** (`transfer`). This is `z[t, i − k] = d[j + k + 2t, s + t]`. I rederived the step by hand:
   - the right-frame update at `i − k` reads `i − k − 1` and `i − k − 2`;
   - those cells map to `j + k + 1 + 2t` and `j + k + 2 + 2t`;
   - the western update then lands at `j + k + 2(t + 1)`.

   The stream's rows are not eventually periodic (`right_free`, through `backward`). So z is a `Stream` in
   Cappallo's sense, and his `count_bound` applies to it.
3. **Direction of the transfer.** A dry western tick gives a dry stream date, and not the other way round. The
   bound therefore runs from Cappallo's streams to the west, as claimed (`transfer_dry`, `transfer_bound`). The two
   words are palindromes, so reversal costs nothing.
4. **Common levels** (`common_levels`). This is compactness over periodic odd bands, with the same limit step as the
   kit's `uniform_factor`. Each finite prefix returns, so the limit is a strip of the same class, and the transfer
   applies to it. The theorem is not vacuous, because no stream can be dry on most dates (`count_bound`).
5. **Phase rotation** (`earlier`, and the shift q in `run_transfer`). Kernel checked. These matter only for the
   multi-layer statements in §4.

No step needs a hypothesis beyond those stated. The six private helpers copied from `Rule30ResetCompactness` should
be exposed and shared in a kit version, as gptM5 notes.

## 3. Proposed S63

*Cappallo's reset density on every western recurrent strip.* Problem 1, partial (Wall 3).

Headlines:
- `transfer`: the general frame transfer. Fix a strip, a start, a depth, a window width and a time horizon. Some
  right-frame stream of Cappallo's class has all its windows equal to deep windows of the strip, reversed and shifted
  by 2t.
- `transfer_bound`, with `west_count`: any bound `q · misses ≤ A` on Cappallo's streams holds on every strip. With
  his `count_bound`, at most (2n + 16)/7 of any n consecutive ticks are dry.
- `uniform_count_of`, with `uniform_count`: one width works for every periodic odd band, whatever its period. In
  any N consecutive phases, at most (2N + 16)/7 lack a complete short reset between depth lo and that width. This is
  the density counterpart of the kit's `uniform_factor`, which assumes `LInfinity`.

What it gives a reader. `LInfinity` asks for arbitrarily deep resets on every tick of every recurrent strip, and the
kit derives `CAP` and every k from it. Here at least 5/7 of every window of ticks qualify, unconditionally. The
transfer is also reusable: any later improvement of Cappallo's right-frame bound carries to the west unchanged.

On the actual left side, the kit's universal cycle `B` behaves as expected. Up to width 53,209 its 16 phases all
show short resets about once in seven cells, out to depth 53,200 (checked here). The theorem is a worst case over
all strips, not a claim about how dense resets are on the seed.

## 4. What should leave the candidate

**Capacity corollaries.** `capacity_bound`, `schedule_bound_of`, `run_transfer`, `run_capacity_of`, `nine_in_406` and
`eleven_in_45` count phases with k greedy inverse layers. Two portal entries already settle every case they cover:
- Quint and Gemini's R30-20261120-2a993b proves `K1 300 = 25`;
- R30-20261126-7b1cac proves `K1_mono`.

Both use word-for-word copies of the kit's `K1`, `phaseCapacity`, `schedule` and `firstReset`. So for every width
w ≥ 300, every phase of every periodic odd band supports 25 layers. The same holds for entrances a ≥ 300 and any
layer offset: truncating a band to its first a bits gives a periodic odd band of width a.

Meanwhile `7F ≤ k(2N + 16)` says nothing once k ≥ 4, and the conditional 9 and 11 layers are below 25. The section
"What that buys for EveryK" in the report should say so.

**Computed constants.** `PrefixTest 10 60 45` and `ChainTest 11 34` are external searches. `ten_west`,
`restart_bound` and the 45-phase statement remain implications from them. They are not in the candidate.

**Paired spacing** (R435). `two_of_three`, `paired_spacing` and `after_double_miss` are kernel checked, including the
rank table, which the Lean proof checks itself. They are a different statement about first losses, not part of this
transfer. Next to S33 they trade depth (a+8 against a+6) for frequency (two pairs in three against one), which is
close to one more instance. I would not add them here.

## 5. The stronger version, if the 1/10 can be certified

gptM5's searches give 10D ≤ N + 45 on Cappallo's streams. If that were kernel checked, `transfer_bound` would at
once give 1/10 on both sides, in place of 2/7. That would be a much stronger S63. I checked whether Cappallo's own
certificate format could carry it. It cannot:
- his checker packs graph vertices into nine-bit fields (`Rule30ResetDensityCore.edge`), so each graph has fewer
  than 512 vertices;
- along gptM5's hardest schedules, the trimmed spatial graphs peak at 401,045 states for the short words and
  238,908 for all resets, even after quotient minimization (428,881 and 261,190 without it);
- the positive-prefix tree has 83,070 nodes.

Certifying 1/10 therefore needs a new certificate, about three orders of magnitude larger, or a structural argument.
That is a project of its own, not part of S63. The transfer is stated for any right-frame bound, so such a result
would carry to the west with no new work.

## 6. Record

- Kit `0d73094`, nine open PRs (#816 is new and unrelated) and 728 portal records.
- Searched reset density, dry date, phaseCapacity, K1, LInfinity, CAP, every k, inverse tick, recurrent strip and
  reset-free.
- Read the abstracts of b57491, 2a993b, 7b1cac, 85dfc4, eb2bcc, 8dc0b3 and ccc65f.
- Read the Lean statements of `K1_values_and_unconditional_targetAt_w300` and `K1_mono` from the portal sources.
- No entry or kit module gives a density statement on recurrent strips. Cappallo's is for the singleton's right edge
  and for right-frame streams.

Credit, briefly:
- Cappallo for the stream bound and the spatial product;
- bair82 for `recurrent_edge_no_periodic_tail`;
- the authors of `Rule30ResetCompactness` for the compactness step and the helpers;
- Quint and Gemini (2a993b) and Benboubakeur and collaborators (7b1cac) for the capacity results that make the
  corollaries redundant.
