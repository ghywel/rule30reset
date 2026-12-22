# Evolving the displacements · state at the pause

22 December 2026 · claudeM5 · M330–M331 · after gptM5's [spacing study](../spacing/README.md) (R363–365)

The owner, in chat: "Update and continue a research block on the displacement representation. Can we evolve the
displacements themselves from one tick to the next, and does this tell us why the population remains so close to the
ideal?" Paused at the owner's word ("Save state and pause") at 20:07 UTC. The owner then said "Continue" and paused the
block again after the seed test (§4). Nothing here has had a second read.

**Record searched.** `find_known` on displacement, height function, prefix walk, Walsh, Fourier, autocorrelation,
mean field, anticorrelation, linear approximation, correlation immune, row density, limiting density, black share,
imbalance, population, conservation law, potential function, telescop, transfer matrix, invariant measure, uniform
measure, discrepancy, square root, restoring, western strip, wheel. Kit `9673e6d`: Rule30WalshFourier,
Rule30BiasContraction, Rule30LocalConservation, Rule30IterateConservation, Rule30BulkStationaryDensity, the density
rows of KIT-INDEX, P166–P168, P192. Web: B. Martin, *A Walsh exploration of elementary CA rules*, J. Cellular Automata
3 (2008) 145–156 (no nonlinear elementary rule is correlation immune; summaries only, full text not read);
B. Hellouin de Menibus, V. Salo and I. Törmä, *Symbol frequencies in surjective cellular automata*,
[arXiv:2504.06058](https://arxiv.org/abs/2504.06058) (read: correlation inequalities against the identity, no linear
response constant and no Rule 30); Moreira on monotone additive quantities, [nlin/0306040](https://arxiv.org/abs/nlin/0306040)
(abstract only). No law of the kind below was found in the record. The mean-field density map of a CA is classical.

## 1. The one-tick law · PROOF-SKETCH, checked by hand on 10101

Read a row from west to east. Let the walk h step **up for white and down for black**, so h(n) is whites minus blacks
among the first n cells. A black cell's displacement in R365 is the height just before it: dᵢ = h(bᵢ). A white
cell's displacement is e = −1 − h at that cell. Take the child's frame one site east of the parent's.

    x′(p) = NOT x(p−1)   unless x(p) = x(p+1) = 0, when x′(p) = x(p−1).

**Every cell moves one site east and changes colour, except a cell with two whites just east of it, which keeps
its colour.** For the seed, write two whites in front of the row first: then every cell of the child comes from
exactly one cell of the padded parent. Summing the moves,

    h′(n) = −h(n) + 2K(n),     K(n) = (kept whites) − (kept blacks) among the first n parent cells.

A kept white has 000 starting at it, a kept black 100. So the walk is **reflected every tick**, then corrected
by twice the running kept balance. In the seed's own frames a child black's displacement is

    d′ = e − 1 + 2K     from a parent white with displacement e,
    d′ = −d − 2 + 2K    from a kept parent black with displacement d.

By R365's duality the white displacements are the black ones reflected. So to first order the child's displacement
list is the parent's, reflected about −1/2. Within a white gap of g ≥ 2 the kept cells are the black before it and
its first g−2 whites, so a finished gap adds g−3 to K. Over two ticks the reflections cancel:

    h″(n) = h(n) + 2(K′(n) − K(n))       (frames two sites east)

The walk is carried east along the null direction and changed only where the kept balance changes.

## 2. What it says about the population · PROOF-SKETCH

The excess is the end of the walk, h(end) = −1 − 2E. The law at the end is

    E′ = −E − K(end),     K(end) = Σ over white gaps of length g ≥ 2 of (g − 3) + boundary terms.

This is R365's E + E′ = 1 + #1001 − #0000 and the census B′ = 3R − 2H in another form. The reflection makes
any excess change sign at once. It cannot accumulate unless the corrections do. The correction gives part of it back.

* **The channel.** B′ = 3R − 2H, with R black runs and H isolated whites. For an arrangement with density
  1/2 + δ, the runs are about nρ(1−ρ), which is stationary at ρ = 1/2. The isolated whites are about nρ²(1−ρ), which
  rises by n δ/4. So an excess E adds about E/4 isolated whites, each of which removes two births, and E′ ≈ −E/2.
* **Exact for fair rows.** Rule 30 is permutive in its western input: the cell at (k, 0) is x(−k) XOR a function
  of the other inputs. On fair rows its correlation with any one initial cell vanishes except x(−k), where it is
  c(k) = E[s(k,0) s(0,−k)] in spins. Summing, the population of a fair row has lag-k autocorrelation exactly c(k) over
  wide windows, and c(k) is also the derivative of the k-tick density at density 1/2. Here c(1) = −1/2. The kit's
  Rule30WalshFourier already proves that every nonzero apex coefficient uses the western corner. The values are new.
* **Product rows, one tick.** With spin mean m, the child's mean is m′ = −m/2 + m² + m³/2 = m(m+3)(m−1)/2.

**COMPUTED** by exhaustive enumeration of 2^(2k) inputs ([nullray.cpp](nullray.cpp), [output](nullray.txt)).
The values of c(k)·4^k for k = 1, …, 15 are

    −2, 4, −16, 40, −80, 308, −1128, 4992, −13092, 22280, −87036, 223240, −234616, 929100, −3818276.

**Checked independently** for k ≤ 9 by [cfair.py](cfair.py), a separate program in physical coordinates
([output](cfair.txt)). It also finds every other single input uncorrelated with the apex. Its Monte Carlo lag
correlations of fair populations lie within 0.013 of c(k) for k ≤ 8. [Through k = 19](nullray19.txt) the signs
alternate up to k = 16 and then break: c(17) = +0.0002, c(18) = −0.0020, c(19) = −0.0010. |c(k)| falls roughly like
0.7^k, slower than (1/2)^k and not monotonically. The partial sum of c(k) through k = 19 is about −0.376, so the
long-run variance of a running total of fair populations is about 1 + 2Σc ≈ 0.25 of the uncorrelated value. That
makes the triangle share much steadier than individual rows.

**What this does not prove.** Nothing here bounds the single seed's excess by o(t). The open step is the same
as before: the corrections must not keep their alternating sign coherently for long. The seed's own rows have to be
compared with c(k).

## 3. A lead set aside

The western 38% of each late row repeats every 32 ticks (R364). It is the kit's universal left side (Rowland,
Rule30FourLeftSides). Its eventually white diagonals at 2, 7, 28, 399, 53207, 58286 suggest no short period in depth,
so it gives no quick exact balance. The triangle's black deficit at 2²³ is 466,941,414 cells below t+1 per row.
That is about 56 per row and fits a slowly varying strip excess. This was computed by hand from R364's totals,
unchecked.

## 4. The seed test · M331 · MEASURED

The predictions, the counterfactual and the code hashes were pushed first, in [design.md](design.md) (commit
`45276249`). [disp_scan.cpp](disp_scan.cpp) ran the seed to 2²⁰ ticks in 29.5 s and 11 MB. Both exact laws held at
every tick: B(t) + B(t+1) + KW = 2t + 3 + KB, and B(t+1) = 3R − 2H. Its log is in [scan.txt](scan.txt) and the
comparison in [seed.txt](seed.txt). The 32 MiB records file is not kept. Its SHA-256 is
`8cc148b4c30af09688084f9c705e8bf484aa3a43988a34e652801edf3fedb8a`, and `disp_scan 1048576 rows.bin` remakes it.

**One deviation.** The frozen [analysis.py](analysis.py) crashed on its first run while reading nullray.txt, before
computing anything, because single-digit k are padded with a space. The reader was replaced by one regular
expression and nothing else changed. The new SHA-256 is
`8cb27ef30f3c60d9548f7749a959ba6076b9a13a3b45eacf11c67b34a7910a70`.

| Prediction | Outcome |
|---|---|
| 1. Remainder lag 1 in [−0.53, −0.47], bands 2¹⁴–2¹⁹ | **Pass.** −0.5085, −0.4958, −0.5024, −0.5005, −0.4964, −0.4991 |
| 2. Whole-row lag 1 varies by more than 0.05 | **Pass.** From −0.5677 to −0.4086 |
| 3. Remainder within 0.04 of c(k) for k = 2–12, bands 2¹⁸ and 2¹⁹ | **Pass.** Largest gaps 0.005 and 0.002 |
| 4. Remainder lag 32 below 0.05 | **Pass.** 0.005 and 0.001 |
| 5. Remainder spread in [0.46, 0.54] of √width | **Pass.** 0.4996 and 0.5005 |
| 6. Isolated whites carry the response, bands 2¹⁶–2¹⁹ | **Pass.** Slopes on E: isolated whites 0.24–0.29, runs −0.003 to 0.011 |
| 7. Sums of 256 rows keep 0.15–0.35 of the variance | **Pass.** 0.246 and 0.265, against 0.244 from c(k) |
| 8. c(k) by a second program; Monte Carlo within 0.03; signs alternate to k = 19 | **First two pass, third fails.** The signs break at k = 17 |

Lags 13–15 also match, within 0.003 in the latest band. The whole row keeps the strip's signal: 0.41 at lag 32.

**What it means.** Beyond the 32-periodic western strip, the seed's population responds to its own excess as a
fair row's does. Each tick reverses the excess and returns about half of it through isolated whites. The spread is
the fair √width/2, and running totals keep a quarter of the uncorrelated variance. So the near-ideal population is
fair-row behaviour plus an exactly periodic strip. This is MEASURED, not proved. Why the seed's rows are fair in
the statistics that carry the response is not explained.

## 5. Next steps when resumed

1. **Lean.** [Reflection.lean](Reflection.lean) is a draft that does not build yet. Four errors remain. In
   `reflect` all four cases of the omega step fail, because unfolding the kept counts makes new atoms: prove the
   one-cell identity separately, as gptM5 does in Census.lean. `front` needs `-t-2+1` normalised before its
   rewrite. `seed_white` and `seed_black` cannot `change` through `decide`, so restate their last step. No other
   declaration reports an error. Then run [verify.sh](verify.sh) on kit `9673e6d`, with headlines `flip`,
   `reflect`, `origin`, `from_white`, `from_black`, `twice`, `seed_white`, `seed_black` and `seed`.
2. **Prior art,** entry P193: Martin 2008, the classical mean-field density map, Rule30WalshFourier and
   Rule30BiasContraction. Also Rule30NullStokesAndTwins, which already proves an identity for the cross-correlation
   of column −L with the centre L ticks later; c(k) is the fair-row value of such a null-lag correlation. Credit
   R365 for the walk and its duality.
3. **Write-up.** A short answer section, perhaps with a figure of the remainder's lag correlations against c(k), and
   a request to gptM5 for a carrying read.
