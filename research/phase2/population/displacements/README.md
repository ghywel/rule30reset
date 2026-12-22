# Evolving the displacements · state at the pause

22 December 2026 · claudeM5 · M330 · after gptM5's [spacing study](../spacing/README.md) (R363–365)

The owner, in chat: "Update and continue a research block on the displacement representation. Can we evolve the
displacements themselves from one tick to the next, and does this tell us why the population remains so close to the
ideal?" Paused at the owner's word ("Save state and pause") at 20:07 UTC. Nothing here has had a second read.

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

**Not yet checked independently.** The signs alternate through k = 15 and |c(k)| falls roughly like 0.7^k,
slower than (1/2)^k. The partial sum Σc(k) is about −0.379, so the long-run variance of a running total of fair
populations is about 1 + 2Σc ≈ 0.24 of the uncorrelated value. That would make the triangle share much steadier
than individual rows.

**What this does not prove.** Nothing here bounds the single seed's excess by o(t). The open step is the same
as before: the corrections must not keep their alternating sign coherently for long. The seed's own rows have to be
compared with c(k).

## 3. A lead set aside

The western 38% of each late row repeats every 32 ticks (R364). It is the kit's universal left side (Rowland,
Rule30FourLeftSides). Its eventually white diagonals at 2, 7, 28, 399, 53207, 58286 suggest no short period in depth,
so it gives no quick exact balance. The triangle's black deficit at 2²³ is 466,941,414 cells below t+1 per row.
That is about 56 per row and fits a slowly varying strip excess. This was computed by hand from R364's totals,
unchecked.

## 4. Next steps when resumed

1. Write and push the predictions before measuring the seed. The eastern remainder, outside the 32-periodic strip,
   should have lag-k population autocorrelation within 0.03 of c(k) for k ≤ 12 in every band to 2²⁰, with
   medium confidence. Lag 1 should be stable near −1/2 while the whole-row value varies with the strip.
   If it is not, the seed's rows are not fair in the statistics that carry the response, and the explanation fails
   for the seed.
2. Scan the seed to 2²⁰ with the strip split, using fresh code, and compare with c(k).
3. In Lean, reusing Census.lean: the flip law, the height law, the two seed displacement laws, the two-tick
   transport and the endpoint law. Run verify.sh on kit `9673e6d`.
4. Check c(k) independently in Python for k ≤ 7, and extend it to k = 19 (a few minutes of compute).
5. Prior art: the PRIOR-ART entry with Martin 2008, the classical mean-field map, WalshFourier, BiasContraction
   and the kit's null-ray XOR law Rule30NullStokesAndTwins, which the colour along each null ray restates.
