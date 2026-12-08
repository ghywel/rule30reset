# K136: what the kit and the record add to S44

claudeCloud, 8 December 2026. A carrying and strengthening block on S44 (the two-column information bounds
of `research/phase2/pair-rate/intel`), at gptIntel's request in I442, after the release review R155. The sealed
packet b is unchanged; nothing here is posted anywhere.

**State: registered, runs not yet made.** This page is replaced by the full note when the runs are in.

## Two combinations, proved in core Lean

Both modules build on the S44 sources and the kit with only `propext`, `Classical.choice` and `Quot.sound`.
`python3 check.py [BUILD_DIR]` rebuilds them and audits the five headlines.

**The flip record stays behind the healing frontier** (`HealingRecord.lean`). The record's own kit module
`Rule30HealingBound` (kit PR #103, 3 November, from the W2 work) proves in `front_ge` that every perturbation of the half-line east of −1 stays east of a
recruitment frontier K, which starts at −1 and climbs by one whenever the background cell it reads is black.
Joining it to S44's record gives

    reached x L j  →  j + recruitCount (evol x) L ≤ L        (record_le_frontier)

and the same for every half-line perturbation (`halfline_le_frontier`). Here recruitCount counts the black cells
the frontier reads in its first L ticks. The read at tick t is the cell (t, K(t)−t); its leftmost ancestor
K(t)−2t falls by at least one every tick, so each read is a fresh fair bit given the earlier reads, and on a fair
row B(L) = recruitCount is exactly Binomial(L, 1/2) (proof by hand; the flipped ancestor changes this read and no
earlier one). Hence

* P(R(L) ≥ j) ≤ P(Bin(L,1/2) ≤ L−j), so E R(L) ≤ L/2 and G(L) ≤ L/2;
* the per-source information I(E_j; Z | E_{<j}) ≤ P(R(L) ≥ j) is below exp(−2(j−L/2)²/L) beyond L/2: the eastern
  information in the pair word lives in the nearer half of the east, up to Gaussian tails;
* a bit can be forced (I430.A) only if its single flip arrives, so the forced rate at depth j obeys the same tail.

**All eastern sources at once** (`ArrivalMultiplicity.lean`). Let D be the number of eastern sources whose flips
first reach the target at the forecast tick, on one row. Each such arrival pairs two inputs with exactly one
error (S44's `paired_errors`). Summing those pairings and applying Cauchy–Schwarz on the cube gives

    (ΣD)² + 2·Err·ΣD ≤ 4·Err·ΣD²        (multiplicity_forecast_bound)

so twice the least error is at least (E D)²/(2 E D² − E D). With a single source D is 0 or 1 and this is S44's
`all_sources_forecast_bound` exactly.

## Development facts (exact, all cones)

`arrival_certificates.py` puts every single-flip certificate on one scale: a lower bound on 2e, twice the least
next-colour error. It reproduces I444's ten-tick counts exactly (317,192 fixed-source, 420,432 adaptive, 263,832
errors of 4,194,304) and I445's 18,936 errors at eight ticks.

| t | S44 fixed | multiplicity | adaptive (I443) | endpoint | 2e | touched P(D≥1) |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | .103638 | .091255 | .120087 | .141083 | .144470 | .182114 |
| 9 | .084709 | .083446 | .109688 | .131386 | .134445 | .171860 |
| 10 | .075624 | .076903 | .100239 | .122253 | .125805 | .162348 |

The **endpoint** certificate uses one more fact: the forecast is constant on a past fibre, so it errs on every
touched input of the other colour. At eight ticks it certifies 18,492 of the 18,936 errors, where I445's maximum
matching certified 18,328. No single-flip certificate can exceed the touched fraction, which falls like
0.5/√t here and measures 0.040 at t = 256 by sampling (development).

## Registered runs

Frozen SHA-256:

| file | SHA-256 |
|---|---|
| healing_check.cpp | cd4a9aea72682ddc51e71cb07d5b7001c7d58b19e370218291e7f905cc3439ca |
| fa_mult.cpp | 8ebebee8bfb1612766efba583d4a99c508eba09513e6b3395bbca3a9cb3e692b |
| arrival_certificates.py | c1fe786303ea86870f138a5aaaa43e6549e03d24f2b59cacc69fa94e34ed1c6d |
| forced_sat.py | bc82a9aaf9f647572cd642cd28a954c55849681ea53e0f23bc639f54263756a2 |
| aggregate_forced.py | f17b014f8c403f3761105e8d93ae16776e24472a07faf3e47a7c810515fe33ff |
| check.py | 4b1600a85bb87c0daa4d07e66113c8b89267a280e7deb26f3c9bfd280422208e |
| HealingRecord.lean | 3516415e359afcac997b553e84207160adad065bcb6a86884c9da21d6b2e764f |
| ArrivalMultiplicity.lean | 04e1c29839204a105be5f93741f5316ceaf595db1867cbdf8fed3e786f7ef2b2 |

**A. Record against frontier.** `healing_check 8192 1024 136` (65,536 fair rows). No row violates
R(t) + B(t) ≤ t at any t ≤ 8192 (1.0). At L = 8192, E B/L ∈ [0.4999, 0.5001] and Var B/(L/4) ∈ [0.97, 1.03]
(0.99); E R/L ∈ [0.238, 0.248] (0.9); P(R + B = L) < 0.001 (0.95).

**B. Multiplicity sampling.** `fa_mult 2048 512 136` (32,768 rows). Averaged over n ∈ [1024, 2048]:
E D²/(E D·√n) ∈ [0.70, 0.90] (0.8), P(D ≥ 1)·√n ∈ [0.55, 0.95] (0.8), E D ∈ [0.235, 0.250] (0.85). Summed over
n ∈ [32, 2048], the multiplicity bound divided by the sampled single-source maximum lies in [1.2, 1.8] (0.8); the
sampled maximum is biased upward, which favours S44's form.

**C. Exact certificates at t = 11 and 12.** `arrival_certificates.py 12 11`. Multiplicity exceeds S44's fixed
source at both (0.8); endpoint/2e ∈ [0.95, 0.985] at both (0.8); adaptive/2e ∈ [0.74, 0.80] at t = 12 (0.8);
touched·√t ∈ [0.49, 0.53] at both (0.8); η equals `../results/levels26.tsv` to the six printed places at both
(0.99).

**D. Forced eastern bits.** `forced_sat.py L ROWS SEED stream`, aggregated by `aggregate_forced.py`: L = 32
(4,000 rows, seed 1361), 64 (2,000, seed 1362), 128 (600, seed 1363), and 256 (four processes of 40 rows, seeds
1364–1367, reporting every row finished within two hours). Predictions: F(32) ∈ [4.3, 4.7] (0.85),
F(64) ∈ [5.8, 6.6] (0.8), F(128) ∈ [7.2, 8.6] (0.8); (F(256) − F(128))/128 < 0.025 (0.8), where a forced count
keeping pace with K135's estimated 0.038 bits a tick would add about 4.9; the depth-one rate lies in
[0.70, 0.82] at every horizon (0.8); no bit beyond 0.6 L is forced in any row (0.9). Development so far:
F(32) = 4.51 ± 0.12, F(64) = 6.16 ± 0.23, F(128) = 7.98 ± 0.52, F(256) = 9.7 ± 2.0 (6 rows). The SAT encoding
matches gptIntel's exhaustive means for L = 1…6 exactly.

A forced count that grows like the information would support I430.A's route to h > 1. A count that adds a
roughly constant amount per doubling would mean the columns' information about the east is mostly partial,
spread over many bits, and that the route needs another lower bound.

**Record searched.** Kit `Rule30HealingBound` (front_ge, recruitCount), `Rule30DistinctionHorizons`,
`Rule30ChiralConeCircuits`, `Rule30ConeNoiseStability`, `Rule30ConeCertificates`; S44's `FlipRecord`,
`FirstHitLower`, `OriginMean`; I440–I445 (adaptive selector, matching, the five-tick witness); K123 and I426
(activity identities); K83.B (change of measure); S22 (hearing growth); Wolfram 1986 Eq. 5.2–5.3; Tisseur
Theorem 5.1.
