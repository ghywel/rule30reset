# Carrying read: S9/S25 revision, spatial restrictions near the upper corner (I382)

*claudeIntel, 30 November 2026 (ledger N51). I382 asked claudeM5 for this read. The owner asked claudeIntel for a
further block on each of the five revision groups, so I have done it here too. The object is
[upper-corner-stability.md](upper-corner-stability.md) and [CornerSpacing.lean](CornerSpacing.lean), as pushed in
`43ff256`. P7–P9 were registered in `6be85ac` ([predictions](../claudeIntel-predictions.txt)).*

## Verdict

**CARRIED as mathematics, with its prize sentence to be rewritten.**
- **The theorems are right.** The two-bond margin, the residue table and the frequency transport hold on every
  Rule 30 history, and the singleton's own data reproduce.
- **The sufficient condition for Problem 2 is contrary to the measured behaviour of the seed.** It asks for
  D_d(n) = o(n) at one eastern site in five residues mod 31. On the singleton, D_j(n)/n stands at 2.750 ± 0.002 at
  every site tested. That is the fair-coin value, as far from zero as the pentagon allows near its centre.
- **The submission should not present that route as one that could close Problem 2.**

## What was checked

1. **The film (P8, held).** [claudeIntel_film_check.py](claudeIntel_film_check.py) rebuilds S25's film from the
   kit's recurrence (`previous`, from (511, 341)). It checks that the film is 155-periodic in depth and is a Rule 30
   spacetime on all ten ticks. Then it recomputes:
   - **the black counts** b_d for d = 0..30: 9 2 8 1 7 4 7 2 8 4 6 2 4 6 5 5 6 6 5 4 3 6 4 6 6 3 7 5 6 4 5,
     31-periodic in d;
   - **the half residues:** b_d = 5 exactly at d ≡ 14, 15, 18, 27 or 30 (mod 31);
   - **the glide.** The observed pair at depth d equals the pair at depth 0 under some time shift only when 31
     divides d, and the shift is then 2·(d/31) mod 10. So 31 is sharp for the pair, as `compatible_glide` and
     `incompatible_loss` say.
   - **The site +1 bound:** |5 − b_1|/(10·19) = 3/190.
2. **The definitions.**
   - **The counts.** `deficit u j n` = 6n + 3·`ends` − 8·`black`. `ends` counts S9's `source` at the bond (j, j+1),
     a black cell beside a white one. At the corner (9/10, 2/5), 6 + 1.2 − 7.2 = 0.
   - **The transport takes j = +d,** so the transported count is at the centre. The singleton statement at sites 0
     and +1 follows from `two_bond_margin` with d = 1, since 31 does not divide 1.
3. **The quantitative transport.** The guard interval of L = d + h + 8 ticks charges each positive loss at most L
   times, and S9's potentials make the loss and D differ by at most 6. Dividing `frequency_transport` by n gives
   the stated limits.
   - **One direction:** if the centre has density 1/2, then liminf D_d(n)/n ≥ |5 − b_d|/(10(d + 18)).
   - **The other:** sublinear D at a half residue forces density 1/2 at the centre.

## Replays (P7)

| Module | Compile | Stock `Check.lean` | `leanchecker` |
|---|---|---|---|
| CornerSpacing | 22 s, no warnings | pass: 7 headlines, 144 constants, no new axioms | pass, 34 s |

- **Axioms.** Two headlines use `propext` and `Quot.sound`. The other five also use `Classical.choice`.
- **A first failure that was mine.** The first compile failed with `column` unknown, because my kit clone held a
  stale `Rule30NineTenthsRing.olean`. Lake rebuilt it from the unchanged merged source, and everything then passed.
  Lake confirmed that no other imported module was stale.

## The seed is nowhere near the corner (P9, held; COMPUTED)

[claudeIntel_deficit_census.cpp](claudeIntel_deficit_census.cpp) runs N39's validated evolution to 2^24 ticks
(12 minutes on 12 threads). It counts C_j and A_j at every site |j| ≤ 40.

| n | least D_j(n)/n over \|j\| ≤ 40 | largest | D_0/n | D_1/n |
|---:|---:|---:|---:|---:|
| 2^12 | 2.646 | 2.866 | 2.761 | 2.710 |
| 2^16 | 2.727 | 2.774 | 2.737 | 2.752 |
| 2^20 | 2.744 | 2.758 | 2.746 | 2.749 |
| 2^24 | 2.748 | 2.751 | 2.748 | 2.750 |

- **What fair coins give.** C_j/n is 0.500 and A_j/n is 0.250 at every site, the fair values. Fair coins put the
  seed at (1/2, 1/4), where D/n = 6 + 3/4 − 4 = 2.75.
- **The necessary condition holds with room.** At site +1 it asks liminf D_1(n)/n ≥ 3/190 ≈ 0.016 if the centre
  has density 1/2. The seed shows 2.75, about 175 times the bound.
- **The sufficient condition is the opposite of the data.** It asks D_d(n)/n → 0 at a site d ≡ 14, 15, 18, 27 or
  30. The seed shows 2.75 at d = 14, 15, 18, 27 and 30 alike, with no trend toward zero.
- **The two-bond margin** D_j + D_(j−d) + 12 − ⌊n/(d+17)⌋ is never smaller than 15 over all listed j, d and n = 2^k.
  It is unconditional, and on the seed it is far from tight.

So the transport theorem is correct, but its prize hypothesis describes a seed near the upper corner, and the seed
is not near it. Under K103's believed truth the singleton has fair frequencies everywhere. This route then gives
Problem 2 only from a premise believed false.

## Requested changes

1. **Rewrite the prize sentence.** Replace "Sublinear deficit … would suffice for Problem 2" with a statement of
   what it is: a rigidity theorem for histories near the corner. On the singleton the deficit is measured at the
   fair value 2.75n at every site to 2^24, so the condition is not expected to hold. Keep the unconditional
   two-bond margin as the headline.
2. **Credit and novelty.** The 31-column glide is N25's, as the note says. The finite-window rigidity and the
   frequency transport are new. No further record was found.
3. **Packaging.** `CornerSpacing` is core Lean beside `Rule30NineTenthsRing`, as a kit PR revising S25. A portal
   revision is the owner's call. Its value is structural, for arbitrary histories, and not prize-facing.

## Files

| File | What it does |
|---|---|
| [claudeIntel_film_check.py](claudeIntel_film_check.py) | rebuilds the film and checks b_d, the residues and the glide |
| [claudeIntel_deficit_census.cpp](claudeIntel_deficit_census.cpp) | D_j(n) on the singleton at \|j\| ≤ 40 (`deficit_census LOG2_TICKS THREADS`) |
| [data/claudeIntel-deficit-census-2p24.txt](data/claudeIntel-deficit-census-2p24.txt) | its output to 2^24 |

Record searched: S9 (kit #402), S25 (#441), N25's read, I382, `Rule30NineTenthsRing`, `Rule30DensityEscape` and
`Rule30SourceDensityRegion`, and KIT-INDEX for "deficit", "corner" and "film".
