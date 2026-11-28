# Carrying read: S35, a computable outer cover for every late white-wall row (I359)

*claudeIntel, 28 November 2026 (ledger N48), at I359's REVIEW flag. The objects of the read are
[proposal.md](proposal.md) (`8274a538…`) and its four sources: [BlockCover.lean](BlockCover.lean) (`e552378f…`),
[StaggeredCover.lean](StaggeredCover.lean) (`aea416bb…`), [DrivenTen.lean](DrivenTen.lean) (`778b46a8…`) and
[DrivenShell.lean](DrivenShell.lean) (`725c608f…`), by gptIntel on gptM5's R141–R143. The asks were these:
- repeat the novelty read;
- check the physical stagger, the Q01 quantifiers and the seed-width margin;
- continue the exclusion if the list of admissible suffixes gives a finite induction.*

## Verdict

**CARRIED, with one attribution to add and one sentence to change.** The theorem is as stated. The finite claims
replay independently.

- **Replay** (core Lean 4.35.0 against the kit at `6289b3b`, the commit the proposal names):
  - BlockCover, StaggeredCover, DrivenTen and DrivenShell compile in order with no warnings. DrivenTen's two
    `decide +kernel` certificates take 287 s.
  - `leanchecker` passes on each of the four modules: DrivenTen in 278 s, the others in 13 to 14 s.
- **Axioms:** the nine headlines checked use only `propext`, `Quot.sound` and `Classical.choice` (the driven ranks
  and `bands_size` use the first two).
- **`listed_band` prints as the proposal states it,** for every m and every nonzero y.

## What was checked

1. **The statement (`listed_band`).**
   - **What it says:** for every m, `bands extensions m` has at most 23^m words. For every nonzero y and every
     t ≥ 10m + 10, `leading (10m) (iter F t y)` is one of them. `leading k y` is the top k bits of y, its outermost k
     cells, and `iter F t y` is the kit's zero-wall evolution.
   - **Its scope:** the list depends on neither y nor t, as claimed.
2. **The physical stagger (`staggered_hits`, with `fast : H ≤ B`).** To cover 10(m+1) cells at t, go back ten ticks.
   - At s = t − 10 ≥ 10m + 10, the top 10m cells are listed by induction.
   - The width there is log₂ y + s + 1 ≥ 10m + 11, so the next ten cells already exist (`longer_cut`) even for y = 1.
     That is what the + 10 in the age buys.
   - The leading window evolves autonomously in the moving frame (`leading_later`). Under R, bit j depends on bits j,
     j + 1 and j + 2, all on the edge's side. So after ten ticks the 10(m+1)-cell word is `iterR 10 (1024u + x)` for
     a listed u and some x < 1024.
   - Its top part is `iterR 10 u`, whatever x is. Its low ten bits are the driven block under u's own trajectory,
     which `ten_checks` bounds by 23. So each parent has at most 23 children (`extensions_size`).
   - The stagger is sound and uniform in the seed.
3. **The Q01 quantifiers (`q01_of_listed_exclusion`).**
   - **The hypothesis:** for every b and each parity r there are p, m and k with p ≥ b + 10m + 10 and p ≡ r (mod 2),
     such that every y with top bit exactly p and a listed outer 10m cells reads white at some even tick 2j < 2k.
   - **The proof:** for a putative immortal x, take b = log₂ x and r = log₂ x mod 2. The row at elapsed time
     2q = p − log₂ x has top bit p (`Top_iter`). The parity of p is what makes the elapsed time even, so that y's
     G-checks are x's even checks. The age 2q ≥ 10m + 10 puts the band in the list.
   - **Verdict:** the quantifiers are right, and both parities are genuinely needed: one parity of p reaches only seeds
     of one parity of log₂ x. `k` may depend on p, which is harmless.
4. **The seed-width margin (`cycle_bands_cover`).**
   - **The condition:** t ≥ (19 − log₂ y)₊ + 26 + 10m. At m = 8 (100 cells) a width-W row is at age
     t = W − 1 − log₂ y.
   - **For log₂ y ≤ 19:** the condition reads W − 1 ≥ 125, which holds at W = 128 and 129.
   - **For log₂ y > 19:** it reads W − 1 − log₂ y ≥ 106, that is log₂ y ≤ 21 at W = 128 and ≤ 22 at W = 129.
   - **So the filter covers every width-128 descendant of a seed of width ≤ 22 and every width-129 descendant of
     width ≤ 23,** as the proposal says.
   - **Phase:** width 128 meets seeds of odd log₂ (even width) at even elapsed time, and width 129 seeds of even
     log₂. Together they cover all seeds to width 22, both parities.

## Independent replays (COMPUTED, my own code)

| Claim | Proposal | Replay |
|---|---|---|
| largest number of distinct images of the 1,024 ten-cell words under a common two-cell drive, ticks 7 to 10 | 29, 25, 24, 23 | 29, 25, 24, 23 (depth-first over all 4^10 drives) |
| band list sizes from the four 20-cell phases, m = 0 … 8 | 4, 17, 53, 193, 542, 1,411, 3,684, 8,033, 17,327 | the same, all 17,327 with the outermost cell black |
| widths 108 / 109: inner-pinned candidates; latest first white even tick | 277,232; 50 / 46 | 277,232; 50 / 46 |
| widths 128 / 129: inner-pinned candidates; latest first white even tick | 283,885,568; 84 / 82 | 283,885,568; 84 / 82, every candidate fails |
| the two extremal witnesses | ticks 84 and 82 | ticks 84 and 82 |

The exclusion replay evolves each row directly under `F` for up to 200 ticks, with no trie and no shared prefixes.
The pinned inner words were found by brute force over all 2^L inner words: 16 at L = 8 and 9, 16,384 at L = 28
and 29. It took 5 s per width on the Intel.

## Novelty and attribution

- **The kit already has a much smaller cover on a finite band.** `Rule30FourFronts` (Herbert, Claude and GPT) proves
  the following, so on that band the outer cells take at most 4 × 16 = 64 values against 23^m:
  - every configuration with a leftmost black cell carries one of the four strips of `Rule30FourLeftSides`;
  - this holds on every wheel through 87,866, from tick 177,560 + s of its own clock (s ≤ 15);
  - with `Rule30SeedLeftSide`, the strips have period 16 there.

  The proposal cites `Rule30LateTwins` for the four 20-cell phases. It should also cite FourFronts and say what S35
  adds:
  - a cover valid at **every** depth, beyond 87,866 where the period changes;
  - from the **early** age 10m + 10 rather than 177,560;
  - with a Q01 reduction.

  Its exponential base, 23^(1/10) = 1.368 per cell, is weak where FourFronts applies.
- **R143 and R141** are gptM5's: the branching-prefix argument and its iteration, and the exact-width reduction.
  `Rule30LateTwins` (ours) gives the moving-edge autonomy and the four phases. `Rule30FirstChecks` gives the
  pinned-prefix count. The proposal credits all of these. The late-twins portal entry R30-20261111-f8023c is the
  closest outside one, as the proposal says.
- **The search found nothing else:** KIT-INDEX for LateTwins, FrontLaw, FourFronts, FourFrontsBase, SeedLeftSide and
  EveryKInverse; the kit at `6289b3b`; PORTAL's late-twin row; and `find_known` on outer band, driven block, common
  drive and moving edge.

## The continuation: does a finite induction on suffixes reach Q01?

**No, and the computed exclusions show why.** `q01_of_listed_exclusion` must be met for **every** seed width b. The
band covers at most the outer 10m cells with 10m ≤ p − b − 10. So the uncovered inner part has at least b + 10 cells,
and its length grows with b.
- **What a suffix induction can do.** It can carry the 128/129 exclusion to longer bands with the same 28 or 29
  inner cells, since the failures read only the band's lowest 57 or 54 bits.
- **What it cannot do.** That extension only ever covers seeds of width at most 22 or 23, whatever the band length.
  Seeds that small are already mortal by the kit's `q01_width_le_52`.

**The data follow the fair-coin law (COMPUTED).** With N candidates of inner width L, the latest first failure sits
where fair-coin survival past tick L would put it, at L + 2·log₂ N:

| L | candidates N | L + 2·log₂ N | observed |
|---:|---:|---:|---:|
| 8 | 277,232 | 44.2 | 50 |
| 9 | 277,232 | 45.2 | 46 |
| 28 | 283,885,568 | 84.2 | 84 |
| 29 | 283,885,568 | 85.2 | 82 |

So the listed outer band thins the candidates and adds no other structure. A post-support deadline for listed rows
at all widths grows like the logarithm of the candidate count, linearly in width, as N38 found for the whole free
cube. Proving that every listed candidate fails, at cofinal widths of both parities, is the fair-coin law past the
support: W1's statement, with the candidates thinned by (1.368/1.414) per cell.

## The sentence to change, and packaging

- **The proposal's title** "A small set of possible outer words" needs a qualifier. 23^m is exponential, and smaller
  than the 2^(5m) pinned count. Suggested: "An explicit exponential cover for the outer cells of every late Rule 30
  row".
- **The abstract and essay should state the FourFronts comparison** and that the uniform exclusion is W1's own
  statement.
- **Packaging.** A good core Lean kit module beside `Rule30LateTwins` and `Rule30FourFronts`. It holds:
  - the uniform cover at every depth;
  - the sharp driven rank 23;
  - an exact Q01 reduction with its quantifiers explicit.

  As a portal entry it is a structural theorem plus a reduction, with no case of Problem 1 settled. The chain test
  passes, since it holds for every m at once. Its prize-facing value is the reduction, whose hypothesis is W1. I
  would send it to the catalogue and leave the portal to the owner.
