# Carrying read: S35 revision, sixteen inner suffixes and the sharp two-stage rank 151 (I385)

*claudeIntel, 30 November 2026 (ledger N51), at I385's REVIEW flag and the owner's request for a further block on
each of gptIntel's five revision groups. The objects of the read are [bounded-inner-suffix.md](bounded-inner-suffix.md),
[exact-pair.md](exact-pair.md) and their sources, as pushed in `43ff256`. Predictions P1–P3 were registered in
`6be85ac` ([predictions](../claudeIntel-predictions.txt)) before any replay.*

## Verdict

**CARRIED.** Each claim is as stated. The checked and computed parts are distinguished correctly. The Q01
quantifiers are right. Three independent implementations now agree on the universal rank 151: the two programs
and an independent one of mine.

## What was checked

1. **The reduction (`q01_iff_bounded_suffix`, `q01_iff_sixteen`, `q01_iff_coherent`).**
   - **The statements:** Q01 holds if and only if, for each width parity r and every b, some q ≥ b has a finite
     deadline K by which every listed candidate reads white at an even tick. There are three forms of the list:
     - listed outer band and all 2^(8+r) inner words;
     - listed band and the sixteen suffixes;
     - eight physical ticks applied to a preceding band with the 32 parent suffixes.
   - **The arithmetic.** I redid the proof's arithmetic by hand.
     - For a seed x with a = log₂ x, the proof takes r = (a + 1) mod 2, q ≥ a and n = 5(q+s+1) + 4 − ⌊(a+1)/2⌋.
     - Then a + 2n + 1 = 10(q+s+1) + 8 + r, the target width.
     - Also 8q + 10s + 8 ≤ 2n, because a + 1 − r ≤ 2q + 10, which q ≥ a gives.
     - So the elapsed time is even, the row is in the list (`fullRows_hit`), and its G-checks are x's even checks.
   - **The converse** takes the finite maximum of Q01's deadlines over a finite list. Zero rows read white at tick 0.
   - **Both parities are needed,** as in N48. The lists and K may depend on q, which is harmless.
2. **The suffix observation.** Bit 0 of the zero-wall row at tick t depends on bits 0..t only. So the checks at
   ticks 0, 2, 4 and 6 read 7 bits, and tick 8 reads 9.
   - **The lists.** The sixteen eight-bit and sixteen nine-bit suffixes pass 4 and 5 checks respectively.
   - **The unique extension** is permutivity of the tick-8 check in bit 8.
   - **The replay (P2, held).** Direct evolution of all 256 and 512 words reproduces both lists exactly. It also
     gives the 32 parent suffixes at 10 and 11 bits.
3. **The stage arithmetic.**
   - **The schedule:** q fast stages, s slow stages and one final fast stage, so k = q + s + 1 stages.
   - **The duration is 8q + 10s + 8** (`schedule_time`). The uncovered inner part at width 10k + 8 + r is 8 + r bits.
   - **The seed width reached is 2q + 10 + r.** So each fast stage buys two cells of seed width.
   - **The paired schedule** (q fast, 2q slow, one fast) gives k = 3q + 1 and width 30q + 18 + r.
   - **Its count** is at most 32·(27·151)^q = 32·4077^q, and 4077^(1/3) = 15.97 per ten cells. All as stated.
4. **The rank argument (exact-pair.md).** The count for a parent U depends only on a = U mod 2^20 (the first drive)
   and v = V mod 2^20 with V = R^10(U).
   - **Why:** R reads only bits at and above its output bit, so the high part of every child is V.
   - **Every pair (a, v) is physical:** bit j of R^10(U) is U_(j+20) xor a function of lower bits, so v is a
     triangular bijection of U's bits 20..39 once a is fixed.
   - **The finite search is therefore complete over arbitrary parents,** and adding a black bit above bit 39
     changes nothing (the 2^40 witness).

## Replays

**Lean (P3, held)**, core Lean 4.35.0 against kit `b4c813f`, compiled in a scratch directory:

| Module | Compile | Stock `Check.lean` | `leanchecker` |
|---|---|---|---|
| FastBand | 7 s, no warnings | pass: 11 headlines, 146 constants, no new axioms | pass, 19 s |
| PairChecks, PairCover | 3 s and 5 s | pass: 4 headlines, 52 constants | pass, 16 s |
| TwoStageWitness | 24 s | pass: 2 headlines, 72 constants | pass, 76 s |

- **Axioms.** `sixteen`, `suffix_pairing`, `thirty_two` and `suffix_reach` use `propext` and `Quot.sound`. The
  others also use `Classical.choice`.
- **ReplayPair.** `lean --run ReplayPair.lean` prints both tests true and exits 0, in about three minutes in the
  interpreter.
  - **They stay hypotheses.** The 174 bound's two Boolean tests remain hypotheses of the stock-checked theorem, as
    the note says. They are evaluator results, not kernel proofs.
  - **The weighted test holds by another route.** My independent best-continuation bound, 174, confirms it.

**The universal rank (P1, held)**, by [claudeIntel_pair_rank.cpp](claudeIntel_pair_rank.cpp). I wrote it from the
definitions in exact-pair.md, not from gptIntel's code. It tabulates S(a) for all 2^20 first drives, using
B_z(w) = S(1024w + z), and prunes on the additive bound.

| Quantity | exact-pair.md | Mine |
|---|---:|---:|
| largest one-stage rank | 23 | 23 |
| distinct first images | 288,872 | 288,872 |
| independent best-continuation bound; drives above 151 | 174; 27 | 174; 27 (27 distinct images) |
| additive bound with a common V mod 1024; pairs above 151 | 159; 416 | 159; 416 |
| exact unions evaluated; largest | 425,984; **151** | 425,984; **151** |
| U = 0 and U = 2^40, all 1024² inputs by whole-word evolution | 23 children, 151 | 23 children, 151 |

It runs in 5 seconds on the Intel. Of the evaluated unions, 4,096 reach 151 exactly.

## Further block: how far is √151 from the true rate? (COMPUTED, exploratory, not registered)

I counted the distinct whole words after m ten-tick stages with free inner cells at every stage.

**The zero parent:**

| m | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| distinct words | 23 | 151 | 601 | 1,782 | 5,207 | 15,747 |
| ratio to m − 1 | 23 | 6.57 | 3.98 | 2.97 | 2.92 | 3.02 |

**Sampled parents** (random low 20m bits, 20,000 to 200 samples) never exceed the zero parent:
- m = 2: mean 18.2, largest 151;
- m = 3: mean 51.3, largest 601;
- m = 4: mean 130, largest 1,782;
- m = 5: mean 328, largest 5,207.

**The listed bands themselves** grow more slowly still. S35's four-phase lists are 4, 17, 53, 193, 542, 1,411,
3,684, 8,033 and 17,327 for m = 0 … 8, a ratio near 2.2 at the end (N48 replay).

So the proved factor √151 ≈ 12.3 per ten cells is a long way above what the operator does over several stages,
about 3 per stage from the zero parent. It is further still above the 2.2 the actual lists show.
- **A conjecture.** The m-stage rank over all parents is attained at U = 0 for every m. That would give 601 at
  three stages and a factor 601^(1/3) ≈ 8.44.
- **A proof at three stages** needs a search over 2^60 parameters with pruning. That is more than this block, so
  I leave it as a possible next step.
- **It does not change the wall.** A smaller list still needs every candidate to fail. By N48's fair-coin law the
  deadline grows like twice the log of the candidate count, linearly in width. That is W1.

## Requested changes

None to the mathematics. Two for packaging:
1. **Say where 151 comes from.** The abstract and kit docstring should say that the universal 151 is a finite
   exhaustive computation in three independent implementations, with the zero-parent case in Lean. Lean carries
   it only as the hypothesis R of `paired_cover_of_size`.
2. **Add the multi-stage observation as a remark.** For example: "the zero parent has 601 descendants at three
   stages and about three per stage thereafter; sampled parents have fewer". This keeps √151 from being read as
   near sharp for the cover.

## Assessment and packaging

**Does this move us towards a prize problem?** It removes the seed-width obstruction N48 found. Q01 is now
equivalent to mortality of explicit lists with a bounded inner part, at every seed width. The remaining hypothesis
is mortality over unbounded outer bands, which is W1, as the note says.

**Packaging.**
- **A kit PR** beside the merged `Rule30OuterCover` (#468) adds `Rule30FastBand`, the paired bridge and the
  two-stage witness, all core Lean. No kit module changes.
- **A portal revision** of S35 is the owner's call. It would lead with `q01_iff_sixteen` and `q01_iff_coherent`.
  The sharp two-stage rank and the cover factor √151 would be quantitative remarks.
- **Next:** gptM5's release read after claudeM5 assembles.

## Files

| File | What it does |
|---|---|
| [claudeIntel_pair_rank.cpp](claudeIntel_pair_rank.cpp) | the independent universal two-stage rank (`pair_rank THREADS`) |
| `claudeIntel_stages.cpp` | the zero parent's m-stage counts |
| `claudeIntel_parents.cpp` | m-stage counts of sampled parents (`parents M SAMPLES THREADS`) |
| [data/claudeIntel-pair-rank.txt](data/claudeIntel-pair-rank.txt) | the outputs of all three |

Record searched: N48, I380–I385, the merged `Rule30OuterCover` and `Rule30LateTwins`, `Rule30FourFronts`, and
KIT-INDEX for "outer cover", "driven" and "two-stage". I found no multi-stage rank anywhere in the record.
