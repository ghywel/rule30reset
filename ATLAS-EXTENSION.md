# One eastern row across successive Rule 30 observations

Extensions to Russell Foltz-Smith’s [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html), questions 1 and 3 · 22 December 2026

**Credits.** The questions are from the map, by Russell Foltz-Smith (un1crom), which pairs Foltz-Smith’s atlas with David L. Condrey’s [Proof Atlas](https://dcondrey.github.io/rule30/). For question 1 the map supplies the [slip deadline](https://un1crom.github.io/rule30/rule30-repeat-deadline.html) for the single seed, a bound on residence in A and the suggestion to keep one exterior across blocks. Condrey’s [study of the bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) supplies the four-tick graph, component A, the five-hit motif, the row 12002928 and the phase slip at distance 28. Condrey’s [safe invariants](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md) supply closed white sets of prefixes. Question 3 rests on Tigran Nersissian’s branching construction.

A finite strip can accept fresh boundary bits at every step. A genuine eastern half must supply all those bits from **one initial row**. Enforcing that distinction gives two results.

* **[Question 1](https://un1crom.github.io/rule30/rule30-research-map.html#wall).** Under the proposed single-seed `0111` tail, the first 20 eastern cells stay in component A from sample 31. Every sufficiently late deadline window specified below contains at least **four** disagreements at lag 112. Between groups of disagreements, the only long repeating patterns are white and the five-black-sample pattern observed by Condrey. One genuine externally driven east attains the four-slip bound between quiet stretches.
* **[Question 3](https://un1crom.github.io/rule30/rule30-research-map.html#alternation).** With an alternating centre, each of Nersissian's two projected return words can occur with its specified endpoint windows. **No two consecutive returns** can preserve all three windows on a genuine east, even an infinite one.

These results leave eventual periodicity of the single seed open. The second result concerns the boundary windows. If one keeps only the first eastern cell, all eight orders of three words have genuine finite witnesses.

## Conventions and evidence

Site 0 is the centre. White is 0 and black is 1. An eastern row fixes sites +1, +2, …, with site +1 in the low bit of any prefix integer. Sample words are printed in time order, earliest on the left. Number samples from zero.

| Centre supplied to the eastern half | One sample interval | 28 intervals |
|---|---:|---:|
| `0111` from its white phase | 4 ticks | 112 ticks |
| `01` from its white phase | 2 ticks | 56 ticks |

The eastern exclusions use finite exhaustion and the light-cone argument below. Lean checks the one-disagreement deadline and the fourteen-window result below directly from the proposed tail. It proves the classification, group costs and four-disagreement deadline with the finite eastern tests as explicit hypotheses. The alternating access bounds use direct enumeration, three proofs of unsatisfiability checked by both `cake_lpr` and `lrat-check`, and explicit attaining rows.

## 1. How often must the east change?

Assume the **single black seed** has a centre repeating `0111` from a white tick T. Put

    b(k) = cell at site +1 at tick T + 4k.

A **slip at k** means b(k) differs from b(k+28). This is [Condrey’s phase slip, §4](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md). Its first endpoint is T+4k. The lag is 112 physical ticks. The comparison says nothing by itself about the consecutive ticks in between.

### Entry time and the first black sample are different

Use [Condrey's four-tick graph and component A](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md). At each block apply

    x ← (2x + c) XOR (x OR floor(x/2))

successively for c = 0, 1, 1, 1. For a 20-bit vertex try every four-bit extension and retain the low 20 output bits. Write P for all vertices that can reach 825650. A is the subset also reachable from 825650. The counts are |P| = 592631 and |A| = 14179.

**Entry by block 31.** Every genuine eastern orbit that ever visits A first does so by 31. Every genuine orbit with infinitely many black samples stays in A from 31 onwards. These statements hold for arbitrary initial easts, finite or infinite.

1. Outside P, repeatedly delete sinks among vertices that can still reach a black sample, counting the current vertex. The set empties in 18 rounds. Leaving P makes the samples all white at most 18 blocks later.
2. Every predecessor of a vertex in D = P ∖ A is in D. For a putative visit to D at 31, initialise the 32 time layers with the sets of vertices that can reach D in exactly 31, 30, …, 0 steps. Widen and compare layers in both directions as described below. The fifth pass empties a layer. A later visit to D would also require a visit at 31.
3. The singleton has infinitely many slips by the western deadline below. Hence it has infinitely many black samples and cannot leave P.

The finite east 328466612686 first enters at 31 and exits at 53. Thus 31 is sharp for **first entry among orbits that enter**. Sharpness for permanent residence or for the singleton is unknown. Separately, retaining up to 32 sites and keeping cyclic strongly connected components with a black sample reproduces Condrey's 794849 states at width 32. They project onto only **5728** of the 20-bit prefixes, 716 black. This smaller set bounds late recurrence. The deadline 31 applies to A.

**A late entrance determines 42 samples.** Let r be the first visit, with r ≥ 24. If residence continues through r+6, then b(r−22) through b(r+19) is

    001 001 001 001 001 001 001 001 001 001 000000000000

In particular the entry prefix is 50744 and the entry sample is white. The next sample is black. To check this, put the last 24 pre-entry layers in D with their required remaining durations and the next seven in A. Five passes force the prefixes from r−6 through r+4. Propagate the final layer without further residence constraints to read through r+19.

If residence continues through r+35, retaining the sample history while propagating leaves precisely these six suffixes. Each has a finite witness. The replay uses a second, larger witness for the first line that also attains r=31.

| b(r+20) through b(r+35) | First slip starting inside A | Initial eastern integer |
|---|---:|---:|
| `0000000001001000` | r+7 | 1199766892676 |
| `0000000001010000` | r+3 | 1346680454824398 |
| `0000010010000000` | r | 2489595235544 |
| `0000010100000000` | r+1 | 255977144408 |
| `0000100100100000` | r+1 | 269808387294937550 |
| `1001010000000001` | r+1 | 9833306297052376 |

These witness rows are driven from tick zero. They need not have a past compatible with the single seed.

**In the map's black-sample convention**, put C = ⌈T/4⌉ + 2. There is a black sample j in permanent A with **j+1 ≤ C+46**. If r ≤ 23, use [Molina et al., `defect_window`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30QuantitativeMaskedJen.lean) with n=23 and lag 1. One of the unequal adjacent samples is black, both are inside A and the later index is at most 46+⌈T/4⌉+1. If r ≥ 24, take j=r+1 ≤ 32 by the displayed record. This replaces the map’s bound j+1 ≤ 1,048,575 C. Neither bound requires the entry sample itself to be black.

### What 100 quiet comparisons force

Suppose 100 consecutive comparisons agree and a genuine orbit stays in A for all 128 underlying samples. The underlying 128 samples must be entirely white or follow a rotation of

    1001001000000000101000000000

The black positions modulo 28 are 0, 3, 6, 16 and 18. This is [Condrey's observed motif, §3](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) up to rotation. His east 12002928 follows it inside A at samples 15 through 148, inclusive. The additional claim is that **the list is exhaustive** for the stated interval.

The graph on A admits 3253 different 28-sample words. Requiring every cyclic rotation to occur somewhere in that language leaves all white and 21 nonwhite rotation classes. Choose one phase in each class. A 128-sample repetition contains at least 101 consecutive samples from any chosen phase, since that phase starts within the first 28 positions. The common-exterior check excludes such a stretch for each of the other 20 classes. No minimality claim is made for 100.

### What one disagreement looks like

Slide a 28-sample window along b. Mark a start as a **match** if it gives white or any rotation of the pattern above. A slip at k ≥ 13 forces **14 consecutive failed starts** somewhere from k−13 through k+14. These are overlapping windows. They need not give 14 slips.

The 29 patterns are distinguished by any 14 successive samples on a common calendar. Two matching windows whose starts are at most 14 apart must therefore agree in phase. There can be no slip from the earlier start up to but excluding the later one. Either all starts k−13 through k fail, or the last match there must be followed by 14 failures.

Here is an exact example. Drive the finite east 4376908629123008917481190333061586491749648110879221399 with `0111`. All 43 samples occur inside A.

    samples     1000000000100100100000000010010010000000001
    start  0    1000000000100100100000000010
    start 15                   0100000000010010010000000001

There is a slip at 14. Starts 0 and 15 match, and exactly the 14 intervening starts fail. Thus the local guarantee is sharp even for a driven right half. It says nothing about earlier singleton ancestry. Conversely, once permanently in A, every failed start s implies a slip among comparisons s through s+99 by the classification.

A slip at index 14 or later actually forces **fifteen failed starts or one of two exact interruptions**. If the fourteen failures cannot extend in either direction, the matches on either side begin at j and j+15. Their thirteen shared bits agree. Among the 29 × 29 pairs of templates only two agree there and allow a slip between them. Counting left rotations from each window’s own start, these pairs are (18,17) and (2,5). They give exactly the same six slip offsets in the fifteen available comparisons, namely 0, 1, 4, 10, 13 and 14 from j. Both 43-sample records have genuine driven witnesses.

This alternative also holds on a finite centre segment of the single seed. For a ≥ max(T,176800), suppose the centre is white exactly on dates T+4k in [a, 2a−87444]. The fifteen failures or the two matches and all intervening failures have starting ticks in [a, 2a−87552]. Use the moving-edge witness at u=a+56, allowing fourteen sample steps to move back. The last start leaves 108 ticks for the last window. Lean proves this in `finite_alternative`, independently of the enumeration inside A.

### Leaving and returning has a cost

Take a nonempty group of slips with at least 100 quiet comparisons immediately before and after it, all within A. Compare the two periodic patterns on the **same** calendar of residues modulo 28.

| Before and after | Necessary number of slips |
|---|---:|
| White to white | Even, at least 4 |
| White to the five-hit pattern or the reverse | Odd, at least 5 |
| Five-hit pattern to any phase of itself, including the same phase | Even, at least 6 |

Along each residue class every slip toggles the bit. The weight of the nonwhite pattern is five, and distinct rotations differ in at least six places. This proves the bounds for different patterns.

For a return to the same pattern in at most four slips, each affected residue must toggle at least twice. Align the first changed output with position zero. The next 28 outputs, including that one, differ at zero and at most one further position h. There are 29 possible prior patterns and 28 choices of the change. Using the preceding 84 samples, the finite check excludes **810 of 812** cases. Only a white background with h=2 or h=3 survives.

We can determine the entire excursion when there are four slips. Each affected residue can have just one consecutive run of black occurrences, spaced 28 apart. Unequal run lengths would leave a final isolated black between at least 24 and 28 whites on its two sides. This is excluded. For equal lengths at least two, let Q be the 28-bit word with black at 0 and h. After 56 whites the next three blocks would start QQW or QQQ, with W the white block. The same check excludes both for h=2 and h=3. At this point the only possibilities are a single `101` or a single `1001`.

The full flanks give 128 whites on **each** side of the pair. Even 84 whites on each side of `101` are impossible in A. All of that word’s 28-sample factors occur in the graph, but requiring compatible prefixes across its 171 samples empties a layer.

**Exactly four slips therefore require a single `1001` between white stretches.** If the first slip is i, the two black readings are at i+28 and i+31 and the slips are precisely i, i+3, i+28 and i+31. **One genuine east attains this cost with both full flanks.** Give it the initial integer 972642040210275136858283123289591812653362, low bit at site +1 and white beyond, driven by `0111` starting white. The first 128 samples are white, then comes `1001`, then white forever. The only slips start at 100, 103, 128 and 131.

At sample 138 the low 27 bits equal 107551026. Under every four-bit extension at every block, those 27 sites range over a closed set of 27 prefixes, all white at site +1. Apart from the entry prefix itself, they are the 26 members of [Condrey’s closed set C₂](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md), and the certificate is Condrey’s. The 20-bit projections are 596274 and 694578, each with a path to 825650. From 825650 a path reaches the initial 20-bit prefix 721202. The trajectory supplies the rest of the paths in both directions, proving residence in A at every sample. The first 579 sites suffice to force the prefix at sample 138, since 579 = 27 + 4·138. Lean checks every finite continuation agreeing there in `four_attained`. The standalone `four.py` replays this and a second witness. The boundary here is supplied externally. Permanent white after the excursion would violate the next deadline for a single seed sustaining `0111`.

### Four slips in one deadline window

Join successive slips at index gaps of at most 100. A slip k ≥ 331 forces **four distinct slips within 300 samples of k**. If its group has at least four members, take four consecutive ones including k. Otherwise the extremes are within 200 of k, with at least 100 quiet comparisons on either side starting no earlier than 31. The preceding table rules that out.

For the singleton, the kit's [EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean), [SeedLeftSide](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30SeedLeftSide.lean) and [FourFronts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30FourFronts.lean) give one first endpoint in [u, 2u−87724] whenever u ≥ T and u+112 ≥ 176968. Use the 16-tick western clock through depth 87866. Through depth 58288 the age 77920 suffices. At larger depths the certified settling bound advances by at least one tick per depth up to 176968, which supplies the staggered ages required by `white_witness`.

Put u=a+1200. Three hundred sample intervals cost 1200 ticks in either direction. Consequently

**For every a ≥ max(T+124, 175656), at least four distinct first endpoints lie in [a, 2a−84124].** Their second endpoints occur 112 ticks later.

There is also a deadline independent of the eastern tests. Apply the one-slip result with u=a+52. For every a ≥ max(T, 176804), **14 consecutive failed starts** have their first ticks in [a, 2a−87564]. Moving back 13 sample dates costs at most 52 ticks. Moving forward 14 costs at most 56. This proof uses the western clock and the 29 explicit patterns alone.

The four-slip argument also preserves the map’s growing logarithmic saving. Let d be `offset 112` in [the map's fixed-lag proof](https://un1crom.github.io/rule30/assets/rule30-2026-12-09-p1/EdgeClock.lean). If a ≥ T+124 and a+1200 ≥ 2ᵈ, at least four distinct first endpoints v satisfy

    a ≤ v,     v + 3⌊log₂(a+1200)⌋ ≤ 2a + 3600 + 3(d+1).

This follows by applying that proof at a+1200. The calculations on finite prefixes still do not decide whether one finite eastern start can keep producing these groups indefinitely.

## 3. Which alternating returns can share an eastern row?

[Nersissian's branching construction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean) uses the 18-bit pivot 22119 with fresh inputs at site 19. The two return words have gaps `555553` and `555355` between black samples. A gap of five means five white-centre sample intervals, or ten physical ticks. The 28 steps in the return graph are 28 sample intervals, so a whole return occupies 56 physical ticks.

**No genuine east can have the pivot at ticks 0, 56 and 112** under an alternating centre beginning white. The first visit need only match the low 15 bits. Leave every intermediate sample free. Starting with all allowed prefixes at width w, try each possible bit at site w+1 on every tick, then reimpose the 18-bit pivot at each return.

| Retained width | Initial bits fixed | Tick 0 | Tick 56 | Tick 112 | Tick 168 |
|---|---:|---:|---:|---:|---:|
| 28 | 18 | 1024 | 150 | 146 | 146 |
| 29 | 18 | 2048 | 147 | 0 | — |
| 29 | 15 | 16384 | 147 | 0 | — |

The last two width-28 sets are identical. That relaxation admits arbitrarily many returns. Width 29 is therefore minimal for this test. Weakening the three visit widths to (14,18,18), (18,17,18) or (18,18,17) permits all three visits on actual finite easts.

### Exact access times from the kit's entry prefix

The kit obtains 49415 after 293 ticks of a driven empty east. Reset time here, with a white centre, **fix only these 18 bits and free the entire remaining east**. Minimise each row of the table separately over genuine initial easts.

| Observation | Earliest even start | Finish | Attaining eastern integer in hexadecimal |
|---|---:|---:|---|
| Pivot alone | 58 | 58 | `a0d24f732de2c00c107` |
| Pivot to pivot with `555355` | 94 | 150 | `81ddfa26f0c0df7d09c3b10f55bb40f9138910c107` |
| Pivot to pivot with `555553` | 114 | 170 | `4924925cd5f79bcc5b1666221f83e6e403d4c107` |

The published access controls reach the pivot after 52 ticks in the relaxation. Width 20 excludes all even starts below 58. A shrinking cone with a selector for each possible even start rules out **any** pivot pair 56 ticks apart starting at 58 through 92. A second cone excludes `555553` at starts 94 through 112. For last tick L, use L+18 initial eastern bits and lose one per tick. For each child, eight clauses encode the eight Rule 30 triples. The witness checks use the literal truth table.

The projection to site +1 alone matters. All eight three-word orders have genuine witnesses once the pivot windows are dropped. The two-return obstruction does not resolve infinite mixed orders at that projection.

### The other two blocks on the map

For the [98-tick swaps](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSwapBlocks.lean), even the projection to +1 has a finite limit. Start on a block boundary. Each block has gaps `35` or `53` followed by `355553555`. Put a black sample at the start and after each gap, sharing the final black with the next block.

**At most 83 consecutive samples** can agree with any choice of these blocks. The finite eastern row `0x15db6db6db6db6db6db712670efd67c4bcf8bb` attains 83 with `53` first and `35` second. In 84 samples the only variable positions are the pairs (3,5) and (52,54), with opposite bits in each pair. A single cone from 182 free bits to 16 after 166 ticks excludes all four orders. The companion `swap.py` replays this earlier result. No pivot or western restriction is used.

## Reproduction and limits

For the 0111 calculations, each time layer holds a superset of possible row prefixes. To widen it, append both values of every exposed bit. A width-w prefix determines w−4 output bits exactly after four ticks. Compare successive layers on all shared sites and remove prefixes without compatible partners, forwards and backwards. This cannot delete a genuine orbit. An empty layer proves exclusion. A surviving layer needs a separate witness.

The companion `ATLAS-EXTENSION.zip` contains this note, the independent C++ and Python quiet-interval checks, entry and projection checks, the Lean proofs and sharp example, the alternating-return programs, hashes and run records. With checkout [89a5cce of the Prize Kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/89a5cce47c98980d9b0cf29176bb81c6856790dd), Lean 4.35.0, Clang with C++17, Python with NumPy and SciPy, CaDiCaL, cake_lpr and lrat-check, run from the extracted directory

```sh
shasum -a 256 -c SHA256SUMS
bash verify.sh /path/to/Rule30PrizeKit "$(mktemp -d)/check"
```

The definitions in `Rule30Quiet.lean` named `QuietTest`, `Tests` and `Ends` specify the external inputs. `off_deadline`, `finite_alternative` and `four_attained` need none of them. The two quiet-interval programs share the mathematical reduction. The LRAT checks certify the finite Boolean formulas. The translation to Rule 30 uses the cone argument above. No claim here refutes the strip theorems or proves that either proposed centre tail is unreachable from the single seed.
