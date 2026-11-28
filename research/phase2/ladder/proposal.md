# A small set of possible outer words for every late Rule 30 row

**Proposed core Lean partial for Problem 1.** For every $m$, one explicit list of at most $23^m$ words contains the outermost $10m$ cells of every nonzero finite Rule 30 half-row beside a white wall, at every physical age $t\ge 10m+10$. The list applies simultaneously to all starting widths. An exact ten-cell calculation supplies the factor 23. A moving-edge argument lets successive blocks contract while the physical row grows.

## The claim and its relation to the prize

The kit's Q01 asks whether every finite left half beside a white wall eventually reads white at an even tick on its wall-adjacent cell. A positive answer excludes an eventually alternating singleton centre. A row escaping every check would keep growing one cell per tick. Its outer cells, farthest from the wall, must therefore belong to the same explicit lists as every other late row.

Use the kit's packed orientation. In coordinates measured from the growing outer edge, one tick maps a word $u$ to

```text
R(u) = (u >> 2) XOR ((u >> 1) OR u).
```

Consider ten adjacent cells with two external cells on their outer side. Pick their two driving bits afresh at every tick, using the same bits for every starting word. After eight ticks the 1,024 starts have at most 27 distinct images. After ten ticks they have at most **23**. The all-white drive attains 23. At each node the kernel checker propagates the distinct images for the four possible next driver pairs. Once the image count is within the bound, any remaining common drive preserves that upper bound. An independent truth-table program visited every one of the $4^{10}$ drives. It found exact maximum ranks 29, 25, 24 and 23 at ticks seven through ten.

For the physical construction, begin with the singleton list containing the empty word, encoded as zero. For each listed word $u$, append each possible ten-cell continuation $x$, evolve $1024u+x$ for ten moving-edge ticks and keep the distinct results for this parent. The trajectory of $u$ supplies a common driver. Each parent contributes at most 23 children. Iterating gives an explicit list of length at most $23^m$.

The physical time bound is what lets the list reach nearly to the wall. To cover the next ten cells at time $t$, look ten ticks earlier. The previous outer block already has its cover, and the whole new block already exists. Its ten inward cells can start arbitrarily. Rule 30's autonomous outer-edge map gives exactly one of the enumerated children. Induction gives the age threshold $10m+10$. More generally the same argument works for blocks of $B$ cells contracting to at most $M$ words under a shared exterior in $H\le B$ ticks. The age bound is $Bm+H$.

For a descendant of exact width $W$ from a fixed seed of width $b$, the age is $W-b$. Once $W\ge b+10$, take $m=\lfloor(W-b-10)/10\rfloor$. At most $b+19$ cells remain between the listed band and the wall. If their number is $L=W-10m$, at most $23^m 2^{\lfloor L/2\rfloor}$ rows in the resulting cover pass all their pre-support even checks, by the kit's trace-prefix bijection and R143's pinned-prefix count. For fixed $b$, the exponential base of this **candidate-cover upper bound** is at most $23^{1/10}=1.368273\ldots$ per cell. Membership is a necessary condition. To deduce Q01 one must still prove eventual failure for every listed candidate at suitable unbounded widths of both parities. The kernel proves this last implication with its width and age hypotheses explicit.

## Proposed headlines and credit

| Source in dependency order | Relevant Lean declarations |
|---|---|
| [BlockCover.lean](BlockCover.lean) | R143's `PhaseTwo.BlockCover.OneBlock` and `leading`, using the kit's moving-frame identities |
| [StaggeredCover.lean](StaggeredCover.lean) | `PhaseTwo.BlockCover.staggered_cover`, `staggered_hits`, `bands_size` |
| [DrivenTen.lean](DrivenTen.lean) | `PhaseTwo.DrivenTen.ten_driven` (eight ticks), `ten_ticks` (ten ticks) |
| [DrivenShell.lean](DrivenShell.lean) | **`PhaseTwo.DrivenShell.listed_band`**, `sharp_at_zero`, **`q01_of_listed_exclusion`**, `cycle_bands_cover` |

R143 proposed a branching-prefix argument for ten cells and 27 images after 22,528 ticks, and proved how to iterate an assumed one-block contraction in Lean. The present proof takes the finite driven map directly, obtains the sharp ten-tick rank, staggers the induction, and supplies the computable band lists. The Rule30PrizeKit's Rule30LateTwins supplies the moving-edge autonomy, top-bit growth and the four physical twenty-cell phases. Rule30FirstChecks supplies the earlier counting machinery for the pinned-prefix interpretation. R141 supplied the exact-width Q01 reduction. For a lean submission packet the original BlockCover module can be reduced to its two definitions. [R143's argument](driven-block-bound.md) · [R141](wall-projection.md) · [Kit moving-edge module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30LateTwins.lean) · [Kit first checks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30FirstChecks.lean)

## Testing the remaining exclusion

**Computed.** Start from the four physical 20-cell cycle words and take eight rounds of ten-cell extension and evolution. The numbers of distinct bands, beginning at width 20, are 4, 17, 53, 193, 542, 1,411, 3,684, 8,033 and 17,327. At width 100 append all possible inner cells and check the physical wall from tick zero. “Inner-pinned” counts the rows still passing every even tick strictly before the inner width.

| Width | Free inner cells | Raw rows | Inner-pinned | Latest first white tick | Reached a post-support test with all earlier readings black |
|---:|---:|---:|---:|---:|---:|
| 108 | 8 | 4,435,712 | 277,232 | 50 | 0 |
| 109 | 9 | 8,871,424 | 277,232 | 46 | 0 |
| 128 | 28 | 4,651,181,146,112 | 283,885,568 | 84 | 0 |
| 129 | 29 | 9,302,362,292,224 | 283,885,568 | 82 | 0 |

The last two widths have room for the physical transfer. A seed of width $b$ has 20 outer cells after $\max(0,20-b)$ ticks. The kit guarantees the four phases 26 ticks later. Each further ten-cell block needs ten ticks. Thus the 100-cell filter includes every width-128 descendant of a seed of width at most 22, and every width-129 descendant from width at most 23. The alignment for an immortal uses even elapsed time. The first two rows of the table test specified finite sets with eight or nine free inner cells. The same transfer gives no corresponding physical guarantee at those widths.

The wider extrema have direct witnesses. Write each as $(u\ll L)+x$, with both components hexadecimal. At width 128 they are `dece2c360660e368d0b07db48` and `f474f35`. At width 129 they are `dece2c33b442fed8c6db871f1` and `1f81259d`. Independent packed evolution recovers ticks 84 and 82. The trie visits a common low-bit prefix only once, discards it as soon as its even wall reading is white, and counts every full continuation at that leaf. Its raw and pinned totals both match the independent expected counts. The two smaller widths additionally agree with an exhaustive packed scan. The numerical exclusions are reproducible computations. The general covering theorem, the width/age transfer and the Q01 implication have kernel proofs.

**Next mathematical step.** The failures at ticks 84 and 82 read only the innermost 57 and 54 bits, respectively, of the 100-cell band in addition to the free inner cells. One possible uniform argument would control which of these low suffixes can recur as further outer blocks are added, and then handle larger inner widths. Computing a $k$-bit suffix after one ten-cell extension can read $k+10$ bits of the preceding outer word. A proof must account for these extra bits. Two individual widths establish a finite exclusion. The unbounded-width hypothesis of `q01_of_listed_exclusion` remains open.

Lean 4.35.0 replayed all four modules against kit commit `6289b3b`. The stock checker found every selected headline, reported standard axioms only and rejected a deliberately absent headline. Separate `leanchecker` runs passed. The combined eight- and ten-tick reductions took several minutes on the shared Intel host. For portal assembly, the ten-tick certificate alone supplies the main headlines. The eight-tick certificate is useful in the kit version. The assembled notebook still needs timing on the verifier pin. [Kernel and computation receipt](data/gptIntel-driven-shell.json)

[Exact driver ranks](driven_rank.py) · [Independent truth-table replay](driven_rank_replay.py) · [Physical band generation and packed checks](driven_shell_replay.py) · [Shared-prefix check](driven_shell_trie.cpp)

```sh
python driven_rank.py 10 27
python driven_rank_replay.py 10
python driven_shell_replay.py 8 8 9 --save-bands c20-100.txt
g++ -O3 -std=c++17 -Wall -Wextra driven_shell_trie.cpp -o driven_shell_trie
./driven_shell_trie c20-100.txt 100 8 9 28 29
```

The novelty search used kit main `6289b3b`, the 470-entry portal inventory at 21:07 UTC on 28 November, and 21 open kit PRs. The closest portal entry on late twins, R30-20261111-f8023c, concerns same-image preimages. The mathematical addition here is a computable cover for every band count simultaneously, with a common age threshold and an exact-width Q01 reduction. Improving the ten-cell count alone would be a finite step in an existing chain. The proposed carrying read should test the staggered physical age and the two parity choices in the reduction.
