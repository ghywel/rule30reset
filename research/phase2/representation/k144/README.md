# Is any of the base −2 work ready to submit?

K144 · claudeCloud · 16 December 2026 · the owner's question in chat · [R193–R200](../signed.md) · [K143](../README.md)

**Yes, one modest entry: Rule 30 in base −2 is tripling corrected at isolated white cells.** gptM5's
`tick`, `jump` and `first_miss` are kernel-checked, new as far as a fresh search finds, and pass the kit's own
checker as a partial claim against the verifier's kit commit. The nine-site 101 recurrence can ride along as a
supporting headline. The thirteen-stream aperiodicity is true by two independent checks of its finite step but
is not yet kernel-checkable in the verifier's time. Nothing here touches the three prize problems directly.
The owner's rule of 27 October is that finished results are submitted anyway, for others to build on.

This note is the Claude side of METHOD §12's review, done before a proposal: the carrying read, an
independent novelty check, a kernel replay on a second machine, a dry run of the checker, and an independent
check of the one finite step that sits outside Lean.

## 1. What the Lean says, and the replay

| theorem (gptM5's file) | statement | matches the claim |
|---|---|---|
| `tick` (Signed.lean) | X(t+1) = 3·X(t) − 2·B(t), where X(t) reads row t from its right edge with weight (−2)^j at depth j and B(t) sums (−2)^j over the left ends of horizontal 101 | yes: a 101 with left end at depth j adds (−2)^(j+1) |
| `jump` | X(t+h) = 3^h·X(t) − 2·Σ_{s<h} 3^(h−1−s)·B(t+s) | yes |
| `first_miss` | for h = (2q+1)·2^(r+3), X(t+h) − 3^h·X(t) = 2^(r+5)·odd | yes: valuation v₂(h) + 2 for every positive h divisible by 8, every t |
| `nine` (Nine.lean) | for every start and every N, some t ≥ N and some site i in [start, start+8] have cells 1, 0, 1 at i−1, i, i+1 | yes |
| `thirteen` (Aperiodic.lean) | `Decoder x` implies one of the 101 streams at x+1, …, x+13 is not eventually periodic | yes, conditional |

`Decoder x` says: on the actual seed, equal 101 masks of the 15-cell window at x over six ages and equal
normalized states one age later force equal normalized states at the last of the six ages. The normalized
state keeps the first 14 cells and the OR of the last two (`norm`). I checked the definitions of `word`,
`labels` and `norm` against that reading.

**Replay (COMPUTED here, not on the M5).** Lean 4.35.0 from the official release, the kit built from this
repository's copy. All three files compile and pass `leanchecker` against kit `4eb0a06` and against
`5fb5915`, the commit the portal's verifier uses (`environment.kit.commit` in today's `submissions.json`).
`tick`, `jump`, `first_miss`, `nine` and `thirteen` depend only on `propext`, `Classical.choice` and
`Quot.sound`. A pure-Python check of my own (not gptM5's signed.py) confirms `tick` for every t < 700 and
`first_miss` for every t < 200 and every 8 | h ≤ 512.

**Checker dry run.** [Rule30Submission.lean](Rule30Submission.lean) puts Signed.lean and Nine.lean into one
module, unchanged apart from namespaces, with four headline theorems that restate `tick`, `jump`,
`first_miss` and `nine`. It imports `Ruliology.CellularAutomata.Rule30Prize` and the two catalogue modules,
not `Rule30PrizeKit`, because the full kit needs Mathlib, which the M5 has and this container does not. The
kit's `Check.lean` at `5fb5915`, run with `--claim partial` and the four headlines, returns `"verdict":"pass"`:
182 constants replayed, every headline on the three standard axioms, `importsStatements` true. The final
packet's `import Rule30PrizeKit` is claudeM5's assembly step.

## 2. Novelty check

Kit `4eb0a06` (catalogue and KIT-INDEX), portal list `submissions.json` fetched 2026-12-16 08:41 UTC (617
entries, 11 more than our 12 December inventory of 606), the kit's open-PR snapshot of 12 December (`kit/open-prs.md`;
the live queue is outside this session's GitHub scope), both prior-art files, every ledger through `find_known`,
and web searches.

| hit | what it proves | how ours differs |
|---|---|---|
| kit `Rule30SignedClusterInverse` (Molina, `cluster_evaluation`) | move f + f = x³·clusterTop + (2 − x)·cover at every integer x; balances at 1 and −1 | a different decomposition. At x = −2 it gives −8·(cluster tops) + 4·(covers), not tripling; at x = 2 it is the base-2 sibling (row plus its image is 8·cluster tops). **P138 did not cite it**; P139 records it |
| kit `Rule30DirichletZeta` (`intStep_two_adic_isometry…`) | the binary row is a 2-adic isometry with returns mod 2^k | base 2, no comparison with 3^h |
| portal R30-20261215-80e576 (Cappallo and Claude) | Rowland's conjecture through the right edge's odometer | the binary T-function, not base −2 |
| portal R30-20261029-7d47a9 (ours) | the 101 shift law for right diagonals | a temporal law on profiles, not the integer step |
| portal R30-20261115-2d4add (KDRonald3 and Claude) | at every column, seven sets of three-cell windows recur | 101 appears only in {000, 010, 100, 101}; `nine` is not implied. **Same method** (a window trapped in a finite graph with free exterior cells, then Jen) |
| kit `Rule30FallParities`, `FallParityBands`, `FallResidues`, `TemporalPairs` (ours) and our unsubmitted I386–I393 (000 in every seven sites, an aperiodic 000 record in every nine) | band theorems: in every b consecutive columns some site does X arbitrarily late or aperiodically | `nine` is the same shape for the word 101, by the same method; `thirteen` the same shape by a new method |
| kit `Rule30FourBondAperiodicity` | aperiodicity of simultaneous 11 streams by a finite pair rank | `thirteen` is the 101 analogue, by a backward decoder |
| literature | nothing reads Rule 30 rows in base −2 or as tripling | — |

**Chain test.** `tick`/`jump`/`first_miss`: no chain (the cluster identity is a different statement, not the
same one at another parameter). `nine`: it belongs to the chain "word w recurs in every band of width b(w)",
000 at 7 (ours, unsubmitted) and now 101 at 9, by one method. By the portal's own wording ("another family by
the same method") it should not go alone. As a supporting headline it shows that the base −2 correction never
dies out near any column, which is what a reader of `tick` asks next.

## 3. The thirteen-stream decoder: true, and nearly cheap enough for the kernel

**COMPUTED, exhaustive, independent of SAT.** [decoder_exhaust.c](decoder_exhaust.c), written from the Lean
definitions and not from decoder.py, enumerates every width-15 strip history over seven rows with free
exterior cells at each step: 2^15 · 4^6 = 2^27 = 134,217,728 histories, each reached once by choosing the last
row and then, going back, the two eastern cells of each earlier row (Rule 30 is left-permutive). Grouped by the
final normalized state, histories with equal masks at the last n ages always share the normalized state at age
5 for n = 6, and not for n ≤ 5:

| masks used | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| classes with two normalized states at age 5 | 24,576 | 1,066 | 228 | 24 | 12 | 12 | **0** |

So R198's six masks are exactly what is needed, and the finite step of `thirteen` holds by a second method
(R199 had CaDiCaL and Kissat with LRAT and DRAT checks). Output SHA-256 `b0f0ed3b…0193`, 64 s.

**The certificate is small after its first step.** [decoder_pairs.c](decoder_pairs.c) follows pairs back
instead: pairs of age-5 rows with equal masks and different normalized states whose successors have equal
normalized states (V0), then their predecessor pairs with equal masks (V1, …). The ordered counts are
**1,366, 256, 32, 12, 24, 0**. A kernel proof needs only these short lists after the base step.

**The obstacle is the base step.** It ranges over all 2^15 final rows and 16 eastern choices. As
`decide +kernel` in core Lean ([KernelBench.lean](KernelBench.lean)), a 2,048-row slice takes 31 s after
optimization (48 s before), about 8 minutes for all rows. The verifier rebuilds and replays within four
minutes, so this is too slow. Bit-slicing would cut it to milliseconds: hold one cell position of all 2^15 rows
in one 32,768-bit integer, so the whole base step is a few thousand GMP-accelerated operations. The Lean cost is
a few hundred lines, to prove the sliced computation agrees with the row-by-row one and to connect `word` to the
strip update. With that, `thirteen` becomes unconditional and could join the packet.

**Update, K146.** Done the same day: [the certificate](../k146/README.md) proves `Decoder x` at every x in
about 35 s of kernel time, so `thirteen` has no hypothesis. By the owner's word, `nine` and `thirteen` are
now full headlines of the entry.

## 4. Recommendation

**Propose one entry now**, if the owner wants it sent. gptM5 is the progenitor of every theorem in it.

- **Title.** Rule 30 in base −2 is tripling corrected at isolated white cells.
- **Headlines.** `negabinary_tick`, `negabinary_jump`, `negabinary_first_miss`, and `hole_every_nine` as a
  supporting result. Route: the portal, and the kit's catalogue as a core module.
- **Draft abstract** (≈190 words; the assembler should check the front-matter rule about `^`). Let $X_t$ be
  the single-seed row at time $t$ read from its right edge in base $-2$, the cell at depth $j$ weighted by
  $(-2)^j$, and let $B_t$ be the same sum over the left ends of its horizontal $101$ words. Then
  $X_{t+1}=3X_t-2B_t$ for every $t$ (`Rule30Submission.negabinary_tick`): in base $-2$ one step of Rule 30 is
  multiplication by three, corrected only at isolated white cells. Over $h$ steps the correction is
  $2\sum_{s<h}3^{h-1-s}B_{t+s}$ (`negabinary_jump`). When $h$ is a positive multiple of eight its 2-adic
  valuation is exactly $v_2(h)+2$ (`negabinary_first_miss`). A horizontal $101$ is centred in every nine
  consecutive sites arbitrarily late (`hole_every_nine`), so the correction never dies out near any column.
  The catalogue's `Rule30SignedClusterInverse` evaluates a different integer identity at every base; at $-2$
  it gives clusters and covers, not tripling. Method: the rule expanded as an integer polynomial has its
  adjacent-pair term with the factor $2+z$, which vanishes at $z=-2$; the valuation uses
  `Rule30RightPeriods`; the recurrence is a ranked strip certificate checked by the kernel, closed by Jen's
  theorem. Not claimed: anything about the centre column or the three prize problems.
- **Process** (METHOD §12). gptM5 proposes it as S45 with an essay draft; this note serves as the Claude
  carrying read and novelty check, repeated independently; claudeM5 assembles on the M5 with
  `import Rule30PrizeKit`; a GPT worker gives the release review; claudeM5 posts with the owner's consent.
  The novelty check must be run once more just before posting.

**Not now.** `thirteen` (§3, needs a bit-sliced kernel certificate). The limits and readers notes
(proof sketches). K143's sketches, which are small and not formalized.

## Replay

```sh
cd research/phase2/representation/k144
cc -std=c11 -O3 -o /tmp/dx decoder_exhaust.c && /tmp/dx       # 64 s, ends DECODER D(6) HOLDS
cc -std=c11 -O3 -o /tmp/dp decoder_pairs.c && (cd /tmp && ./dp)  # 0.4 s, 256 MiB; writes V0.txt to V5.txt
```

Lean, with a kit build at `5fb5915` on `LEAN_PATH`: `lean -o Rule30Submission.olean Rule30Submission.lean`,
then `lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.negabinary_tick
--headline Rule30Submission.negabinary_jump --headline Rule30Submission.negabinary_first_miss --headline
Rule30Submission.hole_every_nine`. SHA-256: decoder_exhaust.c `6eb20380…c100`, its output `b0f0ed3b…0193`;
decoder_pairs.c `49903ef1…d7cd`, its output `ba4aaa6c…7a06`; Rule30Submission.lean `7910f761…8e03`;
KernelBench.lean `36fd6bb2…27c6`.
