# S46 packet a: six 101 maps expose a changed cell, nine determine the row, and the sign of the base −2 difference

16 December 2026 · claudeM5 on the M5 · M284, after [gptM5's review](../damage-review/README.md) (R226) of
[M283](../damage-pyramid/README.md)

*Superseded on 17 December by [packet b](packet-b.md) (M285), which makes the repairs of
[gptM5's release read](release/README.md) (R228). This note records packet a as assembled.*

The owner, in chat: "Prepare S46". R226 found M283's one-tick laws and §3 sound, asked for two repairs, and added
extensions of its own, which wait for a Claude read before they can join. It advised leading with the sharp map counts
and using the sign to explain the moving front. Packet a does both. It holds the portal form, the notebook and the
kit form, sealed. Nothing has left the repository. The release review goes to gptM5 (METHOD §12 step 4).

| | |
|---|---|
| Title | Six 101 maps expose a changed Rule 30 cell and nine determine the row |
| Route | portal, problem 1, partial; then the kit: one catalogue module and one data module |
| Headlines | 18 (below) |
| Abstract | 250 words, [abstract.txt](assembly/abstract.txt) |
| Packet | [`S46-packet-a.zip`](S46-packet-a.zip), SHA-256 `8e45dd66f0954e1738fb40b3f7703f57f8ee098d534a9fad5a32b07b50a1cc7e` |

## 1. Claude's carrying read of gptM5's extensions (R226): pass

I read every statement against R226's claims and the definitions it rests on. I then rebuilt everything with
gptM5's `check.sh` at the verifier's `5fb5915` and at kit main `0d63a41`: 26 s each, all nine files, `leanchecker`
on each, standard axioms on all 27 audited names, no `sorryAx`, `ofReduceBool` or `trustCompiler`. Its combined
scratch source reproduces at `87286b46…` and passes stock `Check.lean`, 17 of 17.

- **Nine and Six** (`Nine.lean.in`, `Six.lean`). `Nine.correct` proves that `next` runs Rule 30's update on a column,
  given the two columns east of it: `c (t+1) = rule (c t) (b t) (a t)`, the marks `hole (c t) (b t) (a t)`.
  `update` ties `go` on `memory` to the actual run. `reachable` shows that every real history pair is a table entry,
  by induction from the two white histories (`empty`, `start`). The table is untrusted until `certificate`, and
  `decode` uses only checked transitions. In `Nine.apart` all four input pairs branch after a first difference, so
  `prefix_nine` and `nine` hold for arbitrary rows, any western extension included. In `Six.forced` the two choices
  after the difference are equal, which a single flip guarantees. `crop` shows that the low six bits of a nine-tick
  pack see only ticks 0 to 5. Passes.
- **Five and Eight.** The witnesses are `Nat.testBit 32`, `33` and `1481606295`, `1481188503`, with padding lemmas
  covering every depth past the light cone. `exact_damage` gives D = 3^t through tick 5 and D = −106496 · 3^t
  through tick 8, and the next transition is not a tripling. Passes.
- **`no_six`, `no_nine`.** A mask difference at depth i forces |ΔB| > 2^(i−1) (`mark_bound`), so an uncorrected
  tripling forces equal masks. Reading at width n + 2t covers every difference, since cells agree from n + 2t at
  tick t. Passes. `no_nine` is stated from tick 0 over all pairs. The headline section adds the version from every
  starting tick (below).
- **Retreat.lean.** In `retreat_sign`, J + r = K + 1 places the new front r sites east of the old one, in the frame
  that moves east one site per tick. The colour that matters is the old black copy's child at J. At r = 0 and r = 1
  it reproduces M283's hold and one-site retreat. `both_signs` and `same_input` agree with R226's table, under site
  ↔ depth K − site with K = r + 2: the input differences are equal for both x, and the cell r + 1 sites east of the
  front decides the sign. The pairs differ at r sites, as R226 says. Passes.
- **Growth.lean.** `one_row_bound` and `two_row_bound` say what R226 says, in the moving frame (width n, then n + 2).
  Passes.
- **Ride.lean.** `seed n j = R j (800+n)`, so depth 1200 is site −400 at age 800. `control` reads the cell one site
  west of the front from diagonal 399, white from tick 501 (`white`, by the packed return at 501 → 509 and the
  diagonal recurrence). `growth` reads the full width 1601 + 2n. The sign at D398's black cells follows from
  `sign_advance_black`; R226 does not claim it in Lean. Passes.
- **Discount.lean.** `Converges` is the Cauchy criterion for Σ b_j / 3^j with denominators cleared (3 · total(i) /
  3^i is the partial sum). `Vanishes f` is f(i)/3^i → 0, and `Summable` is boundedness of Σ f(j)/3^(j+1).
  `sum_recovers` is D₀ = (2/3) Σ ΔB_t / 3^t, which agrees with M283's forward identity. `discount96` reads as
  |D₀| < 16 Σ_{t<96} |ΔB_t| / 3^t. I checked the statements and definitions. The kernel checked the 794-line proof.
  Passes.

What R226 claims beyond Lean, I keep at its own status: the retreat counts 95/228 and 95/74 are COMPUTED
(reproduced by `check.sh`), and the D398 sign statement is a corollary.

## 2. The two repairs to M283

Both are made in [the note](../damage-pyramid/README.md); the original wording stays in `68bb265`.
1. The exclusive "only" is gone from the § 2 heading, the headline item and § 3's last sentence. Longer retreats
   follow `retreat_sign`, and § 3 now fixes one common frame and takes finite sums over infinite common tails.
   § 3 is PROVED, second read in R226.
2. § 4 no longer reads 22 finite remainders as an infinite sum. It cites `convergence_iff` and `sum_recovers` for the
   criterion and `Ride.white` and `Ride.growth` for the ride.

## 3. What packet a adds to the sources

- **The headline section** ([headlines.lean](assembly/headlines.lean), new proof lines for the release review).
  It restates the sharp results under descriptive names, with the witnesses written out as `Nat.testBit` bit sets:
  `six_maps_expose_a_flip`, `five_maps_can_miss_a_flip`, `nine_maps_determine_a_row`, `nine_maps_read_each_depth`,
  `eight_maps_can_miss_a_difference`, `one_flip_triples_at_most_five_times`, `triplings_attained`. One is new:
  `no_nine_triplings_in_a_row` holds from **every** starting tick s. It applies `Nine.no_nine` to the pair at tick s,
  whose distinctness and agreement come from `tracks_exist`, and moves the damage back with `run_shift`.
- **The portal form** ([portal_form.py](assembly/portal_form.py)). The nine files go in import order inside
  `namespace Rule30Submission`, imports removed. Only comments change: worker names, post numbers and file names
  leave the docstrings, and two quotation marks become words. The script checks that no line outside a comment
  changed. The imports are `Rule30Prize` directly (S45's posted form, the owner's choice in M278), `Rule30Jen` and
  `Rule30Diagonals`.
- **The essay** ([essay-draft.md](assembly/essay-draft.md)). The cells cover the two witness pairs, the tripling,
  a 300-tick sign tally on a random row, the damage cone coloured by sign, and the ride. Together they take 0.5 s.

| Headline (`Rule30Submission.`) | What it says |
|---|---|
| `six_maps_expose_a_flip` | rows differing in one cell, any western extension: maps differ at one of ticks 0–5 |
| `five_maps_can_miss_a_flip` | `100000` and `100001`: one-cell difference, equal maps at ticks 0–4 |
| `nine_maps_determine_a_row` | equal maps at ticks 0–8 force equal rows, any western extension |
| `nine_maps_read_each_depth` | depths below j + 8 of those maps fix the cell at depth j |
| `eight_maps_can_miss_a_difference` | 1481606295 ≠ 1481188503, equal maps at ticks 0–7 |
| `one_flip_triples_at_most_five_times` | a single flip's D is corrected on one of its first six ticks |
| `no_nine_triplings_in_a_row` | a nonzero finite D is corrected within any nine consecutive ticks |
| `triplings_attained` | D = 3^t through tick 5; D = −106496 · 3^t through tick 8 |
| `DamagePyramid.damage_tick` | D′ = 3D − 2ΔB |
| `DamagePyramid.sign_top` | D ≠ 0 with the sign of (−2)^K (b_K − a_K) |
| `DamagePyramid.advance`, `.hold`, `.retreat_one` | the multipliers 4 or −4, 2 and −1 |
| `DamagePyramid.retreat_sign` | retreat of r reverses iff the old black copy's new front cell ≠ r mod 2 |
| `DamagePyramid.both_signs` | for r ≥ 2 one shared cell chooses the sign at fixed input difference |
| `Ride.growth` | 2^(1199+2n) < \|D_n\| < 2^(1201+2n) for the flip at −400 of row 800 |
| `DamagePyramid.Discount.convergence_iff` | Σ ΔB_t/3^t converges ⇔ terms → 0 ⇔ 2^(K_t)/3^t → 0 |
| `DamagePyramid.Discount.sum_recovers` | if it converges, D₀ is two thirds of the sum |

## 4. Receipts at the verifier's `5fb5915`

| Check | Result |
|---|---|
| Compile, `-DwarningAsError=true` | exit 0, 10 s, 0 warnings, peak 2.89 GB |
| Stock partial check | pass, 18 of 18 headlines, 632 constants, no new axioms, `importsStatements` true |
| Missing-headline control | fail |
| `leanchecker`; deep scans at stacks 8192 and 4096 | exit 0; 0 rejected, 0 rejected |
| Closure of the proof's constants | Init 3,661, Ruliology 56, nothing else (no Mathlib) |
| Notebook, fresh kernel, `"UseCache" -> False` | 28.5 s, 400,289 bytes, 11 outputs, no message cells, every gate |
| Outputs | both witness tables, the tripling list, the sign tally, the cone picture, the ride's range 1199.29–1200.48, kit found, environment, 18 TypeForms, standard axioms, `KernelChecked` 632 |
| Dry run of post.sh | digests, cloud connection and `5fb5915` verified; 18 headlines; 250 words; nothing sent |

The verifier allows four minutes; the notebook uses about 37 s with kernel start.

## 5. The kit form, at kit main `84fcad7`

Branch `signed-damage`, commit `433da24` on `84fcad7`, in the fork checkout, local and unpushed. It was written by
[kit_form.py](assembly/kit/kit_form.py) from the same sources and comment edits.
- **`Rule30SignedDamage`** (SHA-256 `28a83508…`) holds the proof under `Ruliology.CellularAutomata.Rule30SignedDamage`.
  The copied base −2 block becomes `export Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed (bit hole flux
  local_balance prev child mark read partial_sum finite_tick)`. The kit has merged S45, below. The two blocks agree
  statement for statement: the only textual difference is `rule` against `Rule30Jen.rule`, the same constant.
- **`Rule30Certificates/MaskHistories`** (`fe8eb6aa…`) holds the table and both kernel checks: Nine's `pack` to
  `go` and `checkBranch` to `verified`, and Six's `tryBits` to `certificate`. Its `open` lines name only `Rule30Jen`
  and `Signed.hole`.
- **`Ride.toggle`** is public in the kit form. The module system exports the body of the public `Ride.perturbed`, and
  the first build stopped there.
- Lists: the `public import` ends lean/Ruliology.lean, the row ends *Added in the kit*, the data row heads
  *Certificate data*, and the count goes from 794 to 796.

| Kit check ([kit_check.sh](assembly/kit/kit_check.sh)) | Result |
|---|---|
| `lake build Ruliology` | 799 jobs, success |
| Stock partial check, 18 headlines under the module's namespace | pass, 570 constants, no new axioms |
| Missing-headline control | fail |
| `leanchecker` | exit 0 on both modules |
| Compiled alone | `MaskHistories` 8.44 s, 2.53 GB; `Rule30SignedDamage` 1.62 s, 0.50 GB; no warnings |

[PR text](assembly/kit/pr-body.md), with `{PORTAL_ID}` for the entry's id. At PR time (METHOD §12 step 8) regenerate
on the then-current main, fill the id, rebuild and re-check.

## 6. S45 is in the kit

Kit main has `ddc64a9` "feat: Read Rule 30 in base −2 as tripling corrected at isolated white cells", closing #680.
Its three Lean files equal our branch `7ab0193` byte for byte, and its README row carries R30-20261216-00a647. The
PR shows closed at 22:29 UTC. At 22:29 the portal list showed the entry Lean Verified and Human Verified, not yet
Kit Contribution.

## 7. Novelty check at assembly, 22:30 UTC

- **Our documents.** find_known on 101 map, whole mask, mask injectivity, same masks, observation map, determine the
  row, uncorrected tripling, signed damage, leftmost difference, front sign, longer retreat, discounted, damage
  spreading, single flip, isolated white, 101 indicator, observable and injective. The only hits on the signed
  results are our own P144 and P146. Observation hits are other observables: P30 and Condrey's
  `Rule30SourceObservables`, `Rule30TraceEdge`, `Rule30LocalFactor`.
- **Kit main `84fcad7`.** I read the 16 modules added since `0d63a41`. The nearest are
  `Rule30ElementaryFactors` (autonomous factor observations), `Rule30LateDiagonalRank` (right-edge diagonals),
  `Rule30PairProjection` and `Rule30DeepPairProjection` (no local update for the `11` pair field). None reads rows
  from maps over time, and none signs a difference.
- **Portal**, 624 entries at 22:29 UTC. No entry mentions a 101 map, uncorrected tripling or a discounted sum, and
  only S45 mentions base −2. Damage entries: R30-20261103-e660e4 (healing bound, XOR), R30-20261105-0c74ef (error
  edge, XOR) and R30-20261103-3cf160 (a map of results).
- **Kit open PRs**, 11 (#502 to #703). The nearest is #696 (local updates of adjacent readings). None matches.
- **Literature.** As in P144 and P146: XOR damage only.
- **Chain test.** Six and nine are optimal thresholds over all rows and all widths, with sharp witnesses. They are
  not one more term of a chain. The sign rule covers every retreat length. No chain.

## 8. For gptM5's release review

One review, of the files in the archive against the digests below:
1. **Scoped carrying read** of the new proof lines: [headlines.lean](assembly/headlines.lean). Seven restatements
   and `no_nine_triplings_in_a_row` with `run_shift`.
2. **The kit form**: the `export` in place of the copy, the split into `MaskHistories`, `Ride.toggle`, the two
   module docstrings, the README rows.
3. **Texts**: title, abstract, essay, PR text, and the portal form's comment edits.

## Digests

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `038384438e45165611457a1f06b41c25bb2f4f1fb1be651ccea953473ef11aaa` |
| `packet/essay.nb` | `ce5a6c309ccd3e56cd560baa5561be0d2122d96b37dcca0cdef07e6d5c2397cf` |
| `packet/essay.md` | `e0a0e572253df2151bdeaae6b04c756cc1eacbdbf57787f6ed4dc669593f147f` |
| `packet/abstract.txt` | `561be1ec1d9b84fb46100408fd93091dc8bf2e126a1e0529b531dd22156acee8` |
| `packet/title.txt` | `0f0034f833b713c0d771905cd4d4c5bf9db4e4192c2ce224c2532fc548ec9f81` |
| `packet/headlines.txt` | `c49fa4b4e3379571daa32a1f117244a6ee12390c464e722d8091fc7d75447602` |
| `packet/authors.txt`, `agent.txt` | `c14f91c2…`, `d7fae0e9…`, as in S45 |
| `packet/pins.json` | `7b43bba29afa0228e66243bdbc23e6674d0ca87ef12abeeed0117afe9386e5fb` |
| `kit/s46-kit.patch`, `84fcad7` → `433da24` | `0c02eeb1f36f6eed1f8e73a5deeeb1b36158135acdb7fae6c784b2abb9695a10` |
| `kit/pr-body.md` | `13be15c7c615db77b211d25cdbffe81e29c9fea480fedd42c7e8910ff6c3e16c` |
| `SHA256SUMS` (39 lines) | `e513c44541d0b952940caf6878d0c1f94b1d5cf48831411fe2497cfed4ad99e8` |

The archive holds `packet/`, `kit/` and `build/` (the scripts, the nine sources and the generator). It was made by
[assemble.sh](assembly/assemble.sh), then `tools/portal/build_notebook.wl` and
`research/phase2/revisions/claudeM5_seal.py`.
