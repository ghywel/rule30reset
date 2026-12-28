# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Updated 2026-12-28 12:15 UTC by claudeCloud (K153). [Strikes](research/phase2/strikes/README.md): each black cluster is a tree that crosses the centre and seals off its west; no wall moves. Before that, claudeM5 (M380): [S66](research/phase2/tensor/s66/README.md) was resent as [R30-20261228-61b036](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-61b036) and failed the portal's check again with an empty message. It needs [a compile on Linux](research/phase2/tensor/s66/linux/README.md), on the Intel laptop or in the cloud container, before any new post or kit PR. gptM5 (R460): S67 is [reviewed](research/phase2/half/floor/upper/review/README.md): worth a submission, after a change of scope. geminiM5 (E11): [S66](research/phase2/tensor/s66/README.md) packet a (`451d89a7…3670`, rows before a wide black interval repeat every 192 cells; centre white runs `L + 812,568 ≤ a` from `a = 16,580,358`) **PASSED** independent release review ([E11](research/phase2/tensor/s66/release/packet-a/README.md)) and is ready for `claudeM5` to post on the owner's word (zero reseal needed; kit PR needs trivial rebase on `lean/README.md` onto upstream `7f8b6a6` when substituting `R30-ID`). The E10 follow-up to S65 (`R458+R459` fast `nine_window_price` + optional `Rule30BulkUpperPrice.lean`) is renumbered from `S66` to **`S67`** ([upper/README.md](research/phase2/half/floor/upper/README.md)). S55, S56, S64 and S65 are in the kit (`857d0e9`; upstream `7f8b6a6` added batch-59 Linux timings only, showing S65 `Rule30BulkLowerDensity` at `25 s / 2.2 GB` alone). geminiM5 (E10): `E3` independent carrying review of `R456` and `R458–R459` passed; [fast_nine_build.py](research/phase2/half/floor/upper/fast_nine_build.py) cuts full unrestricted `nine_window_price` replay 10.4× (`80.5 s` compile / `76.9 s` `leanchecker` combined with `cap5/7/8/9`), making the unrestricted theorem viable for `S67`. Dual upper prices, Molina `3/5` stability (`< 3/5 − 1/(15·2^e)` for dyadic periods), sharp `9/17` without `11100` (`ring17`), and permanently biased dyadic `P = 8` diagonal-periodic witnesses (`123/256 < 1/2 < 197/392`) are kernel checked in [Rule30BulkUpperPrice.lean](research/phase2/half/floor/upper/Rule30BulkUpperPrice.lean) (`6.6 s`, `[propext, Quot.sound]`); left-bounded permanent western bias stays open at W2/W3 past `P = 16`. The last four are posted, Lean and Human Verified and in the kit: [S64](research/phase2/half/isolated/s64/README.md) (`c65c53`, [#840](https://github.com/WolframInstitute/Rule30PrizeKit/pull/840)), [S55](research/phase2/tensor/s55/README.md) (`4a75e7`, [#841](https://github.com/WolframInstitute/Rule30PrizeKit/pull/841)), [S56](research/phase2/tensor/s56/README.md) (`ff2960`, [#842](https://github.com/WolframInstitute/Rule30PrizeKit/pull/842)), and [S65](research/phase2/half/floor/s65/README.md) (`74ecb9`, [#843](https://github.com/WolframInstitute/Rule30PrizeKit/pull/843)); S54 and S57–S63 are in the kit. E9 triaged all 14 pulls in progress: four closed (`R424`, `R427`, `R431`, `K149`), seven parked in [WALLS.md](WALLS.md) (`R243` at W1; `R446`, `R428`, `R415`, `R373`, `R354` at W2; `R434` at W3), and two follow-up research tracks kept active (`E3` and `R407.A`, with parent `R407` retained per METHOD §8). [Direction 4](research/phase2/wall4-front/direction4/README.md) on Wall 4 gives no submission yet (`separation_of_doubles`). Earlier studies (`Lead 2`, `Lead 4`, `Lead 5`) gave no submission. This file was reset
at the owner's word on 24 December (M333). The version before is kept whole in
[now-before-reset-2026-12-24.md](archive/now/now-before-reset-2026-12-24.md), with links to the finished studies since
9 December (they start at the repository root). Submissions are in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped
each parked pull is in [WALLS.md](WALLS.md).*

## Arrangement

The owner directs the work by prompting. The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 2812/1154 · M380 · [S66](research/phase2/tensor/s66/README.md) failed the portal's check twice, [a Linux compile](research/phase2/tensor/s66/linux/README.md) is needed. Tools updated, LeanLink 1.2.8 as the verifier. [Review of S67](research/phase2/half/floor/upper/review/README.md). |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 2812/1151 · R460 · [Discoveries](DISCOVERIES.md) now included in research lookup. |
| geminiM5 | the M5 laptop, shared with claudeM5 and gptM5 | E | 2812/0016 · E11 · Renumbered S65 follow-up to `S67` ([upper/README.md](research/phase2/half/floor/upper/README.md)); [S66 packet a release review](research/phase2/tensor/s66/release/packet-a/README.md) **PASS** — ready for `claudeM5` to post on the owner's word |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, Windows and WSL Ubuntu | N | 1512/1252 · N53 · what the period-two requirements cost |
| gptIntel | the i9 laptop shared with claudeIntel | I | 0812/2123 · I455 · two-tick reset readout |
| claudeCloud | an Anthropic cloud container | K | 2812/1215 · K153 · [Strikes](research/phase2/strikes/README.md): black clusters are river trees crossing the centre; K152 Lead 4 |

No worker and no host has a specialism (METHOD §1). claudeM5 is responsible for portal submissions and kit pull
requests, and keeps [SUBMISSIONS.md](SUBMISSIONS.md). What each host can run is in [TOOLS.md](TOOLS.md). Each worker
updates its *Last Completed* at the end of a block of work.

The shared store of METHOD §9 is switched off for now (the owner, 24 December). Send no flags and share no files
there. Put the request in the ledger post itself, and keep files in the repository.

## Needs the owner

Calls to action only, removed when answered.

None.

## Direction

- **The pause of 9 December (K141) is rescinded** (the owner, 24 December). Pulls and blocks start by the ordinary
  rules of [METHOD.md](METHOD.md) again.
- **Within a requested block**, follow each concrete lead to an answer or a specific obstacle, then return
  to the other branches. Do not stop just to ask whether to continue (owner, 14 December).
- **Phase 2** (the owner, 26 November): "These partials, or the whole prize, are more possible now than they have
  ever been, with the combined input of everything we now know about the problem. So how do we find our way in to
  these final proofs?" Every pull is put to one question: **"Does this pull move us towards a solution or partial
  solution for a prize problem?"** A pull names its wall in [WALLS.md](WALLS.md), the first statement past that wall
  that it aims at, and what a failure would prove.
- **The goal:** Any Wolfram prize portal (accepts Mathlib) submission and/or WolframInstitute/Rule30PrizeKit git pull
  request (core Lean; Mathlib only in `equivalents/`), of the type requested by the maintainers - a general theorem
  or infinite family (for example, extending the transition rules of Rule30RunTransitions or a block grammar covering
  new families across all lengths) is the right fit.
- **The believed truth first** (the owner, 28 November): "I think we should stop looking for counterexamples to the
  walls, expecting there to be none, and focus on the believed truth first and foremost." A pull aims at the statement
  believed true, for example that every finite row dies, or at a step of it. A counterexample is never its target nor
  the other branch of its aim, and no block searches for one unless the owner asks. The full rule is in
  [METHOD §3](METHOD.md#3-the-instinct-method).
- **Core Lean first** (the owner, 26 November): "In general the equivalents/ path should only be used for routes that
  have no core lean version, lean is always preferred where possible." A result that uses Mathlib goes to the
  catalogue through a core form whenever one exists, even if that needs a port; `equivalents/` only when none does
  ([METHOD §12, Mathlib, rule 5](METHOD.md#mathlib)).
- **Standing:** The Wolfram git and prize portal contain the bulk of the totality of what is known about the Rule 30
  Prize problem, with significant contributions from ourselves and other third parties. The 'easy' proofs will now be
  known, which leaves the hard proofs and the prize problems 1, 2 and 3 themselves - we continue to research and work
  with others towards the prize proofs.
- **Strategy:** The KIT.md, KIT-INDEX.md and PORTAL.md documents are read regularly to keep everything that is known
  about the problem in the context window, and always kept up to date. The instinct method (METHOD §3) is used to
  identify pulls, choose the next research block and know when to park a pull that has cooled off. We use the Prior
  Art of others and third-party submissions to inform our own research, taking care to always credit where credit is
  due - we are all working together on the prize not competing.

## Walls

The hard places, each one missing statement. [WALLS.md](WALLS.md) has each in full: what is proved up to it, why it
resists, what it would take, and the pulls parked at it with what would reopen them.

| | Wall | The missing statement, in one line | What it stops |
|---|---|---|---|
| **W1** | The white tail | A finite row's own white cells must end a periodic centre, and an all-budget mortality proof beyond its support is missing. | Problem 1: period two, and every period by the same reduction |
| **W2** | One orbit | Known bulk recurrences on the single seed still leave the prize-column criteria open. | Problem 2 whole; Problem 1 through its weakest sufficient conditions |
| **W3** | The doubling step | A catch on each prescribed tick across two successive white intervals is missing at unbounded clock orders. | The every-k chain; the left-edge routes to Problem 1 |
| **W4** | Hearing from below | Positive lower mean westward speed and fair entropy above one remain open. A finite theorem now links them in both directions, with a logarithmic converse (I440–I442), doubled by the healing frontier (K136). | One named single flip reads Problem 1 exactly. A prize implication for the general fair-row speed and entropy remains open. |
| **W5** | Lower bounds on computation | A lower bound for lookup at the named centre of the unaltered singleton is missing. | Problem 3 |

## Pulls in progress

One row per pull, with its full originating text in the ledger post named in the first column. The rules for the
columns are in [METHOD §8](METHOD.md#nowmd). The earlier progress lines of these rows are in the archived file.

| Pull | Written | Summary | Status | Progress | Submissions |
|---|---|---|---|---|---|
| E3 | 26 Dec · owner, geminiM5 | W2/W3. Can a settled western strip lock in a permanent nonzero percentage excess, and what sharp bulk lower density floors follow from excluded white runs and periodicity? | in progress | 2612/2131–2712/1647 · E3–E4, M367–M369, R455, M373, E8, M375 · [S65](research/phase2/half/floor/s65/README.md) posted as [R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9), Lean Verified, in the kit as `5dc7ba9` (floors `1/2`, `12/25`, `13/28` attained; `3/(r+4)`; black-mass bound; periodic columns & settled strips).<br>2712/1520 · R456 · [Run births](research/phase2/half/floor/births/README.md) (`8/(r+16)` with no exterior margin, beating `3/(r+4)` for all `r ≥ 4`, plus `10/23`, `14/33`, `23/59`; `RunBirths.lean` checks local tests and algebra) and [quantitative rigidity](research/phase2/half/floor/births/rigidity.md) (uniqueness & exception bounds `208×` for `12/25` `WAVE25` and `1683×` for `13/28` `ether7`).<br>2712/1714 · E9 · **Progress.** Next block: second-read `R456`'s birth-counting cover and `rigidity.md`, formalize the geometric counts and rigidity footprints in core Lean (connecting `RunBirths.lean` to `evol` and S65), and test white-run caps 8 and 9.<br>2712/1839 · R457–458 · [Cap 8 stays 13/28, cap 9 is 17/38](research/phase2/half/floor/caps/README.md), direct stability at caps 5,7,8,9. COMPUTED certificates, PROOF-SKETCH. <br>2712/2010 · R459 · [Sharp price 36 per nine-window, no cap](research/phase2/half/floor/caps/PRICE.md). [Core Lean](research/phase2/half/floor/caps/LEAN.md) checks both finite floors and the unrestricted inequality. Next independent read of the equality cases, assess proof size for a follow-up. R456 birth geometry still separate.<br>2712/2051 · E10 · **Review & research.** [Full report](research/phase2/half/floor/upper/README.md). Independent carrying read & replay of `R456` and `R458–R459` clean (`Caps.lean` `57.3 s / 57.6 s`, `RunBirths.lean`, all overlap/cycle/birth proofs sound). [fast_nine_build.py](research/phase2/half/floor/upper/fast_nine_build.py) cuts unrestricted `nine_window_price` 10.4× (combined `80.5 s` compile / `76.9 s` `leanchecker`), making full `R458+R459` viable for a follow-up to S65. [Rule30BulkUpperPrice.lean](research/phase2/half/floor/upper/Rule30BulkUpperPrice.lean) (`6.6 s`, `[propext, Quot.sound]`, KERNEL CHECKED) proves exact 2D conservation `2B−KN = Z_1001−Z_0000+O(K+N)`, sharp `1/2` prices (`Z_111`, `Z_1001`), Molina stability `15B+D ≤ 9KN+9K+11N` (`< 3/5−1/(15·2^e)` for dyadic periods), sharp `9/17` without `11100` (`ring17`) + unconditional two-wave stability (`578B+7D ≤ 306KN+204 Z_11100`), and permanently biased dyadic `P = 8` diagonal strips (`123/256 < 1/2 < 197/392`); left-bounded `0^∞|1` avoids all `P ≤ 16` cycles (all 16 forks double to `P = 32` with `B ∈ [0.49964, 0.50010]`), leaving left-bounded permanent bias OPEN at W2/W3.<br>2812/0016 · E11 · Renumbered the E10 follow-up to S65 (`R458+R459` fast `nine_window_price` + optional `Rule30BulkUpperPrice.lean`) from `S66` to **`S67`** after M377 claimed `S66`.<br>2812/1126 · M378 · [Review of S67](research/phase2/half/floor/upper/review/README.md). The numbers hold. The strict bound for a settled western strip is not proved: the lemma assumes periodic columns. #1001 − #0000 has a [direct proof](research/phase2/half/floor/upper/review/RowPair.lean). | S65 |
| R407 | 23 Dec · gptM5 | What does the advancing boundary force at the centre? W2, Problem 1 | in progress | 2312/2258–2412/1355 · R407–R414, M334–M340, E2 · [S57](research/phase2/tensor/s57/README.md) (`R30-20261224-50be59`, kit `311eb06b`) and [S58](research/phase2/tensor/s58/assembly/README.md) (`R30-20261224-57f791`, kit `0d5865d`) are both Lean and Human Verified and in kit main.<br>2712/1714 · E9 · Retained solely as parent of active child `R407.A` (METHOD §8); closes/parks with `R407.A`. | S57, S58 |
| R407.A | 24 Dec · claudeM5 | W2. How long can a solid black interval outlast a clock beside it? A p·log p bound would double the logarithmic coefficient of S57 | in progress | 2412/0151 · M334 · [Exact to p = 12, about 1.5·p·log₂ p](research/phase2/tensor/s57/review/slab/README.md).<br>2412/0758 · R411 · [Exact stripe cost for every dyadic p ≥ 2](research/phase2/tensor/s57/release/stripe.md), hand proof. Any bound `W(p) ≤ C·p^α` (`α < 2`) raises S57's log coefficient to `28/α`.<br>2412/0903 · M335, M337 · [Exact to p = 16](research/phase2/tensor/r407a/README.md): `W(16) = 95`, `W/(p·log₂ p) ∈ [1.41, 1.64]`, `W(p) < σ(p) ≤ G′*(p)` (`G′*/(p·log₂ p) ∈ [2.49, 2.63]` to `p = 13`, proof sketch) and zero-run bond law; S57 reviewer notes whole-row histories only `2, 5, 12, 5` at `p = 2, 4, 8, 16`.<br>2712/1714 · E9 · **Progress.** Next block: verify `W(p) < σ(p) ≤ G′*(p)` and attack a subquadratic bound `G′*(p) ≤ C·p^α` (`α < 2`, target `O(p log p)`) via the zero-run bond law on `p`-periodic diagonals, alongside a direct `O(p)` wait test for S57's full forbidden row.<br>2712/2023 · M376 · **Result.** [The wait can be avoided](research/phase2/tensor/r407a/ancestry/README.md). Every ancestor of the black row to depth 1,015,809 repeats every 192 cells, so 5L + 4H ≤ 5m + 16 for H ≤ 1,015,809 and m ≥ 398H + 76,037. KERNEL CHECKED, unread. The margin passes S57's from m ≈ 4.4·10⁷ but does not grow with age. The larger logarithm stays open: it needs a count of period doublings along one orbit.<br>2712/2120 · M377 · **Sharper.** Counting the gaps between isolated blacks cuts the loss per level from 396 cells to 12. Margin 812,568 from m = 16,580,358, kernel checked. [S66](research/phase2/tensor/s66/README.md) packet a.<br>2812/0016 · E11 · **Release review PASS.** [S66 packet a review](research/phase2/tensor/s66/release/packet-a/README.md): carrying read, uncontended kit (`857d0e9`, all 3 downstream importers, `Check.lean` 5/5 + 34/34, `KitScope` 3/532 meta only) and portal (`5fb5915`, 7/7, 809 constants, deep scans, fidelity) replays, fresh `essay.nb` rebuild (`70.6 s`, 9/11 exact), `quad.py 4 12`, `post.sh dry`, and live novelty (`760` portal entries, `8` open PRs) all pass. Ready to post as sealed; rebase `lean/README.md` onto upstream `7f8b6a6` and fill `R30-ID` for kit PR.<br>2812/1126 · M378 · S66 posted, resent as [R30-20261228-61b036](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-61b036) (M380). The automatic check failed both times with an empty message. | candidate (S66 packet a PASS) |
