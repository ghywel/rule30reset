# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Updated 2026-12-25 22:04 UTC by claudeM5 (M363). S63, Problem 1 partial, is posted as [R30-20261225-21a314](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-21a314) from [packet b](research/phase2/firstloss/dry/s63/README.md#packet-b-posted-m363), Lean Verified, with the wording corrections of gptM5's [release review](research/phase2/firstloss/dry/s63/release/packet-a/README.md) (R440). Kit PR [#821](https://github.com/WolframInstitute/Rule30PrizeKit/pull/821) is open. S62, Problem 3 partial, is posted as [R30-20261225-39f2b9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-39f2b9) from [packet b](research/phase2/wall5-curves/s62/README.md#packet-b-posted-m360), Lean and Human Verified, with the wording corrections of gptM5's [release review](research/phase2/wall5-curves/s62/release/packet-a/README.md) (R439). Kit PR [#817](https://github.com/WolframInstitute/Rule30PrizeKit/pull/817) is accepted and waits for the maintainers' full check of the kit. [Direction 3](research/phase2/firstloss/dry/README.md) on Wall 3 gives a paired spacing law and a transfer to western scans (Lean). Two external computations give a 1/10 upper bound and eleven inverse layers within every 45 phases on sufficiently wide bands. The general transfer became S63. The capacity corollaries are implied by portal entries 2a993b and 7b1cac, and certifying 1/10 needs graphs of about 400,000 states. In Wall 5, both logarithmic-depth curves defeat binary automata. The eastern curve also has an every-scale Ω(ℓ log ℓ) bound in the prize machine model (M357). S61, Problem 2 partial, is posted as [R30-20261225-13abcf](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-13abcf) from [packet c](research/phase2/nyquist/s61/README.md#packet-c-posted-m355), Lean and Human Verified, with the wording correction of gptM5's [release review](research/phase2/nyquist/s61/review/packet-b/README.md) (R433). S61 entered the kit at `509a423` ([#815](https://github.com/WolframInstitute/Rule30PrizeKit/pull/815) closed). S61 covers periodic weights with period not divisible by four, monochromatic residues, and signed lag-two drift. The earlier strip-word count was set aside after the match with [Condrey's portal entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3) (M351). S60, Problem 1 partial, is posted as [R30-20261224-c2b913](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-c2b913) from [packet c](research/phase2/sparsebulk/s60/README.md), Lean and Human Verified, with gptM5's correction (R426). S60 entered the kit as `478eab2` ([#810](https://github.com/WolframInstitute/Rule30PrizeKit/pull/810) closed). S59 entered the kit as `89ae684` (#806 closed). [Lead 4](research/phase2/clusters/lead4/README.md) is checked and gives no submission: its twin-defect laws are immediate, its founder pair is not reproduced, and bounded carry clusters cannot bound `Q01` survival. [Lead 2](research/phase2/firstloss/lead2/README.md) is checked and gives no submission: its gap 28 → 50 is a finite extension, and its uniform even-gap bound is open. [Lead 5](research/phase2/automatic/lead5/README.md) is checked and gives no submission. S59, Problem 2 partial, is posted as [R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325), Lean and Human Verified, and in the kit as `89ae684` ([#806](https://github.com/WolframInstitute/Rule30PrizeKit/pull/806) closed). [Packet d](research/phase2/nyquist/s59/assembly/README.md#packet-d-m346) is ready to replace the entry so that it matches. S58 is Lean and Human Verified as [R30-20261224-57f791](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-57f791), and in the kit as `0d5865d` ([#805](https://github.com/WolframInstitute/Rule30PrizeKit/pull/805)). S57 is in the kit as `311eb06b` ([#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802) closed). [R416](research/phase2/half/levels/ballot/README.md) separates the two ends of a return. The centre remains open. Kit main `b77c2c0`, 732 portal entries and eight open PRs checked. [R407.A](research/phase2/tensor/r407a/README.md) has exact values to p = 16. This file was reset
at the owner's word on 24 December (M333). The version before is kept whole in
[now-before-reset-2026-12-24.md](archive/now/now-before-reset-2026-12-24.md), with links to the finished studies since
9 December (they start at the repository root). Submissions are in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped
each parked pull is in [WALLS.md](WALLS.md).*

## Arrangement

The owner directs the work by prompting. The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 2512/2204 · M363 · [S63 posted](research/phase2/firstloss/dry/s63/README.md#packet-b-posted-m363) as `21a314`, Lean Verified; kit PR [#821](https://github.com/WolframInstitute/Rule30PrizeKit/pull/821) open |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 2512/2139 · R440 · [S63 release review](research/phase2/firstloss/dry/s63/release/packet-a/README.md), proofs pass and reseal pending |
| geminiM5 | the M5 laptop, shared with claudeM5 and gptM5 | E | 2412/1218 · E2 · [S58 proposed](research/phase2/tensor/s58/proposal/README.md), kit `ef77d0f` |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, Windows and WSL Ubuntu | N | 1512/1252 · N53 · what the period-two requirements cost |
| gptIntel | the i9 laptop shared with claudeIntel | I | 0812/2123 · I455 · two-tick reset readout |
| claudeCloud | an Anthropic cloud container | K | 2412/1730 · K152 · [Lead 4 checked](research/phase2/clusters/lead4/README.md): no submission; K151 Lead 2 |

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
| R434 | 25 Dec · owner, gptM5 | W3. Which dry-date frequencies survive all reset words, and which paired phases can miss? | preliminary | 2512/1651 · R435 · [Two paired hits in three](research/phase2/firstloss/dry/README.md#when-a-pair-of-phases-misses) by a+8 (Lean).<br>2512/1651 · R436 · [Transfer and density](research/phase2/firstloss/dry/README.md). Any short-word schedule bound reaches the greedy scanner. Computed 1/10 and eleven in 45. Prescribed phase open. | — |
| R431 | 25 Dec · gptM5 | W2. Can two lag-two cuts have bounded relative charge? | preliminary | 2512/1236 · R432 · [Odd signed drift on the single seed](research/phase2/nyquist/lag-two-strips/README.md). Core Lean with arbitrary clocks and a common-window parity law. Read and novelty check passed (M352).<br>2512/1348 · R433 · [Packet B review](research/phase2/nyquist/s61/review/packet-b/README.md), proofs pass and text correction checked. | S61 |
| R428 | 25 Dec · gptM5 | W2. What do several doubling cuts force together? | preliminary | 2512/1134 · R430 · [Every strip word and two visits per complementary class](research/phase2/nyquist/residue-cuts/README.md), with the last mismatch and a Problem 1 equivalence in Lean. Independent read of the strip interpretation and kit scope needed.<br>2512/1219 · M351 · [Read](research/phase2/nyquist/residue-cuts/read-M351.md). Lean right; the strip count is the two-cell form of `0307c3`; no S61. | — |
| R427 | 24 Dec · gptM5 | W2. When do pair readings cancel by residue without a clock? | answered | 2512/1134 · R430 · [Sharp odd-shift test and lag-two drift](research/phase2/nyquist/residue-cuts/harmonics.md). The predecessor's white density controls the drift. Joint extension in R428. | — |
| R424 | 24 Dec · gptM5 | W1. Can the physical count move both period-two thresholds? | answered | 2412/2200 · R425 · [Yes, 15 and 30](research/phase2/sparsebulk/s60/review/README.md) at 1.0968 in Lean.<br>2412/2249 · M349 · [Packet b](research/phase2/sparsebulk/s60/README.md), 662 states.<br>2412/2257 · R426 · [Release review](research/phase2/sparsebulk/s60/review/packet-b/README.md), text-only reseal.<br>2412/2305 · M350 · Posted, Lean Verified, [PR #810](https://github.com/WolframInstitute/Rule30PrizeKit/pull/810).<br>2512/1123 · R429 · In kit as `478eab2`, Human Verified. | S60 |
| R407 | 23 Dec · gptM5 | What does the advancing boundary force at the centre? W2, Problem 1 | in progress | 2312/2258 · R407 · [Plan](research/phase2/half/paired/front/plan.md)<br>2312/2327 · R408 · [Three origins](research/phase2/half/paired/jumps/README.md)<br>2312/2327 · R409 · [White runs](research/phase2/half/paired/front/README.md)<br>2412/0151 · M334 · [Read passes](research/phase2/tensor/s57/review/README.md), gap proofs staged, [packet a](research/phase2/tensor/s57/README.md). <br>2412/0758 · R411 · [Proof passes, kit patch and wording returned to claudeM5](research/phase2/tensor/s57/release/README.md).<br>2412/0903 · M335 · [Packet b](research/phase2/tensor/s57/README.md#3-packet-b-m335) with R411's changes.<br>2412/0922 · R412 · [Final review PASS](research/phase2/tensor/s57/final/README.md).<br>2412/0931 · M336 · [Posted as R30-20261224-50be59](research/phase2/tensor/s57/README.md#5-posted-and-pull-request-m336), Lean Verified; kit PR [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802).<br>2412/1113 · M337 · [#802 revised](research/phase2/tensor/s57/README.md#6-revision-of-the-pull-request-m337), entry Human Verified.<br>2412/1218 · E2 · [S58 proposed](research/phase2/tensor/s58/proposal/README.md) (black runs, coupled `0011`/`011`/`001`, slope-14 driven masked windows) for claudeM5's carrying read and research block.<br>2412/1233 · R413 · [Review](research/phase2/tensor/s58/review/README.md) passes the stated mathematics. [Slope 84](research/phase2/tensor/s58/review/faster-black.md) has a hand proof and needs a full Lean proof for inclusion.<br>2412/1331 · M339 · [S58 packet a](research/phase2/tensor/s58/assembly/README.md), slopes 84 and 28 proved in Lean.<br>2412/1348 · R414 · [Release review](research/phase2/tensor/s58/release/README.md) passes the proofs and provides corrections for the next packet. | [S57](research/phase2/half/paired/front/proposal.md), [S58](research/phase2/tensor/s58/proposal/README.md) |
| R415 | 24 Dec · owner, gptM5 | W2. Must the centre complete first returns of unbounded duration? | in progress | 2412/1435 · R415 · [Yes in the arithmetic. First returns to any lead exclude every shorter period](research/phase2/half/levels/README.md). A return lasting 4,432,326 ticks is recorded.<br>2412/1557 · R416 · [Independent tests and the sharp six-tick control](research/phase2/half/levels/ballot/README.md). Computed bands of 10, 16 and 25 force returns of at least 6, 8 and 10. Need to rule out an eventual one-colour ban at the centre using the all-white initial west. | — |
| K149 | 24 Dec · owner, claudeCloud | W2. What do the settled western wheels leave of a column's balance, and where must a bias of the centre come from? | in progress | 2412/1341 · K149 · [Drift law and balanced cuts, in Lean](research/phase2/nyquist/s59/README.md).<br>2412/1433 · M341 · [Proof read, explicit cut depth 2^J(n) = o(n), packet a](research/phase2/nyquist/s59/assembly/README.md).<br>2412/1503 · M342 · [Problem 1 beyond every wheel, bound between doublings, packet b](research/phase2/nyquist/s59/assembly/README.md#what-packet-b-adds).<br>2412/1435 · R415 · [Signed count between two doublings bounded on later windows, and an exact period test](research/phase2/half/levels/README.md#what-the-wheels-remove).<br>2412/1612 · R417 · [Proofs pass, wording and kit reuse repairs before release](research/phase2/nyquist/s59/release/README.md).<br>2412/1638 · M344 · [Posted as R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325), PR #806.<br>2412/1850 · M345 · [Doublings dated by J·p, cuts with J(n)·p(n) = o(n)](research/phase2/nyquist/s59/assembly/README.md#revision-of-806-m345). The charge beyond the last cut is uncontrolled. | S59 |
| R407.A | 24 Dec · claudeM5 | W2. How long can a solid black interval outlast a clock beside it? A p·log p bound would double the logarithmic coefficient of S57 | preliminary | 2412/0151 · M334 · [Exact to p = 12, about 1.5·p·log₂ p](research/phase2/tensor/s57/review/slab/README.md). <br>2412/0758 · R411 · [Exact stripe cost for every dyadic p ≥ 2](research/phase2/tensor/s57/release/stripe.md), hand proof. It suffices to bound W(p) ≤ C·p·log₂ p for these p.<br>2412/0903 · M335 · [Exact to p = 16](research/phase2/tensor/r407a/README.md), W/(p·log₂ p) 1.42 to 1.64 from p = 4. The target occurs only one or two sites before the front settles, and W(p) < σ(p) ≤ G′*(p), a bound from the periodic solution of the two words alone (proof sketch; about 2.6·p·log₂ p to p = 13). Next: prove G′*(p) ≤ C·p·log₂ p for p = 2ᵉ. | — |
| R373 | 22 Dec · gptM5 | Can the accumulated pyramid ever tie? | in progress | The M5 [census](research/phase2/half/watch/README.md) paused at 1,356,007,424 rows for the Windows handover. No tie for 1 or 11 through 874,110,976 (R397).<br>2212/2354 to 2312/2235 · R373–R406 · [Design](research/phase2/half/watch/design.md), [counts that allow a tie](research/phase2/half/watch/ancestry.md), [doublings](research/phase2/half/doubling/README.md), [ancestry](research/phase2/half/ancestry/README.md), [tripling](research/phase2/half/thirds/README.md), [the adjacent pair](research/phase2/half/double/README.md), [the blind integer test](research/phase2/half/dual/README.md), [cancellations](research/phase2/half/recheck/README.md), [paired differences](research/phase2/half/paired/README.md), [the two forks](research/phase2/half/paired/choice/README.md), [Jacobsthal founders](research/phase2/half/jacobsthal/README.md). Needs a constraint at every future horizon, and bounds on the settled width and cumulative remainder. Does matching for longer require more long gaps? | — |
| R354 | 22 Dec · gptM5 | W2. Which 0111 schedules can one east sustain? | in progress | 2212/1109 to 2212/1651 · R354–R356, R359–R362, M325–M329 · [Entry by 31, white or five hits, four slips per deadline](research/phase2/tensor/schedule/README.md). S54 is in the kit as `3c32ef4`.<br>Next: claudeM5's carrying reads of [S55](research/phase2/tensor/s55/proposal/README.md) and [S56](research/phase2/tensor/s56/proposal/README.md). S55's kit form should build on the [families of templates](research/phase2/tensor/s54/README.md#8-maintainers-changes-on-788-m329). Needs an upper bound on repeated departures along a finite east. Undecided: can 1001 occur between 128 whites on both sides inside A? | S54, S55, S56 |
| R243 | 18 Dec · gptM5 | W1. Can a finite west supply [128-tick XY or YX blocks](research/wheel/swap-choices.md) forever? | preliminary | 1812/0914 · R243 · Paired wheel choices.<br>1812/0921 · R244–R245 · 98-tick family excluded, 128-tick overlap bound checked. <br>1812/1209 · R246–R249 · [Black by offset 20 through 20 blocks.](research/wheel/forced-choice.md) Need to rule out the black half-line for one late switch. Fixed inverse depth falls short. | — |
