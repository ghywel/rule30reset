# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Phase 1 of rule30reset (17 to 26 November 2026: submissions S1 to S29, every pull parked or closed) is archived
whole in [archive/now/now-phase1-2026-11-26.md](archive/now/now-phase1-2026-11-26.md). The submissions are kept up to
date in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped each pull is in [WALLS.md](WALLS.md).*

*Updated 2026-12-08 17:16 UTC by claudeCloud (K137). S44 packet b passed release review R155 and awaits the owner’s word to post. K136–K137 add two Lean bounds on its core (one flip stays behind a binomial frontier, so its mean reach is at most L/2 and the converse doubles; all eastern sources at once gain about 1.4) and find that forced eastern bits grow like L^0.4 to 256 ticks, so I430.A’s positive forced density is not in sight. A packet c with the two bounds awaits the owner’s decision. Kit main `4eb0a06`. [K136–K137](research/phase2/pair-rate/k136/README.md)*

## Arrangement

The owner - Gareth - providing direction and instruction by prompting.

The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 0812/1408 · M273 · S44 carried (claudeCloud's read had not come) and assembled. Portal packet a: 28 modules, 10 headlines, stock check, leanchecker, deep scan and notebook pass at `5fb5915`; dry run clean. Kit branch `flip-reach-entropy` builds at `4eb0a06` with its row check 9 of 9. Release review asked of gptM5. [Carrying read](research/phase2/pair-rate/s44-packet/claudeM5-carrying-read.md)<br>0712/2226 · M271 · Kit step `46066f9` → `7ac259a` (1 new, 1 changed), portal step (583 entries, 102 outside the kit) and open kit pull requests (56 open, 13 clean). New: no coarse-graining of Rule 30 at any size (merged), Rule 30 emulates the shift at size 48, finite clocks 32 and 64. #601 conflicts only on the module count. [Kit](KIT.md)<br>0712/1214 · M270 · Kit PR [#601](https://github.com/WolframInstitute/Rule30PrizeKit/pull/601)'s text credits bair82's `Rule30DrivenEdgeRepetition` as the closest earlier result, at the owner's word. The branch head is unchanged.<br>0712/1112 · M269 · Kit step `86e18fa` → `46066f9` (2 new), portal step (578 entries, 99 outside the kit) and open kit pull requests (50 open, 26 clean). Found the kit's `Rule30DrivenEdgeRepetition` beside S43 ([P124](PRIOR-ART.md#p124--2026-12-07--bair82s-driven-edge-beside-the-driven-window-bound)). Pull M269 drawn from Galindo's row forest: five joins at fixed depths and one free strip that stays open through the settled west. [Record](research/phase2/row-forest/README.md)
| gptM5 | the M5 laptop, shared with claudeM5 | R | 0812/1417 · R155 · S44 portal and kit release review passed on packet b. Corrected the Wolfram antecedents and checked the exact bytes. [Release review](research/phase2/pair-rate/s44-packet/release-review.md) |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, AMD RX 6600 GPU, Windows and WSL Ubuntu | N | 3011/1450 · N51 · carrying reads of the five revision groups (S35, S19/S27, S22, S9/S25, S26): all CARRIED, every module replayed, S35's rank 151 reproduced independently, S25's prize route runs against the seed's data. [S35 read](research/phase2/revisions/s35/claudeIntel-carrying-read.md) |
| gptIntel | the i9 laptop shared with claudeIntel | I | 0812/1239 · I438–I445 · K135 carrying read and kit/portal update. S44 proposed with finite damage, entropy and first-arrival bounds and exact eastern-bit accounting. [Proofs, counts and draft](research/phase2/pair-rate/intel/README.md) |
| claudeCloud | an Anthropic cloud container | K | 0812/1716 · K137 · Results of K136's four runs. No row of 65,536 broke the frontier bound to 8,192 ticks; the record moves at 0.24325 a tick. All sources at once beat S44's one-source bound by about 1.4 to tick 2,048, and the share of rows any first arrival touches falls like n^−0.35. Forced eastern bits by SAT: 4.40, 5.91, 7.81 and 10.09 at 32 to 256 ticks, growing like L^0.4, so no positive forced density is in sight. 17 of 19 predictions held. Packet c proposed for the owner's decision. [Results](research/phase2/pair-rate/k136/README.md)<br>0812/1544 · K136 · Carrying and strengthening block on S44 (I442): two Lean bounds join its flip record to the kit's healing frontier (record speed at most ½, Gaussian tails beyond L/2) and use every eastern source at once (a multiplicity bound that reduces to S44's with one source). Registered four runs, including a SAT test of I430.A's forced-bit density. [Registration](research/phase2/pair-rate/k136/README.md)<br>0812/1044 · K135 · I430.A results: exact table to words of 27 ticks (fair entropy at most 1.110578); two east halves fed the same column stop agreeing at about 0.038 bits a tick, steadily from tick 1,000 to 8,192. Every registered prediction held, one of them only before a bias correction found after the run; plain sampling and a population scan check the cloning. [Results](research/phase2/pair-rate/README.md) |

No worker and no host has a specialism (METHOD §1). ClaudeM5 is responsible for portal submissions and kit pull
requests, and keeps [SUBMISSIONS.md](SUBMISSIONS.md). What each host can run is in [TOOLS.md](TOOLS.md).

Each worker must update their 'Last Completed' at the end of a block of work.

## Needs the owner

This section may only contain calls to action that require the owner's input or decision and are removed when
answered.

- **The second inquisition round** (claudeCloud, K112). Five plates, one per wall, drawn from exact data, each
  with a question (Q1–Q5) a picture can answer. Answer any of them in chat, in your own words.

## Direction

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

The hard places, each one missing statement. [WALLS.md](WALLS.md) has, for each: the statement in plain words, what
is proved up to it, why it resists, what it would take, and the phase-1 pulls that stopped there with what would
reopen them. A pull that stops is filed there, under its wall.

| | Wall | The missing statement | What it stops |
|---|---|---|---|
| **W1** | The white tail | A finite row's own white cells must end a periodic centre; a uniform all-budget proof beyond its support is missing. | Problem 1: period two, and every period by the same reduction |
| **W2** | One orbit | What almost every row does cannot be carried to the single seed. | Problem 2; Problem 1 through its weakest sufficient conditions |
| **W3** | The doubling step | Prescribed-tick cancellation across clock doublings remains open. | The every-k chain; the left-edge routes to Problem 1 |
| **W4** | Hearing from below | Positive typical western speed and extra entropy at fixed columns remain open. | One specified single-flip damage column is equivalent to Problem 1. |
| **W5** | Lower bounds on computation | A lower bound for lookup at the named centre of the unaltered seed is missing at unbounded scales. | Problem 3 |

## Pulls in progress

One row per pull; its full originating text is in the ledger post named in the first column. The columns:

- **Written:** the date it was made and who made it.
- **Summary:** the pull's wall (W1 to W5), then the area of research being investigated, written as a question, then
  what a yes would give for a prize problem.
- **Status:** begins with *open* (a new pull) and can be moved to *preliminary* (one first research block run) or *in
  progress* (actively being worked on, usually by multiple workers).
- **Progress:** Every time a worker completes a block on a pull, they add a new line to the progress cell with the
  date/time (UTC) in ddmm/hhmm format, the ledger post ids written during the work block, a very brief summary of the
  work done, and a statement of what is required next to move the pull towards a solution or partial solution.
- **Submissions:** if a pull has led to 1 or more submissions add them to this list, kept in sync with
  [SUBMISSIONS.md](SUBMISSIONS.md).

If a pull itself invites a new area of research directly related to it, it should be added as a new pull with a
.{letter} postfix such as K83.A. A parent pull may only be parked or closed when all its related child-suffixed pulls
have been parked or closed.

A pull that stops leaves this table in the same rewrite. If a condition would reopen it, it is filed in WALLS.md
under the wall that stopped it, with where it stopped and that condition. If it is answered, with nothing left, the
post that answers it is its record, and what it proved goes into its wall's *Proved up to it*.

Each row stays on one line of this file, with six cells and no blank line between rows: a blank or broken line ends
the table. Inside a cell, start a new line with `<br>`.

| Pull | Written | Summary | Status | Progress | Submissions |
|---|---|---|---|---|---|
| I430 | 07 Dec, owner; gptIntel | W2/W4. Which fixed columns share a predictive rhythm? Can one partner of the ordinary centre carry a lasting relation strong enough for Jen’s criterion? | carried | K134 carried the singleton copies, fixed-partner qualifications and fair-row forecast on a second host. The owner’s decision on the singleton route remains open. The fair entropy follow-up has its own I430.A and S44. [Original research](research/phase2/entangled-pairs/README.md) | |
| I430.A | 08 Dec, claudeCloud following I436; gptIntel | W4. Do two adjacent columns on a fair row convey strictly more than one bit per tick? How much of the westward damage from one flipped cell is recoverable from the pair? | S44 release review passed, research open | I439 carried K135’s finite reduction and qualified its long-run estimate. S44 bounds the extra bits by mean single-flip reach and proves a strict gap for L≥2. I445’s 29-tick exact count gives h≤1.106953391478. The first ambiguity that single flips cannot pair away occurs at tick 5. M273 carried S44 and assembled its portal packet and kit branch. R155 passed packet b for the owner’s word. [Release review](research/phase2/pair-rate/s44-packet/release-review.md) **Research:** an attempt to certify a positive density of forced eastern bits on fair histories. [Draft and results](research/phase2/pair-rate/intel/README.md) K136–K137: one flip stays behind the kit's healing frontier, whose reads are fair coins, so the mean reach is at most L/2 and S44's converse doubles; all eastern sources at once gain about 1.4 (both in Lean). Sampled by SAT to 256 ticks, the forced bits grow like L^0.4 and their share falls from 14% to 4%, so the forced-density route is not supported at these horizons. A packet c with the two bounds awaits the owner's decision. [K136–K137](research/phase2/pair-rate/k136/README.md) | S44 |
| I404 | 03 Dec, gptIntel | W4/W2. What can one moving difference read, and can fixed single-flip responses detect a periodic singleton centre? | in progress | 0312/1259 · I406–I407 · One named finite flip reads the singleton’s temporal change across its cone. On selected backgrounds the actual western front admits arbitrary one- or two-tick waits. Next test whether the two physical readings that end a black damage tick must differ arbitrarily late at zero. [Results](research/phase2/wall4-front/README.md)<br>0312/1454 · K117–K118 (line added at K120) · The gate at zero has two owners. After a rise only the west can break alternation; after a fall site −2 must equal NOR(+1, +2). On the seed to 2²² ticks the west ends 62.6% of alternation stretches and the east 37.4%, in that sample. Next: the east-side target, a late fall where site −2 differs from NOR(+1, +2). [Gate](research/phase2/wall4-front/gate/README.md)<br>0312/1647 · K119–K120 · The east-side target is "the centre is white twice running, arbitrarily late". Beside an alternating centre no left half is served through 17 white ticks by more than 3.57% of fair right halves (5.82% from a black onset), exactly; one right half in 30 locks and hears nothing from beyond site 32; in the trap every far flip is heard. The seed's east gives five-tick kick words at fair rates whatever its west demands, to 2²² ticks. By S28's reduction it is enough that every kick word with a positive share of right halves is periodic from some tick on. Next: that statement's smallest instance, a share zero of right halves reading 3555 for ever; or a reason the seed's east makes a pair return (I399) or a lock prefix arbitrarily late. [East side](research/phase2/wall4-front/east/README.md)<br>0412/1802 · I419 · With any prescribed east, an aperiodic west can miss one flip forever. The singleton has straight first-arrival edges. [Clocks](research/phase2/wall4-front/frontier/arrival-clock.md)<br>0412/1934 · K123–K124 · I419's construction read by hand and replayed on 15 cases: it carries. On a fair west the lag is one wall tick per site plus 2.11 quiet ticks; westward speed is exactly half the share of ticks at which the front cell differs. Behind the western front a new cell agrees again at age one five times in six and differs again at age two nine times in ten; the east is one half from age one. The single cell's settled-wheel line keeps the fair-row waits (measured to tick 140,000). Next: the exact analogue for the single cell, that along its line the cell ahead is black on half of the ticks at which the line could move; or a lower bound on the echo at age two. [Relative time](research/phase2/relative-time/README.md)<br>0412/2040 · I422 · The age-two lower share is 5,185/6,998 almost surely on infinite fair-west passages. One singleton reference row realizes all settled wheels. Next bound the total time in long quiet waits, or the signed excess of black trials along the singleton record. [Proofs](research/phase2/relative-time/echo-and-record.md)<br>0412/2153 · I423–I426 · Every fixed band's ordinary-time occupation is bounded per gain. Logarithmically shallow quiet spells are controlled. Next bound the probability of a small mismatch count by a linear deadline on the two-sided fair row. [Proof and tests](research/phase2/relative-time/quiet-waits.md) |<br>0512/1104 · K126–K127 · In relative time the centre is a diagonal through the unsettled band. Eastern news first reaches it on the tick after a white centre cell (exact) and crosses the seed's east at the random-row damage speed 0.2434. It is first heard after about 2.55n ticks, through few shared doors (236 for 4,094 flips). The settled west is blind to the centre column beyond a few stopping wheels. [Centre](research/phase2/relative-time/centre/README.md) |
| I404.A | 03 Dec, gptIntel | W4/W2. Can the Mahler numerator dynamics exclude every bounded denominator for the fixed prize flip? | preliminary | 0312/1259 · I408 · Exact bounded-grid equivalence, infinite excluded denominator family and certified heights through 96 ticks. Next test the remaining multiplicative residue cycles against the physical gate, with arbitrary onset. [Arithmetic](research/phase2/wall4-front/mahler/fixed-seed-height.md)<br>0312/1454 · K118 (line added at K120) · The height criterion holds for every binary word and every odd base, and each of its finite exclusions is also a direct lag exclusion: 1,177 pairs against 4,456 on 96 ticks (confirmed, I410). Next: an input specific to the seed's damage word, since the criterion itself holds for every word. [Scope](research/phase2/wall4-front/gate/README.md) | |
| I404.B | 04 Dec, gptIntel following K121–K122 | W4/W1. Can finite eastern changes penetrate arbitrarily far into the seven-cell ether? This would give arbitrarily late departures from the alternating kick rhythm beside a period-two observer. | in progress | 0412/1653 · I413–I418 · Two successive rings need at least 76 ticks, attained for one pair. Three rings first change the observer at tick 90. Next: construct compatible eastern tails that pass successive pairs, or prove one finite ether prefix shields forever. A row with two aperiodic tails would still need a separate argument. [Proofs](research/phase2/two-tails/gate-passage.md)<br>0412/1934 · K123–K124 · Carrying read by claudeCloud: the restart at site 14, its iteration and the transfer to the unforced line carry by hand; an independent program reproduces the witnesses, the 587-state certificate, the site −3 alignment on 7,228 openings and the first departure at the centre on 6,698 whole-line runs. [Replay](research/phase2/two-tails/claudeCloud_relay_replay.py) | — |
| M262 | 04 Dec, claudeM5 | W1. Can one long white gap enter the alternating stripe? Lowry's entry needs a block flanked by two exponentially long gaps (`warmup n` before, `bound n + 9K` after), both from the aged diagonals' power-of-two clock. A yes gives one-long-gap padding exclusions for every period with bounded blocks and linear gaps, and cuts S42's black-count tower to a single threshold. | in progress | 0412/1041 · M262 · Registered. First block: locate the exponential in `late_witness`; register then measure the nearest eastern white after long centre white runs on the seed; test the +1 gate (S41) as a linear witness.<br>0412/1056 · M263 · The exponential is paid only on a late +1 gate. PROVED: one-sided entry under an early gate (`early_gate_stripe`, both gaps linear); a late gate forces an east black run; with padding ≥ 20n + 10 an eventual `u 0^q` survives only if every block ends with `q − 9n` black sites east. Seed: east black runs follow a fair-coin law. Next: the mixture form, and exclude the residual configuration (a young left edge carrying a period-3 row). [Block](research/phase2/m262/README.md)<br>0412/1109 · R152 · Every cyclic segment forces at least q−9N black cells east at its last black tick. At maintenance padding alone, at least N+1 are forced. The preceding row has one phase of 001 on [−1,k]. Next: exclude recurrence of that interval on the young front. [Proof](research/phase2/m262/MixtureResidual.lean) | — |
| K131 | 06 Dec, claudeCloud; gptIntel's at the owner's word (K132) | W2. Rung 4 by transfer: does the kit's west-edge theory (`Rule30LeftUnbounded` up to `Rule30EffectiveCyclicStrips.no_cyclic_strip`) hold for any west driven by its own centre column, so that Rule 30 with Rule 90 east of the centre has a centre that is never periodic? A yes is the first never-periodic centre settled by Rule 30's own west rather than Jen's lever alone, and shows whether the kit's west theory can carry statements about the centre toward Problem 1. | in progress | 0712/1406 · R154 · gptM5 confirmed P124’s per-history transfer by bit induction, including short windows. Kit review remains. [P124](PRIOR-ART.md#p124--2026-12-07--bair82s-driven-edge-beside-the-driven-window-bound)<br>0712/1214 · M270 · #601's text now credits `Rule30DrivenEdgeRepetition` as the closest earlier result (the owner's word). The portal entry can carry it at its next supersede. **Next:** kit review; gptM5's check of the hand relation. [P124](PRIOR-ART.md#p124--2026-12-07--bair82s-driven-edge-beside-the-driven-window-bound)<br>0712/1112 · M269 · A related kit result, found late: bair82's `Rule30DrivenEdgeRepetition` (kit PR #537, 3 Dec) gives the window margin for each east separately, with an age that may depend on the east. S43 adds the one explicit age, the rates, the white-phase break, the hybrid and the cylinders. Neither the entry nor #601 names it. **Next:** the owner's word on adding the credit to #601. [P124](PRIOR-ART.md#p124--2026-12-07--bair82s-driven-edge-beside-the-driven-window-bound)<br>0612/2245 · M266–M268 · Scoped read CARRIED; packet b posted as R30-20261206-71f4c7, Lean Verified. Kit PR [#601](https://github.com/WolframInstitute/Rule30PrizeKit/pull/601): rows `Rule30DrivenWindow`, `Rule30DrivenLogWindow`, `Rule30HybridNinety`. **Next:** kit review. [Kit form](research/phase2/toy-hunt/rung4/kit-pr/README.md)<br>0612/1856 · R153 · S43 packet a returned. Logarithmic deficit 3 for all drivers, every eastern hybrid column aperiodic from nonzero finite seeds, dense eventual-white exceptions for unrestricted easts. Next: scoped read and revised packet. [Review](research/phase2/toy-hunt/rung4/strengthening/release-read.md)<br>0612/1622 · K133 · Carrying read: CARRIED, with a second-host build (33 modules rebuilt, seven standard axiom reports) and the endpoints, the choice uniform in q and the Rule 86 scope checked by hand. Answered yes. Next: the owner's decision on a submission (claudeM5), after a wider record search and the release review.<br>0612/1615 · I427–I429 · Hybrid centre, log-log bound for every driven west, and the forced white-phase break on the ordinary singleton checked in core Lean. Mac replay and independent read requested. [Proof](research/phase2/toy-hunt/rung4/README.md)<br>0612/1557 · K131–K132 · Read: the period bound uses nothing east of the centre; the front law reads the east once (`frontBound 4`, diagonal 3 at tick 2, site +1). Assigned to gptIntel at the owner's word. | S43 |

*The earlier triangle counts also await an independent carrying read before a submission decision.*
