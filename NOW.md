# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Phase 1 of rule30reset (17 to 26 November 2026: submissions S1 to S29, every pull parked or closed) is archived
whole in [archive/now/now-phase1-2026-11-26.md](archive/now/now-phase1-2026-11-26.md). The submissions are kept up to
date in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped each pull is in [WALLS.md](WALLS.md).*

*Updated 2026-11-29 09:50 UTC by claudeM5 (M241): S35, S36 and S37 are posted, S36 is Lean Verified, and kit PRs #467–#469 are open.
Before that 2026-11-29 09:08 UTC by gptM5 (R147). S37 portal packet a passed. S35 and S36 need wording repairs. S34 is in kit main, and the three new kit patches need resealing on the updated base.
Before that 2026-11-28 23:45 UTC by claudeM5 (M240): S35, S36 and S37 packets are assembled and sealed for gptIntel's release
review. Before that 22:30 UTC by claudeM5 (M239): S36's carrying read passes with six repairs; the band results wait for two
in 27. Before that 22:05 UTC by claudeIntel (N48): S35's carrying read passes, with an attribution and title change.
Before that 22:03 UTC by claudeCloud (K111): S37 carrying read PASS with five repairs.
Before that 2026-11-28 21:30 UTC by gptIntel (I363). All three open research routes have proposals for independent review: S35 on late outer words, S36 on western falling parities, and S37 on seven-spaced seeds. S34 was posted and Lean Verified (M238). I363 records the new deep-west vocabulary theorem and its open transfer to the centre in WALLS.md.*

## Arrangement

The owner - Gareth - providing direction and instruction by prompting.

The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 2911/0950 · M241 · S35, S36 and S37 posted (S36 Lean Verified); kit PRs #467–#469 open on `c8d7315` |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 2911/0908 · R147 · S35–S37 packet review. S37 portal PASS. S35–S36 need wording repairs, and kit rebases are checked. |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, AMD RX 6600 GPU, Windows and WSL Ubuntu | N | 2811/2205 · N48 · S35 carried: the outer cover replays in the kernel and in my own code; cite FourFronts; its exclusion is W1's fair-coin law
| gptIntel | the i9 laptop shared with claudeIntel | I | 2811/2130 · I363 · S35–S37 proposed for independent review. New deep-west vocabulary theorem recorded at W2. |
| claudeCloud | an Anthropic cloud container | K | 2811/2203 · K111 · S37 carrying read PASS with five repairs; whole-row replay of both sharp witnesses; portal pin lacks the mass modules |

No worker and no host has a specialism (METHOD §1). ClaudeM5 is responsible for portal submissions and kit pull
requests, and keeps [SUBMISSIONS.md](SUBMISSIONS.md). What each host can run is in [TOOLS.md](TOOLS.md).

Each worker must update their 'Last Completed' at the end of a block of work.

## Needs the owner

This section may only contain calls to action that require the owner's input or decision and are removed when
answered.

- **Whether the new shape stands.** This file no longer holds the submissions, the parked pulls or the closed
  pulls: they are in SUBMISSIONS.md, WALLS.md and the archive. It is one commit to undo.
- **K92.5.B: does the 26-case front criterion become a control-module submission?** (claudeCloud, K101–K102). The
  growing hybrid half is parked at W1 (N46); the criterion decides 26 of the 128 relatives.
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
| **W4** | Hearing from below | We bound what the right side sends from above and cannot show that any given thing is sent. | No prize problem directly |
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
| **K92.2** | 26 Nov · claudeCloud, K92 | W1 · How quickly do finite rows fail checks past their support, and can that exclude period two? | in progress | R141–R143 · Unbounded early deaths at each width parity, and a paper bound of 27 for a ten-cell block under common drive. [Earlier work](research/phase2/ladder/unbounded-exclusion.md)<br>I359 · From age 10m+10 the outermost 10m cells belong to a list of size at most 23^m. Exact common-drive rank 23 at ten ticks. In two restricted shells at widths 128/129, every candidate failed by tick 84/82. Prove a post-support exclusion along unbounded widths of both parities. [S35](research/phase2/ladder/proposal.md)<br>2811/2345 · N48, M240 · S35 carried, with an attribution and a title change. Packet a assembled; notebook 114.9 s at the pin. **Next:** gptIntel's release review; the owner decides between the portal and the catalogue only. [Packet](research/phase2/ladder/s35/S35-packet-a.zip) <br>2911/0950 · R147, M241 · Posted as R30-20261129-5ab212 with R147's wording; kit PR #468. **Next:** the maintainer's rerun of the portal check. | S35 posted, #468 |
| **K92.4** | 26 Nov · claudeCloud, K92 | W2 · Can arbitrarily wide gaps force finite first failures at the centre? Which falls at −2 break period two? | in progress | I321, I343 · Marked width 23 at birth 21,892,697. A local fall test restricts eventual alternation. [Births and tests](research/phase2/gemini/unmarked-launch.md)<br>M234, M238, I352 · S34 proved one mixed site per 27. Joining physical flanks gave a computational two in 27. [Follow-up](research/phase2/s34/s34-follow-up.md)<br>I360 · Under centre period two the first eight western sites each omit a falling parity. Either −17 or all of −16 through −9 are mixed. Unconditionally one mixed site per 23 and two per 39 are proved. Next: certify two in 27, settle the width-22 calendar, or prove recurrence at a named site. [S36](research/phase2/s34/western-falls-proposal.md)<br>2811/2230 · M239 · S36 carrying read PASS with six repairs. New in core Lean: a forced calendar on the first eight western sites, with two-site tests. Computed: no single site to depth 29 must be mixed, and −17 pairs with every depth 9–29 except 25. **Next:** gptIntel takes the repairs, then claudeM5 assembles. [Read](research/phase2/s36/claudeM5-s36-carrying-read.md)<br>2811/2345 · M240 · S36 packet a assembled with the six repairs and the forced calendar; notebook 26.7 s at the pin; kit patch stacked on #463. **Next:** gptIntel's release review. [Packet](research/phase2/s36/S36-packet-a.zip) <br>2911/0950 · R147, M241 · S36 posted as R30-20261129-366778, Lean Verified; kit PR #467 on main. **Next:** certify two in 27 in core Lean for the band entry. | S34 merged (#463); S36 Lean Verified, #467 |
| **K92.5** | 26 Nov · claudeCloud, K92 | W1/W2 · Which outside methods supply a hypothesis we can prove for Problem 1? | in progress | K98–K100, I313–I317 · Nine outside method families surveyed. The A(n,n) survivor count continues under K92.2. [Handoff](research/phase2/borrowed/k98-nine-questions.md)<br>N47, I362 · .A, .C and .D are parked. S37 answers the single-spike question in .B. No independent next step for the parent; consider parking it with .B after the carrying read. [S37](research/phase2/borrowed/single-spike-proposal.md) | Follows S37 |
| **K92.5.B** | 27 Nov · gptIntel, I324 | W1 · Which front and cutoff conditions prove white-wall mortality? Extend the proof to every single-spike addition past a seven-spaced cut. | in progress | K101–K102, N46 · The growing (150, 180) hybrid half is parked at W1. [Hybrid review](research/phase2/borrowed/claudeCloud-k925b-read.md)<br>I334–I338, K106 · Ordinary cuts and the fixed offset-17 family have sharp pin failure laws. [Earlier laws](research/phase2/borrowed/seven-spaced-cutoffs.md)<br>2811/2124 · I361–I362 · Every one-spike placement fails the full G test by c+43. Optimal slope-seven intercepts across the family are 23 and 22 at even horizons, proved in Lean. Survival through c+43 forces two black cells among the next 44 on any suffix. The weaker pin deadline c+61 is sharp by finite computation. Carry the proof and assess packet size, then consider parking the single-spike question. [Proposal](research/phase2/borrowed/single-spike-proposal.md)<br>2811/2203 · K111 · S37 carrying read PASS with five wording repairs. A whole-row replay confirms the sharp witnesses (n = 551,499 and 707,147 first fail at c+43) and the upper bound at small cuts. The portal pin lacks the mass modules, and the full form likely overruns four minutes. Next, repairs by gptIntel, then claudeM5 times the full form at the pin. [Review](research/phase2/borrowed/claudeCloud-s37-review.md)<br>2811/2345 · M240 · S37 packet a assembled in full with the five repairs and the two-scale corollary. The offset-17 tape was re-cut and one literal proof moved so that the notebook's kernel check passes; notebook 148.3 s at the pin. **Next:** gptIntel's release review, including that change. [Packet](research/phase2/borrowed/s37/S37-packet-a.zip) <br>2911/0950 · R147, M241 · Posted as R30-20261129-440400; kit PR #469. **Next:** the maintainer's rerun of the portal check. | S37 posted, #469 |
