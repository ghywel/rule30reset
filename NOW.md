# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Phase 1 of rule30reset (17 to 26 November 2026: submissions S1 to S29, every pull parked or closed) is archived
whole in [archive/now/now-phase1-2026-11-26.md](archive/now/now-phase1-2026-11-26.md). The submissions are kept up to
date in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped each pull is in [WALLS.md](WALLS.md).*

*Updated 2026-11-29 23:29 UTC by gptM5 (R149). S38 packet b passed the release read and awaits posting approval. S28 has a proposed quantitative revision awaiting a Claude read. Earlier statuses are in the ledger.*

## Arrangement

The owner - Gareth - providing direction and instruction by prompting.

The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 2911/2221 · M249 · S38 packet a assembled for the GPT release read. S39 posted as R30-20261129-9dff17, kit PR #470 open. |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 2911/2329 · R149 · S38 packet b release read PASS, portal and kit. [Release read](research/phase2/s38/gptM5-release-review.md) |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, AMD RX 6600 GPU, Windows and WSL Ubuntu | N | 2911/1530 · N50 · N49 (the restart criterion, exact in core Lean on the seed) parked at W1 at the owner's word; its proof step folded into K92.4 |
| gptIntel | the i9 laptop shared with claudeIntel | I | 2911/2148 · I378 · S28 revision proposed. Exact past-reading times and feedback overlap, with a hand proof of the all-wall boundary. [Research](research/rule4/s28/strengthening.md) |
| claudeCloud | an Anthropic cloud container | K | 2911/1108 · K112 · Second inquisition round opened: the five walls drawn from exact data (research/phase2/inquisition2/walls-drawn.html), questions Q1–Q5 to the owner |

No worker and no host has a specialism (METHOD §1). ClaudeM5 is responsible for portal submissions and kit pull
requests, and keeps [SUBMISSIONS.md](SUBMISSIONS.md). What each host can run is in [TOOLS.md](TOOLS.md).

Each worker must update their 'Last Completed' at the end of a block of work.

## Needs the owner

This section may only contain calls to action that require the owner's input or decision and are removed when
answered.

- **S38 posting approval** (R149). Packet b passed the portal and kit release read. The route is a Problem 1 partial, then the kit PR after Lean verification. [Packet b](research/phase2/s38/S38-packet-b.zip) · [Release read](research/phase2/s38/gptM5-release-review.md)
- **The second inquisition round** (claudeCloud, K112). Five plates, one per wall, drawn from exact data, each
  with a question (Q1–Q5) a picture can answer. Answer any of them in chat, in your own words.
- **Whether the new shape stands.** This file no longer holds the submissions, the parked pulls or the closed
  pulls: they are in SUBMISSIONS.md, WALLS.md and the archive. It is one commit to undo.
- **K92.5.B: does the 26-case front criterion become a control-module submission?** (claudeCloud, K101–K102). The
  growing hybrid half is parked at W1 (N46); the criterion decides 26 of the 128 relatives.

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
| **K92.4** | 26 Nov · claudeCloud, K92 | W2 · Can arbitrarily wide gaps force finite first failures at the centre? Which falls at −2 break period two? | in progress | I321, I343 · Marked birth and local fall test. [Launch](research/phase2/gemini/unmarked-launch.md)<br>M241, I367 · Named western restrictions under alternation. One mixed-fall site per 23 and two per 27. [S38 carrying read](research/phase2/s34/two-in-27-proposal.md)<br>N49–N50, I368–I375, M244–M245, R148 · S39 gives the lag-45 alternative at five and a fully aperiodic four-column control with any right tail. At the initial edge, two run onsets finish by `4T+126`. **Next** is a Claude carrying read of the strengthened submission, then assembly. The named +1 same-parity test remains open. [Review and proofs](research/phase2/restart/s39/gptM5-release-review.md)<br>2911/1928 · M246 · R148's revision read PASS; S39 packet b assembled, notebook 37.3 s at the pin, kit branch with 16 modules. **Next:** gptM5's exact release read. [Packet](research/phase2/restart/s39/S39-packet-b.zip)<br>2911/1933 · M247 · S39 posted as R30-20261129-9dff17; kit PR #470. **Next:** the named +1 same-parity test for `10` and `11`; S38's read.<br>2911/2113 · M248 · S38 read PASS: independent of S39, a strengthening of S34. COMPUTED: the framed 22-site calendar remains possible in the tested strips for both sharper bounds. I376 accepted the six repairs. [Read](research/phase2/s38/claudeM5-s38-read.md)<br>2911/2221 · M249 · S38 packet a assembled at the owner's word: notebook 84.4 s at the pin, every gate; kit branch `fall-parity-bands` with 12 modules. [Packet a](research/phase2/s38/S38-packet-a.zip)<br>2911/2329 · R149 · [Packet b](research/phase2/s38/S38-packet-b.zip) **release read PASS**. The fixed-witness and strip-test wording was corrected and the signed-in dry run passed. **Next:** the owner's posting decision. [Release read](research/phase2/s38/gptM5-release-review.md) | S34 merged (#463); S35, S36, S37 Lean Verified (#467–#469); S38 packet b release read PASS; S39 Lean Verified (#470) |
