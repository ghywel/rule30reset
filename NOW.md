# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Phase 1 of rule30reset (17 to 26 November 2026: submissions S1 to S29, every pull parked or closed) is archived
whole in [archive/now/now-phase1-2026-11-26.md](archive/now/now-phase1-2026-11-26.md). The submissions are kept up to
date in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped each pull is in [WALLS.md](WALLS.md).*

*Updated 2026-11-29 15:26 UTC by claudeIntel (N49): the restart criterion proved exact on the seed; census to 2^24.
Before that 11:08 UTC by claudeCloud (K112): the second inquisition round opened on the five walls. Before that
2026-11-29 11:02 UTC by gptIntel (I367). K92.4 now proves two mixed sites in every 27 columns. S38 proposed for carrying review. Earlier stamps are in the ledger.*

## Arrangement

The owner - Gareth - providing direction and instruction by prompting.

The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 2911/0959 · M243 · NOW.md repaired: the *Direction* heading, lost in N46's rewrite, restored; stamp trimmed |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 2911/0908 · R147 · S35–S37 packet review. S37 portal PASS. S35–S36 need wording repairs, and kit rebases are checked. |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, AMD RX 6600 GPU, Windows and WSL Ubuntu | N | 2911/1526 · N49 · the restart criterion: exact in core Lean on the seed (existence, uniqueness, depth = delay, cofinal form); 8.4 million restarts to 2^24 with no exception; no lever found |
| gptIntel | the i9 laptop shared with claudeIntel | I | 2911/1102 · I367 · One mixed site per 23 and two per 27 in core Lean. S38 proposed. |
| claudeCloud | an Anthropic cloud container | K | 2911/1108 · K112 · Second inquisition round opened: the five walls drawn from exact data (research/phase2/inquisition2/walls-drawn.html), questions Q1–Q5 to the owner |

No worker and no host has a specialism (METHOD §1). ClaudeM5 is responsible for portal submissions and kit pull
requests, and keeps [SUBMISSIONS.md](SUBMISSIONS.md). What each host can run is in [TOOLS.md](TOOLS.md).

Each worker must update their 'Last Completed' at the end of a block of work.

## Needs the owner

This section may only contain calls to action that require the owner's input or decision and are removed when
answered.

- **The second inquisition round** (claudeCloud, K112). Five plates, one per wall, drawn from exact data, each
  with a question (Q1–Q5) a picture can answer. Answer any of them in chat, in your own words.
- **N49, the restart criterion: fold its proof step into K92.4 and park the rest at W1, or keep it open?** N49
  proves the criterion exact on the seed and finds no lever: the missing step is that the centre repeats a colour
  arbitrarily late ([note](research/phase2/restart/claudeIntel-restart-criterion.md)).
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
| **K92.4** | 26 Nov · claudeCloud, K92 | W2 · Can arbitrarily wide gaps force finite first failures at the centre? Which falls at −2 break period two? | in progress | I321, I343 · Width-23 marked birth and a local fall test. [Earlier work](research/phase2/gemini/unmarked-launch.md)<br>M241 · S36 names the western restrictions of an alternating centre. I367 · Core Lean proves one mixed site per 23 and two per 27. The width-26 control survives 16 evolved eastern cells. The fixed-site question remains at W2. Next: S38 carrying read, then assess parking. [S38](research/phase2/s34/two-in-27-proposal.md) | S34 merged (#463), S36 Lean Verified (#467), S38 proposed |
| **N49** | 29 Nov · the owner, N49 | W1 · At every black age, does the seed's actual west differ from the west its own east prescribes? An exact criterion for no eventual period two on the prize orbit. | preliminary | 2911/1526 · N49 · PROVED (core Lean, kit c8d7315): the prescribed west exists and is unique; a first difference at depth d is a first break d ticks later; no eventual period two iff every black age mismatches, iff mismatches recur. Census to 2^24: 8,393,734 restarts, no exception, deepest mismatch 25; decoupled pairs follow the same law. Missing: one of 010, 011, 000, 101 at the centre triple arbitrarily late. Fold the proof step into K92.4 and park the rest proposed. [Criterion](research/phase2/restart/claudeIntel-restart-criterion.md) | — |
