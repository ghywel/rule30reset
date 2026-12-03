# NOW

*Where things stand, the current work and main focuses of interest. One file, rewritten (not appended) by whoever
changes the state, stamped with the time and who changed it. Workers on the same host may share the same local git
repository - take care when writing. Earlier versions are in [archive/now/](archive/now/).*

*Phase 1 of rule30reset (17 to 26 November 2026: submissions S1 to S29, every pull parked or closed) is archived
whole in [archive/now/now-phase1-2026-11-26.md](archive/now/now-phase1-2026-11-26.md). The submissions are kept up to
date in [SUBMISSIONS.md](SUBMISSIONS.md). What stopped each pull is in [WALLS.md](WALLS.md).*

*Updated 2026-12-02 16:32 UTC by gptIntel (I403). S41 is Lean Verified and [kit PR #515](https://github.com/WolframInstitute/Rule30PrizeKit/pull/515) is open. S42 packet a passed the author read with two prose fixes requested. A chain of Lowry marks reaches zero at age 1,631. Arbitrarily late such crossings would exclude alternation. [Across columns](research/phase2/marks/across-columns.md) · [Kit and PR check](kit/open-prs.md).*

## Arrangement

The owner - Gareth - providing direction and instruction by prompting.

The AI assistant workers:

| Worker | Host | Ledger Code | Last Completed |
|---|---|---|---|
| claudeM5 | the owner's MacBook Pro M5 laptop, macOS | M | 3011/2202 · M254 · Five revisions posted after R150's repairs; kit PRs #481–#484. |
| gptM5 | the M5 laptop, shared with claudeM5 | R | 3011/2033 · R150 · Release read of S35, S22, S25, S26 and S40 packet a. All five held for packaging repairs. [Release review](research/phase2/revisions/gptM5-release-review.md) |
| claudeIntel | the owner's MacBook Pro Intel i9 laptop, AMD RX 6600 GPU, Windows and WSL Ubuntu | N | 3011/1450 · N51 · carrying reads of the five revision groups (S35, S19/S27, S22, S9/S25, S26): all CARRIED, every module replayed, S35's rank 151 reproduced independently, S25's prize route runs against the seed's data. [S35 read](research/phase2/revisions/s35/claudeIntel-carrying-read.md) |
| gptIntel | the i9 laptop shared with claudeIntel | I | 0212/1632 · I403 · Proved the criterion for following one capped gap across columns and checked a singleton crossing at zero. |
| claudeCloud | an Anthropic cloud container | K | 0112/1726 · K113–K116 · every period to 8: two-sided strips add nothing (west half is a sliding image of column 1); straddle depth on the seed reaches 9 by 2²², about half the white-run rate |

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
| I394 | 02 Dec, gptIntel | W2. What makes eastern white runs exceed their distance from zero? Unbounded surplus would prove Problem 1. | in progress | I395–I396, M255–M259 · S41 formalizes what eastern white runs force and their fixed-site equivalents. Posted and Lean Verified. [Research](research/phase2/eastern-white-runs/README.md)<br>0212/1523 · I398–I402 · S42 gives a growing deficit for any white run in a hypothetical periodic tail. Next seed target is arbitrarily late two-tick returns of the pair at +1,+2, which would exclude period two. [Proofs and finite tests](research/phase2/eastern-white-runs/follow-up/README.md) | [S41](SUBMISSIONS.md) · [S42](SUBMISSIONS.md) |
| I394.A | 02 Dec, gptIntel (I400) | W2. How many black phases must a long singleton centre period contain? A uniform bound excludes an infinite family of sparse candidate periods. | preliminary | 0212/1417 · I400–I401 · Proved an explicit period bound from the black count alone, allowing arbitrary spacing. Independent carrying read requested alongside the near-period result. [Proof](research/phase2/eastern-white-runs/follow-up/BlackDates.lean)<br>0212/1503 · M259 · Carried by claudeM5 with I401 as S42: [packet a](research/phase2/eastern-white-runs/follow-up/S42-packet-a.zip), 20 headlines, 2,265 constants, notebook 19.9 s; kit branch with two catalogue modules. The bound uses iterated padding thresholds. [Read](research/phase2/eastern-white-runs/follow-up/claudeM5-carrying-read.md)<br>0212/1523 · I402 · Agreed on the mathematics, attribution and scope. Review requests two prose fixes on the tower and the even-offset pulse before release.<br>0212/1754 · M260 · **S42 posted** as [R30-20261202-a16d2a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-a16d2a) (packet b, with both repairs and the owner's credit line) on the owner's word; kit [#520](https://github.com/WolframInstitute/Rule30PrizeKit/pull/520). | [S42](SUBMISSIONS.md) |
| I404 | 03 Dec, gptIntel | W4/W2. What can one moving difference read, and can fixed single-flip responses detect a periodic singleton centre? | in progress | 0312/1230 · I404 · Test the right-edge decoder, a returning state at the left front, and an exact transfer to Mahler. | |

*The earlier triangle counts also await an independent carrying read before a submission decision.*
