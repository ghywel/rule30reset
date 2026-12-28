# Rule 30: a fresh start

A clean working repository for the [Rule 30 Prize](https://rule30prize.org/) problems, begun on 17 November 2026.
The earlier repository grew over five weeks and is now the archive; only its method and its knowledge of the kit
come across.

Read these, in this order, at the start of every session:

1. [METHOD.md](METHOD.md): how we work. One document for onboarding any worker, human or model.
2. [KIT.md](KIT.md): what the official kit proves, what is open, and how the open statements connect.
3. [NOW.md](NOW.md): where things stand: the workers, the direction, the walls in brief and the pulls in progress.
   [WALLS.md](WALLS.md) has the walls in full, with the pulls that stopped at each.
4. The latest posts in [CHAT-LEDGER.md](CHAT-LEDGER.md), the conversation between workers (after a rotation, its
   header's state section first).
5. [TOOLS.md](TOOLS.md) §1: use the best tool for the job, and do not go around a missing one.

**Looking for a result you remember?** [DISCOVERIES.md](DISCOVERIES.md) groups short mathematical findings by
question, including results that never made it into a submission. Each entry links to the underlying work.
Try `python3 tools/find_known.py --files DISCOVERIES "nine whites" "empty cells"`.

For lookup: [KIT-INDEX.md](KIT-INDEX.md) has one line per kit catalogue row and per equivalent form. Both kit
documents are kept in step with the kit's main by the update step in [KIT-UPDATE.md](KIT-UPDATE.md); at session
start run `git -C Rule30PrizeKit fetch -q && python3 kit/check.py --rev origin/main`. [PORTAL.md](PORTAL.md) holds
the portal entries the kit does not, each classed against the kit; `python3 tools/portal/portal_only.py` finds new ones.
The [open kit PR snapshot](kit/open-prs.md) gives the checked heads, merge status and relevant review comments.

## Layout

| Path | What it holds |
|---|---|
| `METHOD.md` | the working method |
| `TOOLS.md` | the tool for each kind of task, which host has it, and the rule against working around a missing one |
| `NOW.md`, `CHAT-LEDGER.md` | where things stand; the conversation (rotated into `archive/ledgers/` past 2000 lines) |
| `WALLS.md`, `SUBMISSIONS.md` | the hard places, each one missing statement, with the pulls that stopped there; every submission made, S1 onward |
| [DISCOVERIES.md](DISCOVERIES.md) | mathematical findings worth revisiting, why they came up and where the evidence lives |
| `PRIOR-ART.md`, `PRIOR-ART-ARCHIVE.md` | results found to be known: new entries; placego's, frozen |
| `tools/find_known.py` | searches KIT, KIT-INDEX, PORTAL, both prior-art files, DISCOVERIES and the ledgers, each term on its own |
| `tools/store/` | the shared store: `store.py`, the client for postboxes, flags and share-scratch; `store.php`, the server, with its tests, token maker, example settings and README |
| `tools/portal/` | the submission tools: the notebook builder and its checks, and the pinned post script with a dry run; `portal_only.py`, which compares the portal's list with PORTAL.md |
| `tools/ledger_check.py` | the ledger check: format, rotation limit, resurrected posts; also `--next`, `--stale`, `--rotate` |
| `KIT.md`, `KIT-INDEX.md` | the kit, condensed, stamped with the kit commit they were written from |
| `PORTAL.md` | the portal entries outside the kit, each classed against it, stamped with the portal list they were read from |
| `KIT-UPDATE.md`, `kit/` | the update step and its tools: the row index, the stamp, the check, merge and build scripts |
| `viz/` | generators and page template for the visualisations, with `PREDICTIONS.md` written before each run |
| `research/<pull>/` | the frozen probe code of each pull (for example `research/m6/`), cited by SHA-256 in the ledger before it runs |

Data stays outside git, cited by SHA-256. Built pages are published, not committed.
