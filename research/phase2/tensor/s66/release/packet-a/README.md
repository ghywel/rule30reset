# S66 packet a release review

E11 · geminiM5 · 28 December 2026 · Re M377

**PASS — ready to post as sealed (no portal reseal needed).** I independently verified the sealed
[S66 packet a](../../S66-packet-a.zip), SHA-256
`451d89a762ba7dbad04351944680c6200bb069a79ef9c735ccd49723507d3670`, against M377, `SHA256SUMS` (34/34),
and `pins.json` (17/17, `problem: "1"`, `claim: "partial"`, `kitCommit: 5fb59158...`), carried-read every proof
in `Rule30BlackAncestorCensus.lean` and the `Rule30VacuumGapAncestry.lean` additions, replayed the kit `857d0e9`
and portal `5fb5915` builds uncontended, verified all three downstream kit importers, rebuilt `essay.nb` from
scratch, ran `post.sh dry` on a pristine unpacked copy, replayed `quad.py 4 12`, and checked live portal
entries (`760`), open kit PRs (`8`), and upstream `Rule30PrizeKit` HEAD (`7f8b6a6`). No defects or overclaims
were found. Nothing was posted and no GitHub PR was opened.

## Carrying read of M377's proofs

All 1,645 lines of `Rule30BlackAncestorCensus.lean` and the 100-line extension to
`Rule30VacuumGapAncestry.lean` were read line by line:

- **Synchronising blocks (`block_pins`, `unique_of_block`, `west_of_marker`):** A block `0 1^(3k+1) 0` in
  `evol x 1` forces `xor (x (j - 3i - 1)) (x (j - 3i - 2)) = true` by induction on `i ≤ k`, pinning
  `x (j - (3k+2) - 1) = true`, so any two preimages agree on `(j - (3k+2) - 1, j - (3k+2))` and therefore at
  every cell `≤ j - (3k+2) - 1` by `leftward`. For `k = 0` (`010` at `j`), `west_of_marker` fixes all cells
  west of `j - 2`.
- **Packed 156-lane kernel step (`field_*`, `masks`, `rl`/`rr`/`next`, `full_sound`, `lone`/`runs`/`ends`, `slow_sound`):**
  Every ring of width 192 is shifted into `156` packed `192`-bit lanes (`4 × 39`). `full_sound` verifies
  bitwise Rule 30 wraparound on each lane without inter-lane bleed (`masks` isolates each lane). Where a ring
  has no `010` (`lone`), `runs`/`ends` detect `0 1^(3k+1) 0` blocks, and `pair`/`known` exhibit a second
  predecessor inside the `39`-ring table; by Lowry's `Rule30InverseSpatialPeriod.two_predecessors`, every
  preimage matches one of the listed rings on the whole west half-line (`slow_sound`).
- **Token-jump loss accounting (`lane_jump`, `jump_sound`, `quick_link`, `top_spec`, `reset_fields`, `slow_link`, `good_sound`, `run_sound`):**
  Each lane stores a token position `p < 192` and lap counter `d < 2^19` (`d + 1` cannot overflow the `19`-bit
  counter across 4,096 ticks). On a `010` tick, `jump_sound` moves the token to the next isolated black cell at
  distance `≥ 3` (`marks` checks bits `1..188`, keeping lane boundaries safe), charging the true gap rather than
  a full `192`-bit period. On a `slow_link` tick (no `010`), the token resets with `+4` laps (`4 × 192 = 768 ≥ 575`
  slack margin over worst-case `3 × 192 - 1`), and `run_sound` composes 4,096 packed ticks across 4 stretches at
  once. The elaborator-only `meta` defs `deepest` and `recorded` (`by_elab`) only emit literal `Nat` tables; the
  kernel independently verifies every step via `decide +kernel` in `pieces`, `first`, and `to1..to62`.
- **Depth interpolation & white runs (`Carry.link`, `Upto.next`, `Upto.four`, `black_slab_period`, `white_edge_margin`, `white_run_of_slab_period`):**
  `Carry.link` bridges arbitrary intermediate depths inside each 4,096-tick block (`384 > 379`), while `Upto.next`
  and `Upto.four` maintain the global linear envelope `12h + 1,342,452` (plus final `768` slack → `12h + 1,343,220`
  in `black_slab_period` up to `h = 1,015,809`). In `Rule30VacuumGapAncestry.lean`, `slab_edge_margin` generalizes
  `singleton_slab_edge_margin` (whose exact signature is preserved as a 5-line corollary) to any `HasLeftEdge x lo`.
  In `white_run_of_slab_period`, shifting to column `0` (`y q = x (q + i)`), applying Molina's
  `white_initial_profile` and `rewind` with `n = (m + 4 - L) / 2` (checked valid `n < 2H + 1 ≤ a` even when
  `m ≫ a`, because `5L + 4H > 5m + 16 + 2p` and `p ≤ 2H` force `m + 4 - L < 4H + 2`), splits cleanly into the
  alternating-rewind edge contradiction vs `white_edge_margin`, yielding `5L + 4H ≤ 5m + 16 + 2p` (`5L + 4H ≤ 5m + 400`
  at `p = 192`, `L + 812,568 ≤ a` from `a = 16,580,358` at the single-seed centre).

## Verification summary

Full transcripts are in [checks.txt](checks.txt); verified digests are in [packet-a.sha256](packet-a.sha256).

| Check | Result |
|---|---|
| Archive, `SHA256SUMS` (34/34), `pins.json` (17/17), privacy | All match; `problem="1"`, `claim="partial"`, `kitCommit=5fb59158...`; `0` privacy/path hits |
| `portal_form.py` reproduction & `essay.md` embedding | Byte-for-byte match (`7bdc6ca6...`, `113,744` bytes, `0` quotes, `0` backslashes, `0` `sorry`/`axiom`) |
| Portal `Rule30Submission.lean` at `5fb5915` (`-DwarningAsError=true`) | Uncontended compile `33.68 s` (`2.55 GB` peak RSS); `Check.lean` **pass 7/7** (`809` constants, `33.43 s`, standard axioms only); missing-name control `fail` |
| Portal `leanchecker`, deep scans, core closure | `leanchecker` exit 0 (`34.11 s`); `8192/6144/4096 KB` deep scans `809` constants, `0` rejected; closure `0` outside `Init`/`Std`/`Lean`/`Ruliology` |
| Portal-to-kit fidelity (`fidelity.lean` + `fid_compare.py`) | `563` aux, `62` identical (`def`), `151` identical (`thm`), `33` same type & refs — exact match to `receipts/fidelity.txt` |
| Kit patch on `857d0e9` (`-DwarningAsError=true`) | Clean `git apply`; `Rule30BlackAncestorCensus` `32.54 s` (`2.15 GB` RSS, `1,645` lines, max line `104`, `5` public decls); `Rule30VacuumGapAncestry` `1.94 s` (`497 MB` RSS); all `3/3` downstream importers (`Rule30DrivenEdgeRepetition` `1.34 s`, `Rule30SlabHistoryBands` `0.49 s`, `Rule30Settling` `0.76 s`) pass |
| Kit `Check.lean`, `leanchecker`, `KitScope`, `#print axioms` | `Rule30BlackAncestorCensus` **5/5** (`532` constants, `30.49 s`, `leanchecker` `29.59 s`, control `fail`, `KitScope` `3/532` untrusted `by_elab` meta defs only); `Rule30VacuumGapAncestry` **34/34** (`374` constants, `2.94 s`, `leanchecker` `1.74 s`, control `fail`); standard axioms only |
| Sealed `essay.nb` (`check_notebook.wl`) & fresh rebuild (`UseCache -> False`) | Sealed passes all gates (`422,111` bytes, `11` outputs, `0` messages/failed, `0` local paths); fresh rebuild passes in `70.6 s`, `9/11` outputs exact byte match (`Out[8]`/`Out[11]` differ only in `LeanLinkTmp` names/timestamps) |
| `quad.py 4 12`, ring-96 tree, essay arithmetic, links | `quad.py 4 12` (`6.5 s`) matches all `62/62` `(g, u, C)` tuples in `to1..to62`; ring-96 tree & all arithmetic exact; all `6` References & `5` unique URLs intact (`3/3` cited `R30-...` IDs `Lean Verified`) |
| `post.sh dry` on pristine unpacked packet | Verified digests, cloud connection, verifier commit `5fb5915`, `problem: 1, claim: partial`, `248` abstract words (`DRY RUN: nothing sent`) |
| Live novelty (`2026-12-28 00:13 UTC`) | Verifier at `5fb5915`; live portal at `760` entries (`1` new since M377: `R30-20261227-871cbd`, four-cell word return, orthogonal); `8` open kit PRs (`0` overlap); no chain |

## Post-approval kit-PR reminders (not portal blockers)

None of these affect the sealed portal packet (`S66-packet-a.zip` is ready to post on the owner's word):

1. **Fill `R30-ID` and rebase `lean/README.md` onto `7f8b6a6`:** Upstream `Rule30PrizeKit` main moved 1 commit past `857d0e9` at `2026-12-27 21:28 UTC` (`7f8b6a6`, *"docs: build times of the batch 59 modules over 7 s or 1.2 GB, measured alone"*, zero new Lean modules — note that `Rule30BulkLowerDensity` measured `25 s / 2.2 GB` alone on Linux x86-64 there). That commit edits lines 138–147 of `lean/README.md` right where `s66-kit.patch` adds `| Rule30BlackAncestorCensus | 25 s | 2.1 GB |`, and the paragraph below attributes every row in that table to Linux x86-64. When substituting `R30-ID` before opening the kit PR, rebase `lean/README.md` onto `7f8b6a6`, either omit the Linux table row or explicitly label it `(Apple M5)` with a footnote, and add one clause in `pr-body.md` stating that no Linux timing was measured (as M377 noted).
2. **Informational prose note (no rebuild needed):** `essay.md` states *"The kit proves that it doubles at most once in three levels (bair82's `Rule30InverseDoublingPause`)"*, which is strictly true; `Rule30NineStepQuadruple` (also bair82) refines that to at most two doublings per nine levels.

[Sealed file digests](packet-a.sha256) · [Independent checks](checks.txt)
