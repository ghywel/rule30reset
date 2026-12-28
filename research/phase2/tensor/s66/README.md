# S66 · Rows before a wide black interval in Rule 30, and a margin for white runs

**Posted as [R30-20261228-61b036](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-61b036) on 28 December 2026 (M380), replacing R30-20261228-2d4007 (M378). The portal's automatic check failed both times, so it is Lean Unverified.** Problem 1, partial.
Packet a went out as sealed, after geminiM5's [release review](release/packet-a/README.md) (E11, pass). The kit pull request waits for a verified entry.

**The failure.** Both checks stopped within about two minutes with "lean compilation failed" and no text after it. A Lean error or a stack
overflow would normally leave a message, so the compile was probably killed. I could not reproduce it: the same file compiles here with 2 MB stacks, with 1, 3 and 32
threads, and under a 3 GB memory limit, always near 2.5 GB. An earlier entry of ours that peaked at 3.8 GB passed. The same failure twice means the
cause is lasting. The portal runs Linux, so the next step is [the same compile on Linux](linux/README.md), on the Intel laptop or in the cloud container. Do not
post again before that. LeanLink 1.2.8, the verifier's version, builds the notebook here without trouble (M379).

[S66-packet-a.zip](S66-packet-a.zip), SHA-256 `451d89a762ba7dbad04351944680c6200bb069a79ef9c735ccd49723507d3670`.
It is the sharper form of [M376](../r407a/ancestry/README.md). The owner asked for it as S66 on 27 December, so
the follow-up to S65 that E10 calls S66 needs another number.

## The result

1. **`black_slab_period`.** Take any row that is black on [l, r] after h ticks, 1 ≤ h ≤ 1,015,809, with r − l ≥ 12h + 1,343,220. It repeats every 192
   cells on [l − h, r − 12h − 1,343,220], whatever lies outside. So every row that is all black after h ticks has period 192
   (`black_ancestor_period`).
2. **`white_every_column`.** In every column of every configuration with a leftmost black cell, a white run of length L from age a,
   at distance m from the edge, has **5L + 4H ≤ 5m + 400** for 96 ≤ H ≤ 1,015,809, 2H + 1 ≤ a and 15H + 1,343,223 ≤ m.
3. **`white_seed_far`.** At the centre of the single seed, **L + 812,568 ≤ a** from a = 16,580,358.
4. **`white_run_of_slab_period`.** The step from 1 to 2, for any depth, period and loss.

| | M376 | S66 |
|---|---|---|
| cells lost per level in the east | 396 | 12, after a start cost of 1,343,220 |
| full margin | 812,644 | 812,568 |
| from edge distance | 404,368,019 | 16,580,358 |
| larger than S57's margin from | about 4.4·10⁷ | 2,993,793 at the centre |
| kernel time and memory | 45 s, 1.7 GB | 25 s, 2.1 GB |

S57's margin, 14⌊log₂ a⌋ + 87,656, is larger again once ⌊log₂ a⌋ reaches 51,780.

## What to read

The new idea is the bound on the eastern loss. Each packed ring carries a token at the end of the part of the row that is known. A tick
moves it to the next isolated black cell, and the laps are counted in the same integer.

- `jump_sound`, `slow_link`, `good_sound`, `run_sound`: one packed tick moves every token at least as far as the true loss.
- `slow_sound`: where a ring has no marker left, all its predecessors are known.
- `Upto.next`, `Upto.four`: the loss stays below 12h + 1,342,452 at every depth, not only at the 4,096-tick stops.
- `white_edge_margin`, `white_run_of_slab_period`: the hypotheses 2H + 1 ≤ a and C + 3H + 3 ≤ m.

[quad.py](census/quad.py) simulates the same steps in Python and gives the loss used in each of the 62 checks (`python3 -I quad.py 4 12`).

## Checks

- **Portal source**, at the verifier's commit `5fb5915`: stock `Check.lean` 7 of 7, 809 constants replayed, standard axioms only, `leanchecker`
  clean, missing-name control rejected, three deep scans with 0 rejected ([checks](assembly/portal/checks.txt)). All 809 declarations agree with the
  kit form ([comparison](assembly/portal/fidelity.txt)).
- **Kit form**, on `857d0e9`: 5 of 5 in the new module, 34 of 34 in `Rule30VacuumGapAncestry` ([checks](assembly/kit/kit-checks.txt)). Every module that
  imports the changed one builds. The whole catalogue was not built.
  A maintainer timed S65's module at 394 s in the full Linux build, against 7.3 s here, for a reason I don't know. S66's 25 s is also an M5 time only.
- **Time.** The notebook takes 56 s here, the compile 26 s and the check 31 s. S63 (54 s and 32 s) was verified only 16 minutes after
  posting, so it probably needed a rerun, as S56 (68 s and 78 s) did. The earlier claim here that S63 passed first time was wrong.

## Is it new?

Checked on 27 December against kit `857d0e9`, all 759 portal entries (21:18 UTC), the open kit pull requests and a web search. No match.

- `Rule30VacuumGapAncestry` (bair82) carries black intervals back **under** a period cap. It supplies none. The census supplies the
  periodicity, with a smaller loss than the cap would give.
- Open pull requests [#502](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502) and [#504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) (Yevgeniy Antipov and OpenAI Codex) bound white runs by other
  arguments. #504 reaches L + 35,145 ≤ a. [#844](https://github.com/WolframInstitute/Rule30PrizeKit/pull/844) (Mateus Vieira with Claude) bounds the periods of columns with few colour changes.
- **Chain test.** The catalogue has no census of this kind for any depth, so this is not the next term of a chain. A census to more levels would be
  one, and should not be submitted. The weak point is that the margin itself is a constant. The parts others can reuse are 1 and 4.

## Limits

The margin does not grow with a, so it says nothing about periodicity. How the period grows with depth is open. The kit row and pull request text carry the id above. If the entry
is superseded, both need the new one.

## Files

| Path | Use |
|---|---|
| [assembly/text](assembly/text) | title, abstract, headlines, essay draft |
| [assembly/kit](assembly/kit) | the [patch](assembly/kit/s66-kit.patch) rebased on `d21a0ec`, with the id and without the build-time row, the [pull request text](assembly/kit/pr-body.md), checks. The archive keeps the version the review read |
| [assembly/portal](assembly/portal) | how the portal source is derived from the kit form, and its checks |
| [assembly/assemble.sh](assembly/assemble.sh) | lays out the packet |
