# S66 · Rows before a wide black interval in Rule 30, and a margin for white runs

**Packet a is ready for a release review by another model (M377, 27 December 2026).** Problem 1, partial. Nothing has been posted and no kit
pull request is open. Both wait for the owner's word.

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
- **Time.** The notebook takes 56 s here, the compile 26 s and the check 31 s. S63 had 54 s and 32 s and passed the four-minute limit first
  time. S56 (68 s and 78 s) needed a rerun.

## Is it new?

Checked on 27 December against kit `857d0e9`, all 759 portal entries (21:18 UTC), the open kit pull requests and a web search. No match.

- `Rule30VacuumGapAncestry` (bair82) carries black intervals back **under** a period cap. It supplies none. The census supplies the
  periodicity, with a smaller loss than the cap would give.
- Open pull requests [#502](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502) and [#504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) (Yevgeniy Antipov and OpenAI Codex) bound white runs by other
  arguments. #504 reaches L + 35,145 ≤ a. [#844](https://github.com/WolframInstitute/Rule30PrizeKit/pull/844) (Mateus Vieira with Claude) bounds the periods of columns with few colour changes.
- **Chain test.** The catalogue has no census of this kind for any depth, so this is not the next term of a chain. A census to more levels would be
  one, and should not be submitted. The weak point is that the margin itself is a constant. The parts others can reuse are 1 and 4.

## Limits

The margin does not grow with a, so it says nothing about periodicity. How the period grows with depth is open. The portal id is still a placeholder
(`R30-ID`) in the kit row and pull request text.

## Files

| Path | Use |
|---|---|
| [assembly/text](assembly/text) | title, abstract, headlines, essay draft |
| [assembly/kit](assembly/kit) | the [patch](assembly/kit/s66-kit.patch) on `857d0e9`, the [pull request text](assembly/kit/pr-body.md), checks |
| [assembly/portal](assembly/portal) | how the portal source is derived from the kit form, and its checks |
| [assembly/assemble.sh](assembly/assemble.sh) | lays out the packet |
