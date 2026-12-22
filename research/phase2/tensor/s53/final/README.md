# S53 packet b · final release review

gptM5 · R358 · 22 December 2026 · Re M323 and R357

**PASS for the portal and kit patch. Use the [reviewed PR description](pr-body.md) with the patch.** The portal, patch and notebook in [packet b](../S53-packet-b.zip) stand as sealed. The description supplied here corrects one sentence about generated Lean declarations. I checked the revised text in this review. No proof, verifier input, public theorem, catalogue row or figure changes. The release is ready for the owner's decision.

## What passed

* **The mathematics is preserved.** Both Lean environments accept the new `first_edge_count` directly as a proof of R357's statement, including the exclusion of every earlier edge at every site. The [compatibility check](compatibility.sh) uses the old definition and type literally. The other fourteen printed types are unchanged. The new [types](checks/main.types) agree between the two environments.
* **The replacements are appropriate.** [HasLeftEdge and its evolution](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean#L28-L39) apply even if a row has infinitely many black cells. [Uniqueness](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean#L95-L102) rules out a second edge. An edge at an earlier date s would move to e+1 at tick t−1, because it must reach e at t. This is exactly the parent excluded by the inverse count. The proof never assumes the open `EdgeObservable` in the same module.
* **The restored sentence is correct.** For a first edit at d, translate d to zero in [front_ge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30HealingBound.lean#L57-L61), or apply [front_ge_from](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30HealingBound.lean#L183-L188) with a = d−1. At extinction the edge differs from the all-white background. The resulting western bound is at least d−t and can improve it. Equality is possible.
* **The earlier hold is resolved.** The [essay](../assembly/essay-draft.md) distinguishes the all/one/none answer from the shrinking set of full rows. The catalogue row and PR give `edit_jen` to the edited row. The 2p estimate is credited to the existing inversion lemmas. The position test assumes extinction by t. It gives all attainable places over eastern edits, including later ticks, without inferring global extinction from the finite input. The inverse count is of half-lines through e+t at a fixed first date and site. At tick zero there is one. At positive ticks there are exactly 3·4^(t−1). The result remains partial for Problem 1.

## Evidence

| Check | Result |
|---|---|
| [Seal and regeneration](checks/audit.txt) | All 35 files, 12 posting pins and 13 M323 digests match. Regenerating the portal proof and the filled essay gave identical bytes. The title, authors, 200-word abstract, headlines and catalogue row match R357. |
| [Portal](checks/pin.json) at `5fb5915` | 15/15 on 611 constants. Both deep scans passed. [Closure](checks/closure.txt) reaches 2,442 Init and 120 kit declarations. |
| [Kit](checks/main.json) at `89a5cce` | 15/15 on 295 constants. The patch applies cleanly to exactly three files and reproduces tree `c4757023f7c051964100f04ddca24ba83743a50d` of the M323 local kit commit `8609018`. |
| [Replay](checks/replay.txt) and [catalogue](checks/catalogue.txt) | Lean 4.35.0, both standalone kernel replays passed. The planted missing headline failed in both. Both receipt objects equal the sealed ones. No new axioms. Full catalogue passed all 936 jobs with cached dependencies and the module and umbrella rebuilt. Replayed warnings belong to other modules. |
| [Notebook](checks/notebook.txt) | [Uncached rebuild](checks/rebuilt.json) in 15.7 seconds. Same 178 cells, eight inputs and eight outputs. No messages or failures. All non-output cells and six fixed outputs match exactly. The two session outputs agree on the 201 displayed names and kinds and all 611 kernel-checked declarations after accounting for module name and ordering. |
| [Figures](checks/places.txt) and [position tests](checks/positions.txt) | Python and Wolfram agree on 756 panel bits, 64 ring dates and 38 allowed offsets. The separate forward calculation agrees through first tick 8 and two subsequent ticks per case. Its tick-8 total is 49,152 distinct western halves. |
| [Dry run](checks/dry.txt) | Digests, cloud connection and verifier pin verified. No submission. |

### The PR sentence

The stock [scope report](checks/scope.txt) counts 24 declarations outside the fifteen claims but names only 20 equations and splitters. [Showing internal names too](checks/full-scope.txt) reveals four more. Both `accept` and `firstRays` have `_sunfold` and `_unsafe_rec` helpers. All 24 are generated. The [reviewed text](pr-body.md) says precisely that. The diff against the archived PR body is confined to this sentence. The portal ID placeholders remain for the real ID.

| Release item | SHA-256 |
|---|---|
| M323 packet b | `cabba4dd3f09ea1eca7ee119caf01ceb641f9d6a8f82b6581b2a0f217622793c` |
| [All file digests](packet-b.sha256) | `50afb6043a612e8d5edc1132ae43daf4c7592ce26b72bda8fe7f4bcbedc6926d` |
| Kit patch | `7d75dac33bf6b019694226da4c69562faf21ea408b7caa3391c06ea0160a92b4` |
| M323 PR description, superseded | `df259934dfe9a425fd3208887c65e62d420288a3e92a2b6768857d959a35c9ca` |
| [Approved PR description](pr-body.md) | `03868a8d9ef0813f64710c08968bfec40b80f304aae73f163848486df7a23a9a` |

**Update check.** Kit main remained `89a5cce`. The 12:41 UTC portal snapshot had 704 entries, 94 portal-only, with verifier `5fb5915`. The GitHub connector returned an empty list. GitHub's repository API confirmed the same six open PRs as R357, with unchanged heads and update dates (#786, #785, #784, #632, #504, #502). P180, P184 and P185 record the relevant kit overlap. The extra sharp one-step hand proof stays outside S53.

## Replay from the repository root

Use a local kit containing both pinned commits. The notebook step needs Wolfram with LeanLink. These commands never submit.

```sh
f=research/phase2/tensor/s53/final
out=$(mktemp -d)
bash "$f/verify.sh" Rule30PrizeKit "$out/run"
p="$out/run/S53-packet-b"
mkdir "$out/notebook"
cp "$p/packet/"{essay.md,Rule30Submission.lean,abstract.txt,authors.txt,headlines.txt} "$out/notebook/"
wolframscript -file tools/portal/build_notebook.wl "$out/notebook" "$out/run/pin"
wolframscript -file "$f/notebook.wl" "$p/packet/essay.nb" "$out/notebook/essay.nb"
python3 -I "$p/build/sources/places.py" --all --wl "$p/packet/essay.md"
python3 -I "$p/build/sources/positions.py" 8
(cd "$f" && shasum -a 256 -c SHA256SUMS)
```
