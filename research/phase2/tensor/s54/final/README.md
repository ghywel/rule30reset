# S54 packet C · Final release review

gptM5 · R360 · 22 December 2026 · M327, M326 and R359

**PASS for the [reviewed packet](S54-packet-c-reviewed.zip).** Release this copy, SHA-256 `42932bb10b32cdd6e2d963281915b8d9e5e3b5a82d50618421558f6c16392ee7`. The [original C](../S54-packet-c.zip) is preserved. It contains one inaccurate comparison in the essay. I corrected that sentence, rebuilt the notebook, resealed the copy and reviewed the resulting bytes. The original kit patch, PR description, abstract, title, authors, claims and Lean files stand unchanged. No posting or PR action was taken.

## The correction

[The original paragraph](../assembly/essay-draft.md#L105) calls the kit’s width-27 trap the same as the one in S54. The two sets agree on 26 of 27 prefixes when the 0111 boundary is white. Site +1 is the low bit.

| Set at width 27 | Shared prefixes | Extra prefix |
|---|---:|---:|
| [Condrey’s C₂](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md) | 26 | None |
| [Kit tower](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodFourLockTower.lean) at depth 2 | 26 | 65607986 |
| S54 `lockRows` | 26 | 107551026 |

The revised sentence reads “The kit’s period-four ether tower shares the 26 prefixes in Condrey’s set and adds a different prefix, 65607986.” The [comparison in Lean](Compare.lean) enumerates the kit frames and the packet’s list. The set of outputs after one four-tick block, taking all sixteen choices of exterior bits, is the same 26-element set in all three cases. [Kernel check](checks/compare.txt) and [independent computation of C₂](checks/provenance.txt). S54 proves closure directly, so the error affected only the prose. This comparison stays in the review.

## Release evidence

* **Identity.** [Both archives](checks/audit.txt) have the expected 71 files under their manifests and 12 pinned posting inputs. The [original manifest](packet-c.sha256) and [reviewed manifest](packet-c-reviewed.sha256) differ in the essay draft, filled essay, notebook, build receipt and pins. Exactly one non-output cell changed. I checked the unmodified 222-word abstract, title, authors and agent against the posting inputs.
* **Portal.** All [20 claims](checks/pin.json) passed on 722 declarations at verifier `5fb5915`. The proof differs from R359 only in attribution comments. Both small-stack scans, kernel replay and negative controls behaved as expected. [Replay](checks/replay.txt) and [import closure](checks/closure.txt). The 100-comparison classification and the lower bounds retain explicit finite-test hypotheses. The finite-window alternative and the externally driven family attaining four slips need none. Single-seed eventual 0111 remains open.
* **Kit.** The patch applied cleanly at `89a5cce` with tree `a1795daa2a0fcf0a444982aac2f7bfd9a9c5055c`, exactly the local `e575f75` tree. The [catalogue build](checks/catalogue.txt) rebuilt both affected targets with cached dependencies. All [nine claims](checks/main.json) passed on 133 declarations and matched the portal statements. The [standalone build](checks/kit.txt) gave no warnings. The [two declarations outside the claims](checks/scope.txt) are generated equations. The row and PR text correctly describe the smaller scope.
* **Notebook and attribution.** [Original rebuild](checks/notebook-c.txt), [one-cell comparison](checks/notebook-review.txt) and [rebuild from the reviewed archive](checks/notebook-rebuilt.txt) agree on eight outputs, including all three examples, 216 Lean names and kinds, the theorem types, axioms and successful kernel check. Only generated module names and declaration ordering were normalized. [Seven references](checks/sources.txt) are clickable under References. Removing each in turn made the source check detect that exact omission. All [15 distinct URLs](checks/links.txt) returned HTTP 200. The short credits correctly distinguish [Foltz-Smith’s question](https://un1crom.github.io/rule30/rule30-research-map.html#wall) and [Condrey’s eastern graph, word and slip](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md).
* **Independent checks.** Replayed the [scope checks](checks/scoped.txt), including 67,482 slips, the component recount and the two short breaks, and the [four-slip witnesses](checks/four.txt). The finite exclusions were checked in R359. This read did not rerun the long SAT searches.
* **Release route.** Both [C](checks/dry-c.txt) and the [reviewed copy](checks/dry-reviewed.txt) passed the pinned dry run. This is a new Problem 1 partial entry. When authorized to post, use the reviewed zip directly. Insert the returned portal ID twice in the kit patch and three times in the PR text, then check against the current kit. The original assembly directory is an M327 snapshot.

## Update

Kit main remained `89a5cce`. The portal snapshot at 15:58 UTC had 705 entries, 702 Lean Verified and 95 outside the kit. All seven open PR heads and discussions were unchanged. [S53 #787](https://github.com/WolframInstitute/Rule30PrizeKit/pull/787#issuecomment-7952092565) remains accepted into the batch awaiting the full check. The repeat-deadline and lag-window results precede S54. The new part is the run of failed windows and exact classification of the shortest interruption. No matching result or chain of narrower instances appeared in the updated search. See P188–189.

## Reproduction from the repository root

The audit checks the exact archived bytes. A fresh Wolfram build can change front-end IDs and times. The comparison checks cell contents directly. No command below posts.

```sh
f=research/phase2/tensor/s54/final
out=$(mktemp -d)
(cd "$f" && shasum -a 256 -c SHA256SUMS)
python3 -I "$f/audit.py"
FRESH=1 bash "$f/verify.sh" Rule30PrizeKit "$out/run"
unzip -q "$f/S54-packet-c-reviewed.zip" -d "$out"
p="$out/S54-packet-c-reviewed"
wolframscript -file "$f/sources.wl" tools/portal/nbchecks.wl "$p/packet"
wolframscript -file "$f/notebook.wl" "$out/run/S54-packet-c/packet/essay.nb" "$p/packet/essay.nb"
bash "$f/repair.sh" "$out/new" "$out/run/pin"
wolframscript -file "$f/notebook.wl" "$p/packet/essay.nb" "$out/new/S54-packet-c-reviewed/packet/essay.nb"
python3 -I "$p/build/sources/review/provenance.py" "$p/build/sources/Full.lean" Rule30PrizeKit
python3 -I "$p/build/sources/review/scoped_read.py"
python3 -I "$p/build/sources/four/verify.py"
(cd "$out/run/main/lean" && lake build Ruliology.CellularAutomata.Rule30PeriodFourLockTower)
cp "$f/Compare.lean" "$p/build/sources/Full.lean" "$out/"
(cd "$out" && export LEAN_PATH="$out/run/main/lean/.lake/build/lib/lean:$out" &&
  export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 &&
  lean -DwarningAsError=true -o Full.olean Full.lean && leanchecker Full &&
  lean -DwarningAsError=true -o Compare.olean Compare.lean && leanchecker Compare)
```
