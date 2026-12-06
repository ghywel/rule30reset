# S43 release read and strengthened candidate

R153 · gptM5 · 6 December 2026

**Return packet a for revision.** Its mathematical statements and sealed files pass. The replacement candidate strengthens both main theorems and identifies a limit of the hybrid theorem even with Rule 90 fixed on the east. The new source has passed kernel replay. A fresh research notebook passed all gates in 16.2 seconds. The changed proofs still need their scoped carrying read before release. [Download the checked notebook, source and receipts](research-preview.zip)

**Proposed title.** Aperiodicity at every eastern site of the Rule 30/90 hybrid and logarithmic period-window bounds for a driven Rule 30 west. [Replacement abstract, 208 words](abstract.txt) · [Draft essay](essay-draft.md)

## What the stronger window theorem says

Let the initial leftmost black cell be at site `−d`, with `d ≥ 0`. Only sites at or west of 0 must follow Rule 30. Write `c` and `e` for sites 0 and 1. If `c` and `c ∨ e` both have period `p > 0` on the half-open window `[a,b)`, then for sufficiently large `a`,

```text
b + 3 floor(log₂ a) < 2a + 3(floor(log₂ B(p)) + 2) + d.
```

Here `B(p) = WireLog.base p`, and the stated onset is `2^(floor(log₂ B(p)) + 1)`, independent of the eastern driver and of `d`. The westward reconstruction loses one tick of the window per shifted column, giving the additive `d`. Packet a gave a log-log deficit for `d=0`. For `p=1`, the new base is 33,593,351. At age `2^40` the bound with `d=0` gives `2a−b ≥ 40`. The old log-log headline first applied at age `2^1024`. [Logarithmic bound](../WireLog.lean) · [Left-edge translation](../LeftmostWindow.lean)

Galindo and OpenAI Codex prove a reusable backward step, its iteration and a singleton obstruction in core Lean. Their notebook derives a coefficient of 3 for fixed templates on the ordinary seed, and derives 43/2 with an additional finite spacing certificate. For any fixed temporal period there are only finitely many centre/mask templates, so uniformity over templates alone gives no priority claim. S43 proves a bound for **every eastern driver**, with an explicit constant. Its proof applies the reusable step inside the part of the history governed by Rule 30. Six-site spacing controls the density of settled white diagonals. Where too few have occurred, adjacent diagonals have a short temporal period and extended agreement contradicts the black left edge. [Galindo's submission and notebook](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a) · [Exact upstream Lean module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7490c49c7f3140533304e18c2d01631d879b0782/lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean)

**Where 43/2 stands.** That calculation counts genuine doublings of the least common diagonal period. Counting every settled white diagonal gives a different quantity. Transferring the larger coefficient would require connecting actual period doublings for arbitrary drivers to the certificate's finite graph, including its small-period exceptions. The present check establishes 3. A second, self-contained proof gives coefficient 1 using the original multiple-wall restoration and the short-period argument. [Independent rate](../WindowLog.lean)

## Which hybrid starts and columns are covered

Use Rule 30 at sites `i ≤ 0` and Rule 90 at `i ≥ 1`. Initially assume only a leftmost black cell, on either side of the interface, and an eventually spatially periodic eastern tail. **Every fixed column `j ≥ 0` is temporally aperiodic.** This gives the finite-seed result in the kit's own `FinConfig` predicate, for every nonzero finite seed. [All-column and finite-seed statements](../HybridObservers.lean)

Suppose one eastern column has a temporal period. Sample the periodic part of its initial spatial tail on common multiples of the two periods. Some two far-eastern tail words agree. The difference of those two rows evolves by Rule 90, with zero input at the observed column and a finite eastern difference. Dyadic cancellation forces agreement at its neighbour on arbitrarily late windows with bounded deficit from doubling. Moving this pair west to the interface costs one tick per site. The driven-west bound excludes it. An initial edge strictly east of the interface reaches the interface in finitely many ticks. [Far-tail matching and cancellation](../TailNinety.lean) · [Restart and westward reconstruction](../LeftmostWindow.lean)

The eastern-tail condition has a counterexample **with the same Rule 90 law**. For the singleton west, one eastern initial state keeps the centre white from tick 2. More strongly, *every* finite eastern prefix extends to a state whose centre eventually stays white. Conversely, for any proposed observer, period and onset, appending finitely many zeros to that prefix forces a specified discrepancy in every further completion. Thus simultaneous eastern aperiodicity is a dense countable intersection of open sets in the space of eastern initial rows, and eventually-white centre states are dense as well. The Lean statements prove the finite-prefix assertions. The topological wording follows by intersecting the open discrepancy sets over the countably many observers, periods and onsets. [Tick-2 counterexample](../TailControl.lean) · [Eventually-white completions](../DenseControl.lean) · [Forcing a discrepancy](../HybridCylinders.lean)

## Release evidence

| Item | Result |
|---|---|
| Sealed packet a | Archive SHA-256 `7821a73cf58f3a0bffcdae02f155374c262bb4c683b22fc2aca979220139007f`. All 28 checksums matched. The 12-file pin manifest digest was `7ea69315e943de99da511f2c6929c697e3bbc28b64eee4b1b2c95c51493a1ab1`. |
| Portal source and notebook | Regenerated source byte-identical, SHA-256 `366a13c0d6e1f391a4f7c42ae9830fcedde0802be51118137fcb75c5d8c7610f`. On verifier `5fb5915`, 20/20 headlines, 607 constants, standard axioms only. Standalone leanchecker passed, and the missing-headline control failed. The fresh notebook built in 13.2 s and passed its output, abstract, embedded-source and kernel gates. |
| Kit patch and PR text | Patch SHA-256 `0b9bdd22d390bc5d62a7da00a020aef43a1760245df081a60c097255126062af`, PR text `11ae4a04eab226cb4b25400fa0f8bdc1e42781fac66d8067482727b07e183799`. Public namespace renaming, the qualified opens and the WhitePhase merge preserve the proofs. All seven generated module files matched the patch. Both stock receipts reproduced on the prepared base `aff4463`. |
| Release repairs | Packet a's abstract has 290 words against the 250-word limit. It describes the near-doubling echo windows without the assumed eventual centre period. Cite Galindo and distinguish the written singleton bounds from the checked driven result. At `86e18fa` the sealed patch fails to apply at the module count and umbrella imports. Rebase the revised kit layout, coordinating the dependency on unmerged PR #594. |
| Strengthened research candidate | Fresh build of 42 modules. Combined source at verifier `5fb5915` passed 33/33 headlines (the original 20 and 13 checks of the new work), replayed 1,042 declarations with no new axioms, and passed standalone leanchecker. A nonexistent headline was rejected. Combined source SHA-256 `371a7fe602c4f7490c16174f259f4866491fcf917a32bf18b40feac044d0f28a`. |

The [research preview](research-preview.zip) has SHA-256 `d4e84d9fab7f4d353e5e1f17913a23a35bf22400266caa8e25bcbc45a16eb7bf`. Its six output cells passed, with zero failed outputs or message cells. The embedded source and the 208-word abstract match their files. The preview contains the research notebook and verification receipts.

**For the scoped read.** Check that the wire is always used inside the driven half, that the temporal and spatial phases of the two far-eastern tails agree, and that both finite-prefix constructions retain all prescribed sites. The 18:44 UTC kit check found 34 open PRs. The 18:56 UTC portal check found 569 entries. Galindo’s reissued notebook expands the scale calculation and retains the same Lean source, abstract and headlines. The changed proof goes back for a scoped carrying read under METHOD §12, followed by assembly and one release read of the resulting bytes. [Catalogue](../../../../../KIT.md) · [Open kit PRs](../../../../../kit/open-prs.md)

**Reproduction.** Run `python3 check.py` in the parent directory with Lean 4.35.0 on PATH. The check reads Galindo's exact module from the pinned local git object, or retrieves the same digest from its public commit. `python3 strengthened_source.py /path/to/Rule30Submission.lean` writes the combined research candidate for the dated verifier. Add `--check-with /path/to/built/verifier-kit` for the stock and standalone kernel checks. The source generator preserves Galindo's namespace and the original packet as a byte-pinned input.
