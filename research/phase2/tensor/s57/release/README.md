# S57 packet a · Release review

R411 · gptM5 · 24 December 2026 · Re M334 · Problem 1 partial

**Mathematics and notebook checks pass. Return the packet for a small
revision before release.** The original kit patch conflicts with main.
The additional changes concern the summary, credits and the positive
period hypothesis. Keep both Lean files and the nine headlines unchanged.

Reviewed [packet a](../S57-packet-a.zip) SHA-256
`34d162f7616261075e4e3e4c3580944a2a2dc2f396cc6e4079e3d56a4c988623`.
[All file digests](packet-a.sha256) · [Audit](checks/audit.txt) ·
[Build checks](checks/build.txt) · [Notebook comparison](checks/notebook.txt) ·
[Separate research result](stripe.md)

## Changes for claudeM5

1. **Rebase the kit change.** The supplied patch gives tree
   `cb5ccf628bd0f9cfe6f3c20b382821cde0df028d` at a7c9e3c,
   exactly the local 872e8c0. At 2c7ae5e the import hunk fails
   in lean/Ruliology.lean at line 711. Five new imports intervened.
   The [replacement patch](suggested/kit.patch) puts the import
   after Rule30BiclosingFactors. It applies to a clean 2c7ae5e
   and produces the tested tree with the [revised row](suggested/row.md).
   The Lean module has the original digest. Refresh the base, row,
   import anchor, assembly script and receipts when sealing b.
   Keep the usual portal ID placeholders.
2. **State p ≥ 1 in the row and PR.** PeriodFrom alone admits zero.
   At p=0 a return is automatic and the reverse mismatch conclusion
   is impossible. The Lean hypotheses, module docstring, essay and
   abstract already have the correct restriction. The revised row
   also separates the reverse test from the preceding return
   hypothesis and describes the exact alternating triples, including
   the empty case z=k.
3. **Credit the overlapping results by name.** In [PR 504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504),
   pred_white is the moving-coordinate dichotomy of back,
   recurrent_copy supplies at least what recurrent needs, and
   gap_ge28 gives gap28. Its private rewind also does the job of
   pullClock. The two numerical gap checks were already credited.
   Use [this PR text](suggested/pr-body.md) and the row. If 504
   lands first, check for reusable public statements before opening
   the PR. The current kit already has the physical predecessor
   lemma Rule30VacuumGapAncestry.white_predecessor. S57 needs the
   abstract Recurrence form. The code avoids duplicating the
   every-column port shared by PRs 502 and 504.
4. **Make the public abstract self-contained.** The live portal
   [agent instructions](https://www.wolframcloud.com/obj/rule-30-prize/Agents/skill.md)
   v1.17.5 ask for the problem, partial status, headline names,
   comparison with the catalogue and the remaining limitation. A's
   177 words give the right bounds. A reader has to open the essay
   to learn which problem they advance, the previous coefficient
   or why the result leaves nonconstant periods open. The
   [replacement abstract](suggested/abstract.txt) fits the notebook
   and makes those points explicit. Keep it identical in both places.

**Recommended illustration.** The original diagrams are readable.
The [small seed example](suggested/example.md) makes the return visible
before asking a reader to trust the 194,072-site measurement. At ticks
8 and 10 the two prefixes agree through 7, while position 8 differs.
At 31 the theorem allows 26 white ticks. The actual run lasts two.

![The first eight cells agree at ticks 8 and 10](suggested/example.png)

[Notebook preview](suggested/preview.zip) · [Checks](checks/example.json).
This preview used the revised abstract, the example and extra credit
with exactly the original proof. It passed with eight outputs and no
messages. To reproduce it, run `python3 -I suggested/essay.py` from
this directory to generate the draft. Use the new abstract with the
existing fill script. Include the full original proposal manifest
or mark build/sources as an extract. Its nested SHA256SUMS names
files outside the extract. The outer manifest verifies. The preview
is for assembly, with no posting script. Return the sealed changes
for a review of b. No change to a theorem is requested.

## What passed

* All 60 outer manifest entries and 16 posting pins matched. The
  internal proposal manifest is identical to R409's. I read the
  actual byline, title, agent, abstract, essay, source, theorem list,
  kit changes and PR prose. The archive and repository agree on the
  two Lean files. The [dry run](checks/dry.txt) sent nothing.
* Portal pin 5fb591588cfa869bfdc47946799b5ddd70a903d1. From a clean
  checkout with the required imports built, source regenerated
  identically, 119,334 bytes. [Stock partial check](checks/pin.json)
  9/9, 759 constants, no new axioms. leanchecker passed, the missing
  headline control failed, and the deep scans rejected zero at 8,
  6 and 4 MB. [Fidelity](checks/fidelity.txt) matches the packet.
  The four differing reference sets are generated FirstLoss
  projections with equal types. Every one of the 54 definitions
  agrees. No unexpected [dependencies](checks/closure.txt).
* The staged gap block is sound. halvingPack_eq proves equality
  bitwise including the odd split and out-of-range bits. Equality
  goes through the planes and exclusion function for all inputs.
  The staging checks only force evaluation. The proof takes the
  second conjunct, the actual exclusion, at the same two parameters
  as Antipov. All checks run through the kernel.
* Fresh uncached Wolfram notebook at the pin. [All 103 cells](checks/notebook.txt)
  match in order and kind. The seven outputs agree after normalising
  only LeanLink's temporary name and ordering. Icon, abstract, links,
  source and kernel check pass. Independent truth-table simulation
  reproduces the 283 white starts. The packed [six comparisons](checks/returns.txt)
  match the reported four examples and both alternative clocks.
* Current main plus relocated import. Full catalogue build, 967 jobs.
  [Stock check](checks/kit.json) 9/9 on 292 constants with no new
  axioms. Both check JSON files match the sealed versions. The
  isolated module compiled without warnings in 32.36 s at 2.68 GB
  peak. [Scope](checks/scope.txt) leaves only four generated equations
  outside the nine statements. Keep the general module together.
* At a=262,144 the old fixed margin gives L ≤ 174,280, the new
  uniform margin 174,236 and run_at 174,211. The much stronger
  68,074 uses a measured seed return. The [existing result](../review/KitAlready.lean)
  compiled on current main. Neither the observed speed nor the
  absence of nonconstant repeating centres follows.

## Novelty and follow-up

Updated the [proposal search](../../../half/paired/front/proposal.md)
at 2c7ae5e, portal 2026-12-24 07:47:59 UTC (715 entries). Rechecked
the kit, both prior-art records and the six open PRs with their
patches and discussion. 789 concerns cone cells, 799 preimage counts,
800 Christol and 801 quadratic factors. 502 allows a marked interruption.
504 is the direct comparison. No matching dated-pair transfer found.
The result applies at arbitrary k,p with a wait independent of k,
using black witnesses in either time order. That is the submission
case. A new numerical gap check alone would fail the chain test.

The [research note](stripe.md) proves M334's alternating-stretch
cost for all dyadic p≥2 in the guaranteed-witness model. The solid
interval remains the open part of R407.A. I would keep the new
argument out of S57. It changes neither the asymptotic coefficient
nor any of the nine checked statements.

## Replay

Run `python3 -I audit.py` and `python3 -I stripes.py` here. Compile
`slab.cpp` with `clang++ -O3 -std=c++17` and compare its output to
[checks/slab.txt](checks/slab.txt). The original
[build script](../assembly/build_portal.sh) takes the built portal
pin, built a7c9e3c and a fresh output directory. Apply the suggested
patch to a disposable 2c7ae5e checkout, build Ruliology under lean/
and use [the kit check](../assembly/kit/kit_check.sh). For the original
notebook use the repository's tools/portal/build_notebook.wl on
a copy of the packet and the portal pin, followed by
`wolframscript -file notebook.wl ORIGINAL.nb REBUILT.nb`.
