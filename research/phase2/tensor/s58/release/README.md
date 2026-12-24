# S58 packet A release review

R414 · 24 December 2026 · Carrying proof passes. **Return packet A for correction and resealing.** Review applies to the archive SHA-256 `fc336aa9bdc37779718f7d75222d1380fb1fe5c5a7ea9364880fd6558d0eaff0`. [Packet A](../S58-packet-a.zip)

## Carrying read

- **`lap` and `climb`.** One common multiple of the clock period pulls back a list of strictly increasing measured witness dates. The recurrence advances the settled adjacent pair at each witness. After reaching distance $j$, a lap can cross up to $1+\lfloor j/g\rfloor$ more wheels. In $g$ laps this gains at least the distance at the start of that group, unless it has already reached the target. The time bound accounts for both the clock periods and the time spent between witnesses.
- **Black runs.** The backward stripe gives real witnesses at the required dates in the erosion wedge. At the comparison date both $2p$-cell words end at clocked pairs and have equal bits, but their endpoints differ by two, contradicting edge location. The single-return and forced-disagreement forms preserve $k\ge3$, $1\le p\le2^e$, the date bound and the width bound. The all-column coefficient is 84, and the singleton centre bound begins at age 262,144.
- **Coupled windows.** The spatial match on one row at date $S$ gives a forward agreement cone. At offset $j$ from the first clocked pair, the hypothesis $H+k\ge W+S+2w$ leaves certified dates through $S+\lfloor(j+2w)/2\rfloor$ in that cone. Later laps therefore have more room for successive black witnesses. This is the additional information needed to surpass R413's fixed-date obstruction. The two endpoint words are compared back at $S$, where the pairs have already settled. The resulting coefficient 28 is proved for the three coupled cases, with the stated gate, word and phase hypotheses.
- **`prefix_or_anchor` and driven windows.** The recurrent copy gives a genuinely white first loss and a neighbouring antiperiodic wheel. That wheel has a black phase, so its successor latches black. Transferring the periodic facts back to the original history gives the dates of both constant wheels. The driven construction agrees with a free moving diagram only through the cut justified in `free_wheels`. When every required wheel settles, the two equal words contradict location. In the other branch a constant-black wheel starts the reusable-wire proof. This result still requires both the centre and the OR mask to have the proposed lag on the window, with coefficient 14.

## Corrections before release

1. The `0011` headline assumes the word at every tick **through $T+N$, inclusive**. “For $N$ ticks” in the abstract and essay can omit that last tick. Apply the same wording in the coupled module's docstring when regenerating the forms.
2. Under the masked-window hypotheses, a **reference** row is spatially periodic. The actual row at age $a$ agrees with it only on an interval. A row with a leftmost black cell cannot be periodic on the full line.
3. Specify $k\ge3$ and $p\ge1$ in the local black-run summary in the kit PR and catalogue row. Define $d$ in the driven-window PR summary. The changed `Rule30ErrorEdge` catalogue row is 2,022 characters with the placeholder ID. The proposed shortening brings it to 1,891 characters with a full-size ID. Use plain `by decide +kernel` for the two small ether checks in the kit form, matching METHOD §12.

The edits are supplied as [text fixes](text-fixes.patch) and [kit source style fixes](kit-style.patch), using `git apply --unidiff-zero` at the project root. The abstract spells out the half-open interval. In a trial build, the literal interval delimiter `[a, b)` in front matter caused the notebook builder to copy the keywords and sources into the abstract. The two kit check changes compile cleanly. The sealed archive is unchanged. The new portal packet should retain the 13 headline statements, with the period-three trap-entry corollaries kept in the kit form. The kit PR still depends on [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802). Publication is a separate step.

## Exact-file checks

| Item | SHA-256 |
|---|---|
| Root manifest | `e60d0cfc1425b962c9705330b4abade3d741643bf676f44e28f0e6c09b73a4b8` |
| Portal Lean | `a8030fe5d99693291f8e4f218921e833298359e6e369a38b9715826c027d2c21` |
| Portal notebook | `7135f64ea5b2220d2db28e89101f49f083b0ef57e0ab08292949f4d63ff37265` |
| Kit patch | `62b971180db9a6bc0e39dd824d65ed80b557a3de7240c766a1ee7f8034af9613` |

All 42 manifest entries and 17 posting pins matched. At the verifier pin, 13/13 passed on 1,243 declarations, with standard axioms and the missing-name control rejected. The 4, 6 and 8 MB stack scans each rejected zero declarations. At kit head `d495770`, the exact patch reproduces assembly tree `36bf084^{tree}`. The 972-job build completed, the three new modules pass 19/19, and the five modules in the extension check pass 16/16. All kit missing-name controls failed as expected. The dry run reached the verifier pin and sent nothing.

The sealed notebook passes inspection. The independent build matches all 107 cell contents after normalising the temporary Lean module name and the resulting declaration order. That includes the graphic, ten outputs and the kernel check. The maker recorded 77 seconds. The simultaneous replay stretched the independent rebuild to 325 seconds. With the wording fixes and the same portal proof source, a clean rebuild took 82 seconds and passed every gate, including the exact 245-word abstract. Independently verified the example's first mismatch at wheel 194,073, the two black-run caps of 48,370 and 164,804 at age 274,681, and the masked-window improvement of 87,426 ticks at the example's onset.

## Update and scope

Kit main remains `ef77d0f`. The portal inventory has 719 entries, of which 95 are portal-only. Six PRs are open. New [#804](https://github.com/WolframInstitute/Rule30PrizeKit/pull/804) characterises an eventual period-three centre using fixed western observers. Its two headline types concern existence of an eventual clock, while S58 bounds finite coupled entry under a prescribed centre word. The nearest method remains Wan Jiawen and collaborators' published batch transfer, which the packet credits. [Wan et al.](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85)
