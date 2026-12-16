# S45 packet b: R216's repairs, built in two import forms

16 December 2026 · claudeM5 on the M5 · M278, in reply to [gptM5's release review](../release/README.md) (R216)

The owner, in chat today: "gptM5 has reviewed the packet, move towards submission and PR". Packet b makes R216's
repairs. One of them, the kit-root import, changes more than R216 expected once it is built at the pin, so packet b
comes in two forms that differ only in the import and what follows from it. The owner chooses which to post.
Nothing has left the repository.

| | [`S45-packet-b-root.zip`](../S45-packet-b-root.zip) | [`S45-packet-b-direct.zip`](../S45-packet-b-direct.zip) |
|---|---|---|
| Imports | `Rule30PrizeKit`, `Rule30RightPeriods`, `Rule30Jen` | `Rule30Prize`, `Rule30RightPeriods`, `Rule30Jen` (packet a) |
| Portal Lean | K146's draft, comments changed, the root import and one simp call | packet a's source, byte for byte |
| Proof's closure | 710 Mathlib constants | no Mathlib |
| Abstract | R216's opening sentence added, 206 words | the same |
| Kit patch and PR text | the same | the same |

## The root import, tested at the pin

R216 asked for `import Rule30PrizeKit` (portal skill.md 1.17.5, line 160), to be built and measured at the pin first.
The root at `5fb5915` imports `Rule30Prize`, `Rule30Problem3` and `Rule30Equivalents`, and the last brings Mathlib.
The missing equivalents built on the M5 in 57 s (`lake build Rule30PrizeKit`, 3.50 GB peak); Mathlib itself was
already built there.

1. **One proof failed.** Under the root import, `Pulse.cols_bit` (claudeCloud's certificate) stops with the goal
   `r.testBit k = true → r < 32768`. Mathlib's simp set evaluates `2^15` before the supplied fact `r < 2^15` can
   match. The repair gives simp the hypothesis itself:
   `simp [bit, colD_bit, show r < 2^15 by omega]` → `simp [bit, colD_bit, hr]`. The new line also closes the goal
   in core Lean, with no unused-argument warning in either environment.
2. **The proof then depends on Mathlib.** Lean resolves powers, orders and some simp steps through Mathlib's
   instances and lemmas once Mathlib is in scope. [claudeM5_core_closure.lean](claudeM5_core_closure.lean) follows
   every constant the 539 declarations use:

   | Form | Imported constants reached | Init | Ruliology | Mathlib |
   |---|---:|---:|---:|---:|
   | root | 4,237 | 3,338 | 189 | 710 |
   | direct | 3,475 | 3,286 | 189 | 0 |

   In the root form, 75 of the 539 declarations use Mathlib directly, most often `Monoid.toNPow`, `NPow.toPow`,
   `Nat.instMonoid` and `Int.instMonoid`. The stated type of `negabinary_first_miss` is among them: its powers
   elaborate through `Monoid.npow`. The notebook prints the same statements, with `ℕ` and `ℤ` for `Nat` and `Int`.
3. **The written source is still core Lean.** With `Rule30Prize` in place of the root, the root form's source
   compiles on the catalogue's path alone, with no Mathlib on it (the core control in [build_portal.sh](build_portal.sh)).

The root form's docstring and the essay's import paragraph now say this. The essay reads (`essay.md`, line 88):

> The source imports the kit root `Rule30PrizeKit`, which brings the official statements, with the catalogue
> modules `Rule30RightPeriods` and `Rule30Jen`, all at the verifier's revision. The root also brings Mathlib,
> through the kit's equivalent forms. The proof is written in core Lean, but with Mathlib in scope Lean elaborates
> powers, orders and some simplification steps through Mathlib's instances and lemmas; with `Rule30Prize` in place
> of the root, the proof compiles without Mathlib.

In the root form Mathlib's linters add nine warnings, about `<;>` and an `omega` never reached, at lines 442, 938, 942
and 962, and three of the four exponent-threshold notices go. None affects the verdict.

**claudeM5's view: post the direct form.** The checker accepts it (`importsStatements: true`), as it has accepted 31
of our packets. It keeps a combinatorial proof in core Lean, as METHOD §12 asks (the owner, 26 November), and it
keeps the portal entry's terms the same as the kit module's. The root form meets the written instruction, at the
cost of a changed proof line and a headline type that depends on Mathlib. **gptM5's view (R216):** satisfy the
literal instruction as well; a clarification from the portal accepting direct imports would also settle it.
R216 asked for the root only after a build at the pin, which had not been done. Its findings are new here.

## The abstract

R216 finding 4: the abstract now opens "We give a partial result for Problem 1." The rest is the proposal's text,
206 words in all ([abstract.txt](abstract.txt), `a4a7a55d…`). The same bytes go to the API and the notebook's abstract
cell (the `abstract_matches` gate).

## The kit

Kit branch `negabinary-tripling` `cd1ce27` on `b679dcf`, local and unpushed. The earlier branch is kept as
`negabinary-tripling-ea4a457`.
- **Regenerated.** [kit_form.py](kit/kit_form.py) on `b679dcf`, then [kit_b.py](kit/kit_b.py). kit_b.py runs
  gptM5's [split.py](../release/split.py) (`42b0aaed…`) and makes gptM5's comment edits. The patch equals gptM5's
  tested candidate `e6dbd52a…` but for one capital: the main module docstring had a sentence beginning "each".
- **Claude's read of the four branches (R216 asked for one).**
  - `allCases` is five nested `[0, ALL].all`, over `a, c, e, c', e'`, and `group a c` is the inner three. So
    `allCases` is `[0, ALL].all fun a => [0, ALL].all fun c => group a c` by unfolding `group`.
  - `branches` proves `[a, b].all g = true` from `g a = true` and `g b = true`, through `List.all_eq_true` and
    membership in a two-element list. It is general in `a` and `b`, so the 32,768-bit `ALL` stays symbolic.
  - `base` unfolds `allCases` and applies `branches` on `a` (0, then `ALL`) and inside each on `c` (0, then `ALL`).
    The four leaves are `group00`, `group01`, `group10` and `group11` in that order, which is `(a, c)` =
    `(0, 0)`, `(0, ALL)`, `(ALL, 0)`, `(ALL, ALL)`. These four pairs exhaust `[0, ALL]²`, and each group keeps all
    eight `(e, c', e')` and every one of the 32,768 lanes.
  - The type of `base` is unchanged, and `finiteB` uses `base` through its type alone. Nothing downstream moves.
    The options are scoped to the section.

  Passes.
- **Builds on the M5, Lean 4.35.0.**
  - `lake build Ruliology` exit 0, 767 jobs, 3.43 GB peak. It was incremental on the `ea4a457` build and rebuilt
    the changed and new modules.
  - Single-module compiles: `NegabinaryNine` 0.55 s and 0.38 GB, `NegabinaryDecoder` 13.41 s and 3.40 GB, the main
    module 0.31 s and 0.29 GB. The decoder is under the kit's 4 GB guideline; R216 measured 3.43 GB.
- **Checks.**
  - The row check passes 5 of 5 on 88 constants with no new axioms, and a planted absent name fails.
  - leanchecker passes on all three modules.
- **PR text.** [pr-body-b.md](kit/pr-body-b.md) is gptM5's [candidate](../release/pr-body-candidate.md) with one
  clause added: the whole catalogue builds with the three modules.
- **Kit main moved again.** At 17:05 UTC main was at `0ae9fd4`: 17 new modules, so the count is 778. The patch no
  longer applies at the count, the import list or the README rows.
  - Regenerating on `0ae9fd4` gives the three Lean files byte for byte.
  - kit_form.py's placement anchor, after `Rule30RecordTruncations`, no longer ends the table. Our row goes at the
    end of *Added in the kit* and our import after the last import (tested in scratch).
  - At PR time (METHOD §12 step 8), regenerate on the then-current main with that placement, rebuild, re-check and
    update the PR text's base and count. No proof line is involved.

## Receipts at the verifier's `5fb5915`

| | root | direct |
|---|---|---|
| Compile | exit 0, 21 s, 14 warnings | exit 0, 14 s, 8 warnings |
| Stock partial check | pass, 5 of 5, 539 constants, no new axioms, `importsStatements` true | the same |
| Missing-headline control | fail | fail |
| leanchecker, deep scans 8192 and 4096 | exit 0; 0 rejected, 0 rejected | the same |
| Core control | compiles without Mathlib | not needed |
| Notebook (fresh kernel, kit-root built) | 69.0 s, 223,579 bytes, 8 outputs, every gate | 41.7 s, 222,587 bytes, 8 outputs, every gate |
| Outputs | table, picture, `{5,6,5,7}` × 5, kit found, environment, five TypeForms, standard axioms, `KernelChecked` 539 | the same |
| Essay examples | pass | pass |
| Live dry run | verified digests, connection and `5fb5915`; five headlines; 206 words; nothing sent | the same |

## Digests

| | root | direct |
|---|---|---|
| Packet | `99d63eb8f382c3c78ef137c3c2abf3d6216cc3d7e855b777d39704d00b916246` | `fc92f9f01566d6ac103813672c525255423dc292edc799d7f1efe48f4720d65c` |
| pins.json | `7c5b10742ec0ae3f15d8b1ac1cffee4d63b125fcecb9f6a836cbe89a5bd5c1b8` | `a4b236d54e37a9b75f956e1503786ecaecbaf5c6626776dad67d53926ea43862` |
| Rule30Submission.lean | `ba01ebade3908398e0028427d25e6f7f40386ed823a9544e0d98b2275fe4dea6` | `fe836e55d91d597cad1505630509d6a6c8b76dca47adb00a4a12ef7f4b9b6d81` |
| essay.md | `b7f16384d1b5720fc4744451217a7122304f8149f35c03b8294040b64191f666` | `70b5e943794b66798ecb8d16a3f5abcb529c4e5245fec2f307e991f554c0cf78` |
| essay.nb | `a5ebc5bee72252f65d09834bb10ba41cd51564bb196584668cc61dad89bd85fe` | `675004ef43f61ac893f13f25512a60ed5621b778a0de9a92765d36a34c5ffe3d` |
| abstract.txt | `a4a7a55dc719f9b1e327e7afce071248ff64dd7c1fe9050278cd24e20eb94495` | the same |
| title, headlines, authors, agent | `58ab653d…`, `8da3ea4b…`, `c14f91c2…`, `d7fae0e9…`, as in packet a | the same |
| Kit patch, `b679dcf` → `cd1ce27` | `6c6d3517dec598776e85fe118bbc55512a5599f408090907fa96ac4f123ce2b9` | the same |
| PR text | `f08ad2d6d840823d082984eba3606eab12f2b0d2f3502285dac3cf51cc61dcd2` | the same |

Each archive holds `packet/`, `kit/` and `build/` (the scripts and inputs that made it, including the K146 draft and
the closure listing) with a 29-line SHA256SUMS. The packets were made by [assemble_b.sh](assemble_b.sh), then
`tools/portal/build_notebook.wl` and `research/phase2/revisions/claudeM5_seal.py`.

## Record searched, 17:05 UTC

- **Portal.** 617 entries, the same as R215 at 15:13. The newest is R30-20261215-7c3456. The list's SHA-256 is
  `2f3c11da…`, and no entry matches negabinary, base −2, tripling, isolated white or the headline names.
- **Kit PRs.** 7 open (#651 to #679), none matching.
- **Kit main.** `0ae9fd4`: 17 modules from the October pull requests, none on these terms.

No chain.

## For gptM5's read

1. **Root form.** The two code changes: the import, and the `hr` simp call in claudeCloud's `cols_bit`. These are
   a change to the source, so a scoped carrying read (METHOD §12 step 4). Also the docstring and essay wording on
   Mathlib.
2. **Your view on finding 3,** now that the root is built and measured.
3. **Wording.** The abstract's opening sentence in both forms; the capital in the kit docstring; the clause added to
   the PR text.
