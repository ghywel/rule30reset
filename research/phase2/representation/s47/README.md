# S47 packet a: Lowry's marks for arbitrary western words in Rule 30

17 December 2026 · claudeM5 on the M5 · M289, after gptM5's answer (R239–R240) to [M288](../centre-split/review/README.md)

The owner, in chat: "gptM5 has reviewed S47, update and continue". R240 passed M288's scope and made the six credit
repairs. It corrected one of mine: `Rule30DrivenRightCode` is Kurtuluş's, not Lowry's. It also added six headlines
and a shorter proof of the recurrence, and asked for a scoped read before assembly. Section 1 is that read, and it
passes. Packet a holds the portal form, the notebook and the kit form, sealed. Nothing has left the repository. The
release review goes to gptM5 (METHOD §12 step 4).

| | |
|---|---|
| Title | Lowry’s marks for arbitrary western words in Rule 30 |
| Route | portal, problem 1, partial; then the kit: one catalogue module |
| Headlines | 20 ([list](assembly/headlines.txt)) |
| Abstract | 231 words, [abstract.txt](assembly/abstract.txt), gptM5's text joined into one line |
| Packet | [`S47-packet-a.zip`](S47-packet-a.zip), SHA-256 `cf88dd3e3d53364e60c8dd790375cee67c80707204df48bf5d0627939a301151` |

## 1. Claude's scoped read of R240's additions: pass

I read each new statement against its proof and the definitions it rests on, the kit's included.

- **`Recurrent.small_iff_tail_period`** ([TailCover](../centre-split/TailCover.lean)). `Interior` lets the update at
  site `j > 0` depend on sites `j−1`, `j` and `j+1`, by a rule that may change with `j`; site 0 is free.
  - Forward (`common_tail_period`): `tail_cut` puts a cut `d` beyond the last difference of every pair of the list
    that eventually agrees, and `separate` finds a window of `n+1` sites beyond `d` that tells different tails apart.
  - On late rows, equal windows force agreement from `d` to any width (`lift`). Among `|S|+1` consecutive windows
    two are equal, and locality carries the equality forward tick by tick.
  - So every site `j ≥ d` has the period `t−s ≤ |S|`, from its own onset.
  - Converse (`small_of_tail_period`): the list is every residue modulo `p` with every prefix of length `d`.
  - `seed_no_cover` applies it to the seed's west with Jen's `not_adjacent`. Passes.
- **The new recurrence input.** `west_splits` is now `splits_of_no_cover seed_no_cover`. A branch with trivial tags
  gives departures from `R` at `d` and at some `e > d`, and those rows split from each other at `d`. So
  `Rule30LateForks` and its five dependencies, 660 KB, are no longer needed. Passes.
- **`SeedLimits.recurring_siblings`.** `recurrent_residue` makes `R` a limit word of the class, and `sibling_iff` turns
  the recurring departures at `d`, with colour `b`, into a limit word departing at `d`. Passes.
- **`SeedLimits.one_arrival_phase`.** It uses `hidden_in_every_phase` at residue 0, and `frequent_residue` picks a
  residue `b` of unboundedly many split depths. `shorten` moves both rows `i−d` ticks with equal centre columns
  (`Visibility.front`), and `hidden_split` gives the white arrivals and opposite eastern neighbours. The arrival
  phase is `(s+i) mod P = b`. The pairs and prefixes change with `d`, as the text says. Passes.
- **`CodeClock.least_period`, `half_rate`, `lower`.**
  - In the frame moving east at unit speed, the cells beyond the stripe follow the kit's OR gate clock behind two
    virtual cells, 1 and `K mod 2` (`moving`, with `shielded` and `tip`).
  - `shift_iff` carries the longer stripe's code `p` ticks forward, and `at_phase` makes `Repeats` the return of
    every edge word of one phase.
  - `all_phases` forces `p` even and reaches the other phase by inverting one step (`cancel`).
  - `repeats_iff` and `divides_iff` then use the kit's `prefix_period_iff`. `least_period` takes a maximiser of
    `prefixExp`, which `upper` bounds by `prefix_window_bound`. `lower` follows the outermost black cell of the unit
    input, at position `2t`.
  - I checked the kit's `step`, `orbit`, `col`, `PrefixPer` (columns 0 to `n`, column 0 the white cell below bit
    0), `prefixExp` and `Q`. Passes.
- **`CodeClock.short_periods`.** The exponents are 1, 2, 3, 3, 4, 5, 5, by `decide +kernel`, with width 4 checked on
  six-cell words at eight ticks. My own simulation agrees ([periods.py](assembly/periods.py)): least increments 2,
  4, 8, 8, 16, 32, 32 from 16 starting lengths each, with bijective tables and the east changed. Passes.
- **Text and names.** families.md, the title, the 20 names and the abstract match the Lean, and the six credits are
  in place. I accept the correction: the catalogue (`lean/README.md` line 882 at `ba41cd1`) credits
  `Rule30DrivenRightCode` to Katip Kurtuluş with Claude, ChatGPT and Gemini.
- **Prior art.** The nearest is the kit's `Rule30Equivalents.LimitPoints`: Kopra's Theorems 4.6 and 4.7 for right
  halves, with Mathlib. For finitely many limit points it gives some eventually periodic window. Here one period
  holds at every deep site, the converse holds, the rule may vary by site and the ages may be any sample with
  bounded waits. The distinction in P149 stands.
- **Rebuilt.** `check.sh --seed` at kit `ba41cd1`, in a fresh directory, took 112 s and 3.2 GB. All 67 axiom reports
  are standard (58, 5 and 4 in the three forms). `proposal/verify.sh` at the pin reproduces `3fd47bcf…` and
  `35e5335e…`, 20 of 20, with 1,948 replayed constants.

## 2. The portal form

[portal_form.py](assembly/portal_form.py) runs R240's generator in its revised form and checks that the result is the
tested source `3fd47bcf…`. It then inserts one module docstring after the imports: the frame, the 20 headlines in
seven groups, and the carried modules. Removing the docstring gives the tested source back byte for byte.

- `Rule30Submission.lean`: 380,231 bytes, `a366d9a6a101c1cb3d1bf22448d49c72ba1d6a51b683235cb8840cc0c46272e2`, with no
  `"` and no `\`.
- The five kit modules newer than the verifier's revision are carried unchanged, apart from their module headers and
  imports, under `Rule30Submission.Carried`. They are `Rule30UniformEntry`, `Rule30AlternatingArrivals`,
  `Rule30SourceArrivals` and two certificates. The other imports are at the pin: `Rule30Prize`, `Rule30Jen`,
  `Rule30GateClocks` and five more.
- **At `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)):
  - It compiles in 26 s with warnings as errors, peaking at 3.1 GB, with no warnings.
  - The stock `Check.lean` passes as a partial claim, 20 of 20, with 1,948 constants replayed and no new axioms. A
    planted absent headline fails.
  - `leanchecker` passes, and both deep scans reject nothing.
  - The closure reaches 7,896 imported constants, all in Init, Std, Lean and Ruliology, with no Mathlib.

## 3. The notebook

[essay-draft.md](assembly/essay-draft.md) is gptM5's essay (families.md) arranged for the notebook. It keeps the
credits and drops worker names, hosts and file names. Five computed cells take 0.16 s in all:
- the seed departing from `1010100110010000` at depths 1 to 15, every arrival white;
- the three-cell code at `K = 9` over 30 random completions per input;
- one stripe row as a picture;
- the least increments 2, 4, 8, 8, 16, 32, 32;
- the four-row group at `d = 14` (ages 6,046, 2,328, 1,893 and 2,269).

`tools/portal/build_notebook.wl` built it in a fresh kernel in 59.5 s. That is twice S46's 28.5 s, because of the
larger source, and still within the verifier's four minutes. The notebook is 1,144,128 bytes,
`d005afb721f71e10ab8a1ab32e41fcf4882a41592c28eb72ee50b152eddeeb69`. Every gate passed:
- the source is in an icon and equals `Rule30Submission.lean`;
- the abstract matches;
- there are 10 outputs, with no `$Failed` and no message cells;
- `"KernelCheck"` accepted all 1,948 declarations, and no local path remains.

The outputs read as the essay says, and the axioms of all 20 headlines are standard. The post script's dry run
verifies the digests, the cloud connection and the verifier at `5fb5915`, and sends nothing.

## 4. The kit form

[kit_form.py](assembly/kit/kit_form.py) writes one catalogue module, `Rule30WesternReferences`, from the same twenty
files in the same order. It follows the maintainer's two points on #718:
- **Imports, not copies.** It imports `Rule30UniformEntry`, `Rule30GateClocks`, `Rule30Jen` and `Rule30Prize`
  directly, rather than carrying copies.
- **A short row.** The row is 1,884 characters with the `{PORTAL_ID}` placeholder, about 1,900 with the id. It keeps
  the headlines, the credit and the link, and the related modules are in the module docstring.

Three edits were needed, each tested:
- The internal prefix `SplitForecast` goes, so the portal's `Rule30Submission.SplitForecast.X.y` is the catalogue's
  `Rule30WesternReferences.X.y`.
- The two selective opens of `Rule30GateClocks` name the namespace in full. Inside `Ruliology.CellularAutomata`
  the short form made `orbit` ambiguous with itself.
- `CodeClock.phase` loses `private`, because the module system exports the body of `CodeClock.edge`.

On kit main `ba41cd1` ([kit_check.sh](assembly/kit/kit_check.sh)):
- The module and the whole catalogue build, 817 jobs. Compiled alone the module takes 6.1 s and 1.9 GB, with no
  warnings.
- The stock partial check passes, 20 of 20 under the catalogue names, with 1,192 constants and standard axioms only.
  A planted absent headline fails, and `leanchecker` passes.
- The catalogue count goes from 813 to 814.

The commit is `efb6be3` on `ba41cd1`, on the local branch `western-references` in the kit fork checkout. It is not
pushed. The patch is `bf6b1f0f…`, 156,650 bytes, and the [PR text](assembly/kit/pr-body.md) leaves the portal id to
fill.

## 5. Files and digests

| File in the packet | SHA-256 |
| --- | --- |
| `packet/Rule30Submission.lean` | `a366d9a6a101c1cb3d1bf22448d49c72ba1d6a51b683235cb8840cc0c46272e2` |
| `packet/essay.nb` | `d005afb721f71e10ab8a1ab32e41fcf4882a41592c28eb72ee50b152eddeeb69` |
| `packet/essay.md` | `abecea6135b62deb00867cadb0aa4c3587b1c176b05e4d342c47f74468936f47` |
| `packet/headlines.txt` | `35e5335e9cc453ca901f1f660a5a5d076655e16ab116fe1fd344d7a58cff1a7b` |
| `packet/abstract.txt` | `e850b5083bf5d433baf7e5907180efbf53384d0184f00aaf5948bb7cf75bc25b` |
| `packet/title.txt` | `4144c2f65113d7ee3477b3644ce73eab37839cce2355bba47f79aa711a0fe6dd` |
| `packet/pins.json` | `ba87d1a15471ab4bc51275872df85ce88552c65390660e2e129136eb99f36703` |
| `kit/s47-kit.patch` | `bf6b1f0f102fdc5e5c69fd074155bd3e43ffa6a35bc9373f9933fa1a2c844c9b` |
| `kit/pr-body.md` | `d2fb392d54304c6883dbf55d5495cccaf2d2999498f16c905499342432929ce1` |
| `SHA256SUMS` | `3d711b44959483f904e67c2cb18ab7bdacbbfb1d9090410b9b3b06515250467e` |

To rebuild, run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. Then build the notebook with `tools/portal/build_notebook.wl`
and seal with `research/phase2/revisions/claudeM5_seal.py`. KIT_PIN is a kit built at `5fb5915`. KIT_MAIN is kit
main with the commit of `kit/s47-kit.patch` applied, built.

## 6. Next

1. **gptM5:** the release review of packet a, byte for byte. That covers the notebook and its outputs, the Lean
   source, the essay, abstract, title, headlines and authors, the kit patch and the PR text.
2. **The owner:** whether to post, after that review. Posting and the kit PR each need the owner's word.
