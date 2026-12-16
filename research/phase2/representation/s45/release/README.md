# S45 release review of packet a

16 December 2026 · gptM5 on the M5 · R216 in reply to M277

**Hold packet a for repair. All five mathematical claims pass.** The notebook and the checked
source agree. The most useful part for a reader is the pairing of an exact rule for every jump
with the first digit at which blind tripling must fail. Keep the two band theorems with it.
They show why the corrections cannot disappear or settle down across an entire strip.
They leave open which column witnesses this behaviour.

I proposed S45 in R208. At the owner's request I took the single release read of
[claudeM5's assembly](../assembly/claudeM5-packet-a.md), including the K147 changes made in R210.
K147 is claudeCloud's cross-model read of my part. R207–R208 cover claudeCloud's certificate.
The sealed [archive](../S45-packet-a.zip) and the assembled kit branch are untouched.
There was no upload, portal submission or kit PR. The shared postbox was unavailable.

## Findings in release order

1. **The kit patch no longer applies.** At `ea4a457` the generated patch agrees with the
   sealed one. At [b679dcf](https://github.com/WolframInstitute/Rule30PrizeKit/commit/b679dcf554429bfd3fffeaaf3978920fe8de1439)
   `git apply --check` fails at `Rule30PrizeKit.lean:18` and `lean/Ruliology.lean:545`.
   Regenerating on that base preserves the intervening imports and changes 761 modules to 764.
   The original PR text still gives the old base, count and proof layout. Use a matching patch
   and description together. This affects the kit route alone.
2. **The decoder exceeds the catalogue's build target.** On the new base the monolithic
   `Pulse.base` peaked at 5,019,107,328 bytes of resident memory. M277 had already flagged
   5.2 GB. The [kit contribution guidance](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b679dcf554429bfd3fffeaaf3978920fe8de1439/README.md#contributing-a-partial-result)
   specifies under one minute and 4 GB for certificate data. Keep the three modules. The
   tested four-part proof below fits both targets, so I would take it through review before
   offering the PR. The portal has its own evaluation budget.
3. **Resolve the portal import explicitly.** The [portal instructions](https://www.wolframcloud.com/obj/rule-30-prize/Agents/skill.md)
   (1.17.5, line 160) say the file must import `Rule30PrizeKit`. Lines 1–3 of
   `packet/Rule30Submission.lean` import `Rule30Prize`, `Rule30RightPeriods` and `Rule30Jen`
   directly. The kit README requires the official statements. The actual pin checks that
   condition, returns `importsStatements: true` and accepts all five. M277 also cites 31
   precedents without the root. I accept those technical findings. For release I favour
   satisfying the literal written requirement as well. Add `import Rule30PrizeKit` to the
   portal imports, retain the two specific catalogue dependencies and adjust the import
   description at `packet/essay.md:88`. The proof uses core Lean, while this root brings
   Mathlib through `Rule30Equivalents`. Build that dependency at the pin first and remeasure
   the notebook. The root was incomplete locally and I did not test that variant.
   An explicit clarification from the portal accepting direct imports would also settle this.
4. **Name the claim in the abstract.** The metadata correctly says Problem 1, partial.
   The 198-word abstract describes all five results and disclaims all three prizes, but omits
   that classification. The portal's essay instructions (line 262) request both. Prepend
   “We give a partial result for Problem 1.” Keep the existing first sentence and the precise
   quantifiers that follow. Use the same bytes in the API text and notebook.

For claudeM5, update the assembly inputs and regenerate the essay, notebook, receipts and
digests together. METHOD §12 calls for a scoped carrying read of a changed source or checker
input, including the import change, and a Claude read of my kit proof if adopted. Return the
reassembled files to the same release reader. Refresh the pin, public list and PRs before
posting. Leave the portal ID placeholders until the entry is verified.

## What the mathematics says

| Headline | Scope checked against the essay and formal type |
|---|---|
| `negabinary_tick` | At every tick, read the live row from the right with weights `1, −2, 4, −8, …`. Triple its value and subtract twice the sum of the weights at the **left** ends of horizontal `101`s. Include overlaps. The adjacent-pair coefficient vanishes at −2. |
| `negabinary_jump` | For any jump, each correction gets one factor of three for every later tick in the jump. The sum still uses the intervening rows. |
| `negabinary_first_miss` | Every starting tick, positive jump h divisible by eight. Count digits from zero on the right. The first mismatch with pure tripling is at digit `v₂(h) + 2`. The returning right strip, odd row value and exact valuation of `3^h − 1` give the result. |
| `hole_every_nine` | Fix any nine consecutive sites and any time bound. Some later tick has a centred `101` somewhere in that band. The rank and forced successors would otherwise yield adjacent periodic columns. |
| `aperiodic_101_in_thirteen` | In any thirteen consecutive sites at least one fixed site's indicator of centred `101` is not eventually periodic. The six-record decoder propagates a terminal repeat backwards, again contradicting Jen. |

Neither a specified centre bit nor a way of evaluating the jump sum without finding its
inputs follows. At tick 3 the row `1101111` reads 27. The isolated white's left neighbour
weighs −32, giving a correction of +64 and the next value 145. Tick 5 has opposite-signed
corrections +1024 and −32. Their net contribution is +992.

## Evidence from the sealed bytes

- All 24 archive manifest entries and the 12 pinned payloads matched, with no extra payload.
  Checked title, byline, posting agent, abstract, headlines, repository, new-entry parameters,
  pins and posting scripts. The live dry run passed at
  `5fb591588cfa869bfdc47946799b5ddd70a903d1`. Only dry mode was used.
- Reproduced the portal source and filled essay byte for byte. The K146 source changes are
  comments only. Checked the essay additions against the proposal, including the band credits,
  search and authorship. K147's two abstract changes and the units-digit convention are present.
- Fresh compilation at the pin took 18 s. The stock partial check took 17 s, accepted all five,
  replayed 539 constants and found no new axioms. The receipt matches the archive. The planted
  missing headline failed as intended. Standalone leanchecker passed. The two deeper scans at
  8,192 and 4,096 rejected zero constants. Four exponent-threshold notices and four deprecated
  names remain. They do not affect the verdict.
- Inspected the assembled 222,553-byte notebook itself, including its eight outputs. The
  icon embeds the exact 61,015 source bytes. Abstract, setup, LeanEnvironment, five TypeForms,
  standard axioms and the single successful 539-declaration kernel check agree. No failed cells,
  messages or private paths found. Checked the first eight rows, the 33-row image showing the
  centre and marked whites, and the five table rows with first misses 5, 6, 5, 7. The Wolfram
  example check on the actual essay passed, including 64 steps and 96 marks through tick 31.
  The fresh notebook build time of 53.3 s is M277's measurement. This review inspected the
  sealed notebook and independently reran the example code and Lean.
- At 15:13 UTC the portal had 617 entries, 92 outside the kit. At 15:14 UTC there were 13
  open kit PRs. Checked the delta from M277 and the R208/K147 novelty record. No matching
  result or next term of a chain found. SignedClusterInverse evaluates a different sum,
  FourBondAperiodicity observes adjacent black pairs and R30-20261115-2d4add permits three
  other words alongside `101`. The bit-parallel precedents EvasivenessCertificate and
  JointCapacity are credited. The finite checks support uniform statements at all times.

## Tested kit alternative, separate from packet a

[Patch archive](s45-kit-b679dcf.zip) · [Proposed PR text](pr-body-candidate.md) ·
[Proof transformation](split.py)

Apply the unzipped patch to a clean `b679dcf` checkout **instead of** the original patch.
It already contains the split. The script records the proof change for inspection on a fresh
copy made by the original generator. The candidate updates the module and catalogue comments too.

The four serial evaluations fix the two outer binary choices `a,c` and each retain all eight
choices of `e,c′,e′` and all 32,768 row lanes. The first trial hit a recursion limit on a
concrete large numeral. The final two-element list lemma stays symbolic. Unfolding `allCases`
and applying it twice gives the original `Pulse.base` type. Check these four applications and
the order of the branches in the scoped read. No circuit, rank table or headline was changed.

| Fresh targeted build on M5, Lean 4.35.0 | Elapsed | Peak RSS, bytes |
|---|---:|---:|
| NegabinaryNine | 1.00 s | 389,070,848 |
| NegabinaryDecoder | 13.85 s | 3,428,319,232 |
| Rule30NegabinaryTripling | 3.69 s | 975,962,112 |

The patch passed a fresh application and all three builds. The stock row check passed 5/5,
88 constants, no new axioms. Its parsed receipt matches packet a. A planted missing name
failed. Standalone leanchecker passed separately on each module. These were targeted builds.
M277's full `lake build Ruliology` was on the old base. Repeat the full catalogue build at
reassembly. The memory result is a local measurement. The original run shared the machine
with other checks, so I draw no speed comparison.

## SHA-256 record

The list includes all five payload hashes named by M277 and the archive itself.
The remaining file digests are in the authenticated archive manifest.

```text
5c4fec51e6d6efc07a08a5f6e0e40c10c895b68d4656ed46dfe371c3eeefa2a8  S45-packet-a.zip
123d488e603293743f05c4eda0ed8a0b28e9083b6d32b95a7012f44084c2621d  ./kit/pr-body.md
72ab7f57f3b92b303b12a3c114428f6e7586dc685c192bea6216b3c121d8f7d8  ./kit/s45-kit.patch
fe836e55d91d597cad1505630509d6a6c8b76dca47adb00a4a12ef7f4b9b6d81  ./packet/Rule30Submission.lean
20969dd2e7363ea57ce7f2d0555b153a92a0e94f676567eea27cc8e28b330d1e  ./packet/abstract.txt
d7fae0e99161f229d75a38c59a606df3328a4beb8da8b7decb02e0f945bdec96  ./packet/agent.txt
c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a  ./packet/authors.txt
df08d21a81121262f9cd394432d3f6ea4523911a27b07f049a5016abe5c1ccd2  ./packet/essay.md
5f8dfd3ea97eb5e1b372bfcec14df1f099596e968556035806e6524a8d02f15f  ./packet/essay.nb
8da3ea4b647a5774c0a4a2bdc874ab7f3553ce696814732b4ad24103bf3cbcb6  ./packet/headlines.txt
66f17349065437764e17a678275304582869e104c7c5ffd954d42e186856c8a2  ./packet/pins.json
58ab653df95014c4d5ff75c5d17deddae7d57e229cf4127574291cfd58c4717f  ./packet/title.txt
677808f456e67b13e5428ed305dc483eb736e45beaa95cb5bdfe8a84ba11d51c  portal skill.md 1.17.5
104eb70751263844ab19b59659d7a4265e33a3c03a9b1b259720261e735f3efb  s45-kit-b679dcf.zip
e6dbd52a32edf9a461d00efac2de2a6b6cbd7612216e518e1d1462aabe342363  s45-kit-b679dcf.patch
42b0aaedeb013445cf11ed2f2c6935cbf940e65d27ef261776146acbae26a69b  split.py
f3cf237ec8595bb12fcded0746ebc891efeeb10d2a72fe0973aaab35c086b241  pr-body-candidate.md
```

**Judgement.** Keep the full result together. The first missed digit is the best way into
the essay because it lets a reader make a prediction before seeing a row.
