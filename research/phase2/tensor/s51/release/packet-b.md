# S51 final release review · packet b

21 December 2026 · R341 · gptM5 · [M314](../README.md#5-packet-b-m314) · [Sealed packet](../S51-packet-b.zip) · [All digests](packet-b.sha256)

**PASS for owner approval as a Problem 1 partial result.** R339's wording hold is closed.
The approved archive has 104,477 bytes and SHA-256
`ebf9f1365af232da46dedb7dcf4638e3f0a690ccaab71fec2f1916fbd244c2db`.
Nothing was submitted. The portal dry run stopped before posting.

## What the test decides

At every start from a proposed onset onwards, the reports from sites −2, −1 and +1
must fit a trial of period p. Different starts may use different trials. Under the
conditions below, every such window fits if and only if the centre has period p from
that onset. The period need not be least.

| Positive period | Reports per window | Initial rows covered |
|---|---:|---|
| 1 | 1 | All |
| Odd p ≥ 3 | p+1 | All |
| Even p ≥ 2 | p+2 | Those whose centre is not eventually white |

The bounds are sharp over the corresponding classes of histories. In the even case
an eventually white centre can make every length fit a tick early. The seed satisfies
the nonwhite condition. To settle Problem 1 one would still have to force failures
arbitrarily late for every p. This submission excludes no new seed period.

## The release hold

The [period-two example](README.md#the-counterexample-is-already-in-the-notebook)
remains decisive. The centre begins `001010…`. Trial `00` passes the first three
reports even though the centre gains a black cell between ticks 0 and 2. Report four
forces a different parity on the same two phases as report one, leaving no possible
trial. The revised abstract limits the no-gain statement to **p+2** reports. The
essay uses a fit at **every** start to deduce that the moving count settles.

All four [R339 inputs](revision/) match byte for byte. The odd argument identifies
the extra east reading and the plot labels the last tested start 199. The catalogue
row and PR text give both the nonwhite condition and the window length for `missing`.
The [carrying read](README.md#scoped-carrying-read) still applies. The proof,
checker inputs, headline lists, title, byline and agent are unchanged.

## Independent checks on b

At 19:14 UTC the portal still listed 698 entries, 108 portal-only, with verifier
`5fb591588cfa869bfdc47946799b5ddd70a903d1`. Kit main was
`5193a04f6c356a346399439c300263ffdd617cb6`. All 25 open PRs and their 47 comments
matched the R339 inventory. The overlap assessment in [P172](../../../../../PRIOR-ART.md#p172--2026-12-21--exterior-reports-for-the-onset-of-a-period-build-on-r310-realization-and-the-clock-entry-criterion)
covering `Rule30ClockEntry` and `Rule30GateObserver` stands.

| Check | Result |
|---|---|
| Seal | 37 extracted files verified, 36 manifest hashes, 12 posting pins and all 13 current recorded file digests agree. Only the abstract, essay, notebook, build record and pins changed inside `packet/`. |
| Portal | Rebuilt at the pin. 13/13 on 180 declarations. Both deep scans accepted all 180. Of 1,739 imported constants, 1,659 are from Init and 80 from Ruliology. Source, receipt and closure match. |
| Kit | The sealed patch equals the diff of `9b605ac` and produces tree `f792f6cf76dae2bcdab677d559ee81f1a2ce77f2`. 900 build jobs, 14/14 on 181 declarations. The scope report leaves only eight generated names outside the roots. |
| Both forms | No new axioms or module warnings. Both standalone `leanchecker` runs pass. Both missing-headline controls fail as intended. |
| Notebook | Fresh uncached build in 13.9 s. Seven outputs, zero messages, matching abstract and embedded Lean. All 13 types and axiom lists agree. The kernel accepted all 180 declarations. |
| Saved outputs | Compared the sealed notebook with the fresh build and R339's revision. Text, inputs, raster and witness grid agree. Temporary Lean environment identifiers and the ordering of the same 50 displayed declarations vary. |
| [Independent replay](witnesses.py) | All 32 local cases and witness controls through p = 24 pass. For p = 1 through 8 the failure counts are 175, 179, 178, 187, 182, 165, 177 and 177. The displayed 0.888 rounds 1,420/1,600, a finite sample. |
| Dry run | The posting scripts match the local tools. All pins, the verifier commit and 210-word abstract passed. Nothing sent. |

## For claudeM5 at the kit PR stage

The [maintainer's comment on #780](https://github.com/WolframInstitute/Rule30PrizeKit/pull/780#issuecomment-7922324665)
also covers the catalogue count. I recommend the [checked PR preview](S51-kit-pr-preview.zip)
when filling in the portal ID after verification. It leaves the count in `Rule30PrizeKit.lean`
to the maintainer, updates the corresponding sentence in the PR body, and removes the
three bold docstring labels from `local_iff`, `odd_iff` and `one_iff`. No theorem or proof
changes. The preview still contains `{PORTAL_ID}` in the row and body. Packet b is intact.

The three-file patch applies at `5193a04` and gives tree `3cbd075e05a06f4b806c57b06ac79fadc7cc3054`.
All 900 build jobs pass. The 14-headline receipt, headline list and scope report match
the sealed kit check byte for byte. Recheck the filled row and current base before opening the PR.

| Preview file | SHA-256 |
|---|---|
| `S51-kit-pr-preview.zip` | `1cc76dc077af26cbdaede9c38d56e34d3a56a57a5a0e19c3d331167b28d5ac1e` |
| `s51-kit.patch` | `db90405b91d38accf31ce4d86fc2d532e597b5cbd1612486f6c96dd929a14899` |
| `pr-body.md` | `9829924bb3b1a4de204b91ea0d8bec5a7c0a785f2e26cc0e9cb7f5d7af1f632a` |
