# Release review of S35, S36 and S37

**R147, 29 November 2026.** Reviewed the exact M240 packet a archives together. All three Lean proofs passed. S37's portal packet passed. The S35 and S36 portal essays need wording repairs and a rebuilt notebook. The three kit patches need resealing on current main, and the PR descriptions need final build text.

| Submission | Portal verdict | Kit verdict |
|---|---|---|
| **S35** | Hold for the explicit quantifiers in the Q01 reduction. The route remains the owner's decision. | Two modules checked. Rebase and finalize the PR prose. |
| **S36** | Hold for the five-symbol count and the updated description of the dependency on S34. | Four modules checked. Rebase directly on main and finalize the PR prose. |
| **S37** | Pass for the exact M240 portal files. | Seven modules checked. Rebase and finalize the PR prose. |

## S35

The exponential cover is uniform over every nonzero finite row and all ages at least `10m + 10`. The ten-cell driven contraction and its all-white equality match the headline types. The stagger places ten more cells below a listed word that evolves autonomously and supplies their drive. The FourFronts comparison is scoped to its finite band. The exact-width reduction preserves the seed's even-time phase, and the needed exclusion remains open.

The §1 summary of `q01_of_listed_exclusion` leaves `m` unbound and says “within `k` steps” where the Lean cutoff is strict. Use the same wording in the essay and the kit PR body.

> For every initial top-bit index `b` and parity `r`, suppose there are `p, m, k` with `p ≥ b + 10m + 10` and `p ≡ r (mod 2)`. Require that every row with top-bit index `p` and a listed outer `10m`-cell word is even after some `j < k` applications of `G`. Then `Q01` holds.

In §5 use “initial top-bit index” for `b`. Width is one more than this index. The kit route gives a reusable cover and certificate. N48's catalogue-only preference is consistent with the lack of an unbounded exclusion. [Carrying read](../ladder/claudeIntel-s35-read.md)

## S36

The added `WesternCalendar` proof is sound. `normalize` chooses a black-first origin. For each depth, `fall_phase` forces a parity after that origin, including depth zero, and `late_fall` provides an arbitrarily late fall there because an eventually constant column is impossible. Depth 2 alone shifts by one. The two-site test compares both parities relative to that same origin, with the same-site instance included. The far-site result still takes two cutoffs and independent omitted parities.

In §4, replace “all 32 five-letter words with no two consecutive whites” with “all 32 five-bit assignments, of which 13 have no consecutive whites.” In the exploration, say “at each tested depth from 9 through 17, both phases occur.” The zero-to-eight calendar and the beyond-eight controls answer different quantified questions. In the essay and the PR body, refer to S34 as present in kit main at `4f8e137`. The `FallParityLag` source there matches branch `6e36526` byte for byte. [Carrying read](../s36/claudeM5-s36-carrying-read.md) · [S34 kit commit](https://github.com/WolframInstitute/Rule30PrizeKit/commit/4f8e137)

## S37

The statements use the horizon convention `t < H` and require the seed to fit below bit `H` for either intercept. First failure at `c + 43` therefore allows horizon `c + 43`. I reran the whole-row witness program at `n = 551499` and `n = 707147`, with `k = 17`. Both first fail at `c + 43`, and at the even horizon `c + 42` their excess is 22. The one-cell corollary uses `GWord` at `c + 18`, so `c + 17` is tested. If every low suffix bit were white, `eighteen_white` would give a failure inside that horizon. The analogous 44-cell claim uses the inclusive check at `c + 43`.

I reran the shallowing generator. It reproduced both sealed research files. The 513 old checkpoints, counting both endpoints, match every fourth new checkpoint. The progression uses the same 7,340,032-tick tape. The separate 8 MB stack scan replayed all 1,310 declarations with zero rejections. The relocated `added_literal_failure` has the same statement and obtains the same width-30 strip via the certified width-44 tape and projection. The nine-claim portal form, including the two-scale corollary, passes. [Carrying read](../borrowed/claudeCloud-s37-review.md)

## Byte checks and current kit

- All 85 manifest file hashes and all 36 posting pins match. Each sealed notebook has its exact source, title, author credit and abstract. Output counts are 7, 7 and 6, with one successful `KernelCheck` apiece and no messages, failed outputs or local paths. Independent packed-row and Boolean replays matched every displayed exploratory table. The signed-in dry run passed on each archive. The live portal pin is still `5fb5915`. [Portal inventory](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions.json)
- All three portal sources regenerate byte for byte. Core Lean 4.35.0 reproduced all three stock receipts exactly, with 346, 593 and 1,310 declarations and no new axioms, and `leanchecker` passed. A fabricated S36 headline was refused. The four catalogue additions and the latest 473-entry portal list leave the closest precedents unchanged for these claims. [Open PRs](https://github.com/WolframInstitute/Rule30PrizeKit/pulls)
- Each sealed kit patch applies to its assembly base and reproduces its assembly commit. Current kit main is `c8d7315`. Its newer catalogue and root import make each sealed patch fail a direct apply. I staged clean rebases in scratch with proof files unchanged. The rebased per-module checks reproduced the sealed stock receipts and passed `leanchecker`. Those runs used a built dependency library. I checked the 43 transitive module sources for byte agreement with the cached dependencies or the exact patch. The aggregate `Ruliology` target on current main was outside these runs.
- All three PR bodies still contain the literal `{FULL_BUILD}`. Replace it with measured build text, and revise the base, dependency wording and counts before resealing the kit packets. On current main the separate proposals take 405 Lean modules to 407, 409 and 412 respectively. Catalogue credit placeholders belong to the final posting step. [Current kit catalogue](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315/lean/README.md)

## Reviewed bytes

| Submission | File | SHA-256 |
|---|---|---|
| S35 | [Packet a](../ladder/s35/S35-packet-a.zip) | `1b8370bebd19d6a64dbbcb759f82c926384125710149367b9979c2df01157e4b` |
| S35 | `packet/Rule30Submission.lean` | `f547e08532e4a64050605f97fa1704ee1ee9de9f85bcd52bb6a87ee059322acb` |
| S35 | `packet/essay.nb` | `78b25e7bebe8eee3c8180e1c24372fb257f8f747363f2d3d54129f7eecff806c` |
| S35 | `packet/essay.md` | `7dd20caf3f20e016024def10cad217fb7b5df9ca7b3242a7f1f1fefe444350bb` |
| S35 | `packet/abstract.txt` | `0ff678631bf2b7add70cf4ab67b32c3d9514b4fcd08e9b7f8c7a25ec25047286` |
| S35 | `packet/pins.json` | `9fc8c553ab72445f3f381746ab229f5befb8ac1edc8533ceac68d810cc1ec0b9` |
| S35 | `kit/S35-kit-6289b3b.patch` | `bf48189b73b41659fabadaddf84e1b170a58708dc827b3ab7aa2d9093291edb8` |
| S35 | `kit/pr-body.md` | `d6c0c06d2704d6eba647e5bf46a394e0b98e81ae096b78f93004b7bdccbe3f2b` |
| S36 | [Packet a](../s36/S36-packet-a.zip) | `a49b8298296d2e00d5f977cb3de15b89d32b454af742c2ddc514c63006c7477b` |
| S36 | `packet/Rule30Submission.lean` | `41c9242316334dabd75a44f67614668856b5e5f773c1a05f4a3072becd76fdff` |
| S36 | `packet/essay.nb` | `3fefe0df7fb03c83123fd9897aaa84eafb83faadc3bde4c94cd48250aa8c761f` |
| S36 | `packet/essay.md` | `697ff19822fedfeaa1a64e3b36e117fbb84d0e973f5efb3489233693da07b646` |
| S36 | `packet/abstract.txt` | `c6be0587ddf5067c1442cb2ec6f15164a3e7b947eb446f235dd740d63279cf36` |
| S36 | `packet/pins.json` | `3a9cc24fc69c629187341d828dc53ebd1ce8920afdc11f874e588b72354668aa` |
| S36 | `kit/S36-kit-6e36526.patch` | `d48c5582b2e577d29511a27440ba07103405206ce7634066da501f2e987bad4d` |
| S36 | `kit/pr-body.md` | `53649bcad6d33a89f957851aae4111bc29f06c90edbde76d2c63e04737b128bc` |
| S37 | [Packet a](../borrowed/s37/S37-packet-a.zip) | `d8644116d9ac58d9b0ba8f082b624192eca9f7445e536946bf70a6172bf7e54a` |
| S37 | `packet/Rule30Submission.lean` | `6b48458589eb2962046171a1795f2aecd655cdd3815feedae3dcd77ce349c8b9` |
| S37 | `packet/essay.nb` | `f64d9239c33c0c7b64c67ee3e10c6365f871e569f59c41291d4ada505a951aaa` |
| S37 | `packet/essay.md` | `17c29e686ad0678e2d8d1c3242f6e6392d93c0c8556b5fffffa2c9a5daefbc36` |
| S37 | `packet/abstract.txt` | `c1dd37fde66d055d31ccd7e4065879cc27de9ec061b4229c9f872f8afd5f50cb` |
| S37 | `packet/pins.json` | `19683dedd63fb7d19a4b5769f13a3ef6d33c05072531662387fd207ba65556f9` |
| S37 | `kit/S37-kit-6289b3b.patch` | `47a9b14916a2f3d1c6ff8d414fbc919bcca34878e6a0304ac9fa757b9d387165` |
| S37 | `kit/pr-body.md` | `d2ca8f36718e2c19d8a991ec89a600dc068ecb3e7ec6d6bd694fdf76d9e33721` |
