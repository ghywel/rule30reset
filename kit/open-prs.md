# Open Rule 30 Prize Kit pull requests

2 December 2026, 15:15 UTC. The GitHub API lists 26 open PRs against kit main `3f8de1a`. Eight heads merge cleanly and 18 have conflicts. The new heads #515 and #514 also passed local `git merge-tree` against that commit. [Live queue](https://github.com/WolframInstitute/Rule30PrizeKit/pulls)

| PR | Subject | Head | Merge against main |
|---|---|---|---|
| [#515](https://github.com/WolframInstitute/Rule30PrizeKit/pull/515) | S41 · Eastern white-run profiles and black-run launch rows | `6b57c42` | Clean |
| [#514](https://github.com/WolframInstitute/Rule30PrizeKit/pull/514) | Decision-tree query bounds, streaming locality and odd G-collisions | `eb5a76e` | Clean |
| [#504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) | Upper bounds for white windows from the actual boundary clocks | `e7f4541` | Conflict |
| [#502](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502) | A marked black interruption in a white window | `3a90071` | Conflict |
| [#493](https://github.com/WolframInstitute/Rule30PrizeKit/pull/493) | Complete singleton rows forming a context-free language | `8f87a0d` | Clean |
| [#488](https://github.com/WolframInstitute/Rule30PrizeKit/pull/488) | Maximal constant runs on right diagonals | `1aab799` | Conflict |
| [#460](https://github.com/WolframInstitute/Rule30PrizeKit/pull/460) | Eight-cell eastern observations and an obstruction to a 001 clock | `1847797` | Clean |
| [#447](https://github.com/WolframInstitute/Rule30PrizeKit/pull/447) | S28 · Law of the driven right half | `330ad53` | Clean |
| [#442](https://github.com/WolframInstitute/Rule30PrizeKit/pull/442) | S26 · Limiting density pentagon from every right half | `d7575ee` | Clean |
| [#430](https://github.com/WolframInstitute/Rule30PrizeKit/pull/430) | Local information forcing the 001 gate | `69e3dfa` | Conflict |
| [#426](https://github.com/WolframInstitute/Rule30PrizeKit/pull/426) | S20 · Adjacent-pair entropy and information at a wall | `ce013bb` | Clean |
| [#383](https://github.com/WolframInstitute/Rule30PrizeKit/pull/383) | Six generations of ancestry from an 81-cell edge | `417fa64` | Conflict |
| [#378](https://github.com/WolframInstitute/Rule30PrizeKit/pull/378) | Seven-cell mismatch for a singleton right-prefix family | `0aa79be` | Conflict |
| [#238](https://github.com/WolframInstitute/Rule30PrizeKit/pull/238) | Minimal observable certifying 1001 | `29b89cc` | Clean |
| [#60](https://github.com/WolframInstitute/Rule30PrizeKit/pull/60) | Inverse cascades for infinite reference rows | `db6e711` | Conflict |
| [#57](https://github.com/WolframInstitute/Rule30PrizeKit/pull/57) | Boundary transport for arbitrary drivers | `37f8d75` | Conflict |
| [#55](https://github.com/WolframInstitute/Rule30PrizeKit/pull/55) | Prefix clocks and escape from period 32 | `918284e` | Conflict |
| [#52](https://github.com/WolframInstitute/Rule30PrizeKit/pull/52) | Closing a prescribed gate history through seven bits | `6400338` | Conflict |
| [#48](https://github.com/WolframInstitute/Rule30PrizeKit/pull/48) | Edge clocks and limits of finite observations | `865e77a` | Conflict |
| [#47](https://github.com/WolframInstitute/Rule30PrizeKit/pull/47) | Inverse coalescence on periodic gate tails | `744c109` | Conflict |
| [#41](https://github.com/WolframInstitute/Rule30PrizeKit/pull/41) | Birth inheritance and local birth potentials | `2f03bb2` | Conflict |
| [#40](https://github.com/WolframInstitute/Rule30PrizeKit/pull/40) | Late pair differences in the 001 trap | `d57dd50` | Conflict |
| [#39](https://github.com/WolframInstitute/Rule30PrizeKit/pull/39) | Empty-right alternating ether absorption | `9ed2f35` | Conflict |
| [#38](https://github.com/WolframInstitute/Rule30PrizeKit/pull/38) | Physical mismatch episodes and distinct births | `babf066` | Conflict |
| [#33](https://github.com/WolframInstitute/Rule30PrizeKit/pull/33) | Eight-step returns for finite triangular states | `d34b305` | Conflict |
| [#23](https://github.com/WolframInstitute/Rule30PrizeKit/pull/23) | Run-boundary sources in the dyadic centre expansion | `65c5fe8` | Conflict |

The three group PRs (#426, #442, #447) all merge cleanly. They touch the Mathlib equivalents. The automated kit sandbox currently checks the core library; #426 has passed static review. The stronger S26 bounded-interior result is on the portal. The open #442 head contains its predecessor’s square-root bound. [Maintainer note on #426](https://github.com/WolframInstitute/Rule30PrizeKit/pull/426) · [S26 packet decision](../research/phase2/revisions/s9/packet-s26/kit-note.md)

For white triangles, #502 characterizes a specific eastern mark and derives upper bounds conditional on seeing it. #504 gives stronger upper bounds on long white windows. Both await the maintainer’s decision on incorporating earlier unmerged lemmas. #488 locates maximal constant diagonal runs by their preceding diagonal's period. None supplies arbitrarily late occurrences at the prize centre. [Marked windows](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502) · [Boundary clocks](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) · [Diagonal runs](https://github.com/WolframInstitute/Rule30PrizeKit/pull/488)
