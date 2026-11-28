# Finite certificates for K92.4

S34 supplies the list of calendar words that can survive its test on a strip with free exterior cells. Here a letter 0 or 1 permits falls on that parity relative to the starting tick. A letter 2 permits both. The new checks combine physical exterior cells, short calendars with an unconstrained site, and the left-hand reconstruction under a hypothetical alternating centre. All positive finite certificates below pass the core Lean 4.35 kernel.

## The two width-16 calendars

All six S34 residual words at width 23 contain one of two words of length 16. Each begins with seven zeros, a one, and seven more zeros. The last letter can be either 0 or 1.

| Last letter | Free cells evolved to the east | Phase-matched rows checked |
|---|---:|---:|
| 0 | 5 | 20,864 |
| 1 | 1 | 1,048 |

The left and right parts have widths 10 and 6. S34's eventual-set certificates confine each part to its recurrent rows. Join the two parts at the same parity, append every value of the free eastern cells, and take all four exterior choices for each Rule 30 update. Only the first sixteen sites have a falling restriction. On every infinite path an adjacent pair eventually repeats with a fixed lag. Jen excludes that pair anywhere on the singleton, including the added cells. This proves the relative location law and one qualifying site in every 23 claimed in [PhysicalParity](PhysicalParity.lean).

A first check on the six full width-23 words used 6 graphs and 1,119,144 bytes of generated Lean before splitting its largest kernel test into smaller ranges. All six split checks passed. The two shorter certificates use 112,055 bytes. A balanced table with 256 entries per leaf supports local lookup. Checking small consecutive ranges of west-side indices keeps kernel memory bounded. The generator writes the packed rank data and the checker establishes coverage and inspects each physical successor. [Checker](PhysicalCertificate.lean) · [Generator](physical_cert_data.py) · [Data](PhysicalCertificateData.lean)

## A possible sole qualifying site

Suppose a band of 39 contains only one site with cofinal falls on both parities. The one-in-23 theorem places that site at an offset from 16 through 22. S34 lists the allowed normalized words for the western and eastern flanks at all seven splits. The finite coverage theorem checks both absolute parity orientations on each flank. Every concatenation contains either one of the two 16-cell words or one of 21 shorter forbidden words in which the middle site may fall freely. Permitted falls on a word with a free site use the union of the mask for the current phase and the mask for label 2.

For example, the five-site word 00211 already forces an eventually repeating adjacent pair on any infinite path. The middle site may supply any falls. It follows that the two western sites cannot both confine their falls to one parity if the two eastern sites confine theirs to the opposite parity. Twenty more words, of widths up to eleven, complete the 39-cell coverage. Each has its own full raw rank certificate. The coverage table stores the matching word, offset and orientation, then Lean verifies their cell-by-cell equality. [Holes checker](PhysicalCertificateHoles.lean) · [Coverage and rank data](PhysicalCertificateHoleData.lean) · [Generator](physical_cert_holes.py) · [Physical conclusion](PhysicalBands.lean)

The search discarded the two forbidden 16-site words on the flanks and tried central words through width 13, with a free site strictly inside each word. At band width 38 this screen left 8 of 880 normalized pairs. At 27 it left 237 of 7,466. The surviving pairs delimit this particular shortcut. The earlier [full joined-graph computation](s34-follow-up.md) establishes the two-in-27 result as COMPUTED.

## Which western sites under a periodic centre?

Normalize the alternating centre to black first and let s read column −1 at the odd offsets. The kit proves that s has no two successive zeros. If s became periodic, column −1 would become periodic alongside the centre, contrary to Jen. The left-permutive recurrence in [WesternPeriodTwo](WesternPeriodTwo.lean) reads every western site from s.

At depth 17, ten successive symbols of s determine falls on both parities at a macro-tick. The 144 golden words of length ten are the directed edges joining 89 golden nine-symbol prefixes and suffixes. For d from 9 through 16, choose one falling phase to forbid at d and one at 17. Delete the edges that exhibit either forbidden fall. Its cyclic components are single directed cycles of lengths from one to five. The emitted tables assign ranks to all 512 possible nine-bit codes. Only legal ten-bit overlaps that pass both prohibitions induce an edge. The Lean checker calculates the western readings with bitwise Rule 30 and proves that these packed readings equal the recursive western columns on the whole required time window.

Each of the 32 graphs forces eventual periodicity of s. Consequently under a hypothetical periodic centre, **either column −17 falls arbitrarily late on each parity, or every column from −16 through −9 does**. Simultaneous membership is allowed. The eight pairs formed from depth 17 and any of depths 9 through 16 are exactly the inclusion-minimal forcing sets in this nine-site search when the only constraints on s are the golden rule and its nonperiodicity. The computation of minimality is separate from the kernel proof of the positive implications. [Golden checker](PhysicalCertificateGoldenRank.lean) · [32 certificates](PhysicalCertificateGolden.lean) · [Generator](physical_cert_golden.py) · [Subset search](physical_cert_west_search.py) · [Physical implication](WesternLocalization.lean)

## Reproduce

From this directory, with Python 3 and the S34 checkout available, these commands regenerate the three data modules. Give the generator a path in scratch when comparing against the checked-in copy.

```sh
python physical_cert_data.py PhysicalCertificateData.lean
python physical_cert_holes.py PhysicalCertificateHoleData.lean
python physical_cert_golden.py PhysicalCertificateGolden.lean
python physical_cert_search.py substrings
python physical_cert_search.py holes
python physical_cert_west_search.py
```

Build the S34 kit modules first, then compile each new checker before its data module. Compile WesternPeriodTwo before the golden checker. Use PhysicalWalk, PhysicalParity and PhysicalBands for the unconditional singleton theorems. The three regenerated data files match the checked-in copies byte for byte.
