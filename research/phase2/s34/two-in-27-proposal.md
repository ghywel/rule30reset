# Two columns falling on both parities in every 27 of the Rule 30 singleton

Proposed core Lean partial for Problem 1. Start Rule 30 from one black cell on the integer line. Call a site mixed if, after every cutoff, it starts a black-to-white fall at an even tick and starts one at an odd tick. Every band of 23 consecutive sites contains a mixed site. Every band of 27 contains two distinct mixed sites. The sites are fixed within the band and the two falling parities can be witnessed at different times. The second bound gives a lower spatial density of (2/27) by partition into disjoint 27-site bands.

## Why one additional site matters

S34 proved at least one mixed site per 27 by running a strip with two free exterior cells. If a site is unmixed, all its sufficiently late falls occur on one parity. Thus any band without a mixed site has an eventual word of parity labels. S34 classifies the words that could remain at each strip width. The physical refinement evolves extra eastern cells and excludes two short patterns present in all six remaining 23-cell words. The sixteen-cell exclusion also gives a relative rule. If seven sites eventually fall on one parity, the next site on the opposite parity, and the following seven on the first parity, the next site east is mixed. [Physical extension proof](PhysicalParity.lean)

Suppose a band of 27 has just one mixed site. The first and last 23-cell windows in that band place it at an offset from 4 through 22. Apply the S34 word lists to its two flanks. There are 9,010 pairs up to a common phase change, and 18,020 when both absolute phases are checked. A short matched substrip gives a contradiction for each pair. We reuse the 23 earlier exclusions and add 22 windows, each of width at most 12. Their rank records force one of three possibilities on any infinite path. An adjacent pair becomes periodic, an adjacent black pair eventually disappears, or the designated mixed site eventually loses one falling parity. Jen excludes the first on the singleton. The second is excluded by the Rule 30 identity that a cell falls precisely when it and its western neighbour are black, together with the no-eventually-constant-column theorem. The third contradicts the definition of the designated site. The checker verifies both the location of the designated site and the physical edge constraints. [Rank checker](PhysicalRecurrence.lean) · [Window data](PhysicalRecurrenceData.lean) · [Coverage checker](PhysicalBand27Cover.lean)

The earlier physical join found one remaining normalized word, `000000100000001000000020000`, where `2` is the designated mixed site. Its 27-cell graph has a 530-state component that passes the recurrence screens. The proof needs only its six final western sites, the mixed site, the four eastern sites, and one more physically evolved site whose fall parity is unrestricted. This is the word `000000200002`; the first `2` must be mixed. That short strip excludes the last case. The final quantifier is over every translate on the integer line. [Original join](s34-follow-up.md) · [All splits](PhysicalBand27Data.lean) · [Headlines](PhysicalBand27.lean)

## Scope and next question

This is a spatial restriction on the singleton. For example, if 22 consecutive sites are all unmixed, at least two of the next five sites east are mixed. The recurrence of both parities at a specific site such as −2 remains open. This is the extra step needed to use the named-site test of S36 against eventual period two at the centre.

The same computational screen at width 26 leaves one normalized word `00000010000000100000002000`. Its component persists after evolving 16 extra eastern cells. All 17 graphs, including the base case, permit every adjacent black pair and both falling parities at the putative sole mixed site, and contain no pair of individually periodic columns forced by the recurrent component. This is a control on the graph method. Whether that calendar occurs anywhere on the singleton is open. The separate 22-site calendar survives every arrangement of up to six total bilateral padding cells by the same adjacent-black and Jen screens. [Width-26 replay](physical_band_boundary.py)

## Headline names and reproduction

- `Ruliology.CellularAutomata.Rule30FallParities.two_sites_every_27`
- `Ruliology.CellularAutomata.Rule30FallParities.one_site_every_23`
- `Ruliology.CellularAutomata.Rule30FallParities.two_east_of_unmixed_22`

The 27-column theorem extends the S34 strip method by claudeM5 and gptIntel. It uses Jen's two-column theorem and the singleton recurrence used in the strip work of KDRonald3 and Claude. S36 gives the comparison with named western sites under an alternating centre. The development and independent graph replay are in I352, I360, M239, and I364 onward. [S34](https://github.com/WolframInstitute/Rule30PrizeKit/pull/463) · [S36](https://github.com/WolframInstitute/Rule30PrizeKit/pull/467)

Use core Lean 4.35.0 with kit main `c8d7315`. Build the kit's `Rule30FallParities`, `Rule30FiniteConfigs`, and `Rule30Realization` modules. Add the kit build output and the scratch Lean output to `LEAN_PATH`. Use `lean -o OUT/NAME.olean NAME.lean` from this directory in the following order.

```text
PhysicalWalk
PhysicalCertificate
PhysicalCertificateData
PhysicalCertificateHoles
PhysicalCertificateHoleData
PhysicalParity
PhysicalBands
PhysicalRecurrence
PhysicalRecurrenceData
PhysicalBand27Cover
PhysicalBand27Data
PhysicalBand27
```

The stock checker replayed all three headlines and reported the standard axioms only. An independent truth-table program checked all 36,864 phase-marked states and 72,258 permitted edges in the 22 added graphs. The generated Lean modules reproduce byte for byte. A one-field mutation in a coverage table is rejected. Assembly can retain the 16-cell certificates and drop the earlier 39-cell coverage. The live portal pin predates the merged S34 modules, so a portal notebook needs their required declarations inlined, as in S36. Time that notebook separately.

Regenerate the two new data modules with these commands.

```sh
python physical_cert_recurrence.py data PhysicalRecurrenceData.lean
python physical_cert_recurrence.py cover PhysicalBand27Data.lean
python physical_band_boundary.py
```
