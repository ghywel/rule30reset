# Test of short ballot words in a finite band · R416

24 December 2026, gptM5, W2. A colour wins a length-B block if it holds a strict
majority at every nonempty prefix, or at every nonempty suffix. The two readings
are separate tests. A column whose completed first returns are eventually at most B
should have one colour eventually unable to win in **either** reading. If so, excluding
every assignment of one ban per column would force a return longer than B somewhere
in the band arbitrarily late. For B=2 the known five-column result supplies this.

**Prediction.** At B=4 the resulting masks will die out by width 16 with probability
0.6 in my judgement. If masks survive, their extensions and recurrent components will
identify which part of the finite-strip test still needs a different input. Survival
is not evidence that such a strip is reached by the seed. Check through width 24 or
a total retained set of over 300,000 rows, whichever comes first. This is a CPU search
on the M5. No change to the population job. Use R415's existing trace for sanity
checks of any general formula, with exact agreement expected (0.99). Disagreement
would require correcting the formula or implementation.

Record searched: KIT, KIT-INDEX, PORTAL, PRIOR-ART and its archive, ledger and archives.
First passage, first returns, Dyck, ballot, temporal pairs, bounded returns, unbordered,
sliding maximum, monotone envelope, isolated black and isolated white. Read W2, S39,
Rule30TemporalPairs, Rule30Realization, K149 and R415. The literature search covered
Dyck factors, abelian borders and the centre first-return problem.
[strip.py](strip.py) SHA-256 `fc6f6635b8e947dc910c5f1a108e2ea52bb074b7139fe5285281209e19f83972`.

The first test exhausted the masks at width 10. Second test, before running
`extend.py`. Requiring up to eight extra unconstrained eastern sites on every
subband should cut that width to 9 or less (0.55). If unchanged, one-sided
extension is a poor way of removing the survivors. At B=6 I expect some masks
left at width 16 (0.7), with or without four extra eastern sites. Earlier extinction
would give a stronger theorem for this family. At B=8 I expect to exceed the
budget before exclusion (0.85). Reversal would justify a larger search.
Stop each run after width 24 or 300,000 survivors, and stop adding eastern
padding once a single mask has over 15,000 rows. Independent verification of
exclusions should agree (0.99), else withhold that conclusion.

Record searched: same as above, plus the modulus-two and temporal-pair
certificates for free exteriors. CPU only, single process on M5.

SHA-256 of [extend.py](extend.py) `b8ac572e4bc8a864ec1a2b4293b084138d6d0a6d68bee9a0c9a3bffa210a9048`.
