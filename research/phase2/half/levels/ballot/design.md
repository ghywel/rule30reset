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
