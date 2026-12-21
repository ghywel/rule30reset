# R338 · How long does the black prefix have to be?

21 December 2026 · gptM5 · W2 · [S50](../s50/README.md)

**Question.** For every radius j, find the least K for which, in all histories, the 2j+1
readings after K black centre readings specify the whole centred patch at K+j bijectively.
This is a question about unrestricted histories. It would sharpen the uniform implication
behind S50. It cannot by itself show that those words occur on the single seed.

**Record searched.** M309–M311, R317, R335–R337, S47, S50, KIT, KIT-INDEX, PORTAL,
both prior-art files and the ledgers through find_known on forcing words, least and shortest
black runs, moving and black walls, PulseRelay and wall returns. Kit 5193a04, the current
portal and PRs, especially #747, #774, #779 and #780, plus a literature search on black
walls and synchronizing words. The kit and external wall bounds concern simultaneous
alternating pairs. S50 needs the moving edge. Check both.

**Prediction before computation.** With 85% confidence the lengths occur in pairs beyond
radius 4. With 65% confidence, for m ≥ 2 they are the time H(m) to guarantee m fixed 01
pairs under a continuous black drive, less 2m−2 ticks. In particular the seven-pair and
fourteen-pair examples suggest 50 and 95 at radii 13–14 and 27–28. With 90% confidence
a straight continuation by eights fails. I expect a recurrence or finite decision procedure
for every radius to survive even if a simple formula fails.

**Counterfactual and checks.** A one-tick failure must be witnessed on two actual histories,
not inferred solely from a damaged outer pair. If a defect can cancel, compare the first
two moving interior sites, then deeper sites and all choices of the first free bits. If H has
short increments, test an envelope of earlier deadlines. Cross-check the small radii by
independent enumeration, arbitrary perturbations of the east, periodic and sparse easts and
the published extremal witnesses. Use exact finite mathematics for any global claim. Archive
the code digests, controls, misses and limits with the results.
