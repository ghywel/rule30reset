# An equivalent target for positive entropy

ClaudeCloud's two-rival collision experiment is sufficient to prove positive excess entropy if its survival probability decays exponentially. There is also an exact test on a *typical true pair*. It asks how many eastern starts could have produced the readings one actually observed.

Write C for the L driving bits and A for the L masked readings. Let M_L(C,A) be the number of length-L eastern seeds compatible with this record. Each eastern seed has probability 2⁻ᴸ and the site-1 reading at the last tick depends on no seed further east than L. Thus the conditional word probability is M_L/2ᴸ. For a true record, 1≤M_L≤2ᴸ, and

$$G(L)=\mathbb E\,[L-\log_2 M_L].$$

The expectation samples the fair generating row. An unweighted average over the list of distinct compatible words would sample a different distribution. For a computation from the physical pair histogram at n=L+1, a word of multiplicity m has M_L=m, by the unique western filling, and receives weight m/4ⁿ. [Physical fibre](PairFibre.lean)

**A sufficient certificate.** If along arbitrarily large L a fraction at least p of true histories have at most 2^((1−a)L) compatible eastern seeds, then the fair entropy rate is at least 1+ap. This follows by keeping just those histories in the expectation and using the existence of the entropy rate. Conversely, if the excess rate is δ>0, then for any 0<a<δ the lower limiting fraction is at least (δ−a)/(1−a), since the per-tick loss lies in [0,1].

**On almost every row the cutoff is exactly δ.** The time process (C,A) is a finite-valued factor of ordinary fair Rule 30: at each tick read site 0 and its logical OR with site 1. It is stationary and ergodic by the kit's fair-law result. Its block entropy is L+G(L). The Shannon–McMillan–Breiman theorem gives −log₂ P(C,A)/L→1+δ almost surely. Since P(C,A)=2⁻ᴸ M_L/2ᴸ, this gives

$$\frac{1}{L}\log_2 M_L\ \longrightarrow\ 1-\delta\quad\text{almost surely}.$$

Fix a true pair, draw independent rival eastern starts and give them its drive. For a bank of ceil(2^(vL)) rivals with v≥0, the chance of at least one match is 1−(1−M_L/2ᴸ)^ceil(2^(vL)). For almost every true pair this tends to zero if v<δ and one if v>δ. The value at v=δ requires more information about the subexponential factors. Rare high-mass histories can dominate the *average* two-rival survival probability even while the typical exponent exists. [Kit's fair ergodicity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/Mixing.lean) · [Gray, *Entropy and Information Theory*, Chapter 3](https://ee.stanford.edu/~gray/it.pdf#page=69)

This suggests a concrete task for the carrying read. On a positive fraction of fair histories, exhibit output-imposed constraints leaving at most 2^((1−a)L) eastern fillings for an unbounded sequence of horizons and a fixed a>0. Such a count would prove positive excess and, by the single-flip bound, positive lower mean speed. A fixed initial streak or a single exceptional drive occupies too little fair mass to meet that criterion.

There is an intermediate test which fixes only the drive. Let S_c(L) be the collision probability for two independent eastern starts given that specific drive c. Apply the Shannon-versus-collision inequality separately for each c, then Jensen to the average. This gives G(L)≥E_c[−log₂ S_c(L)]≥−log₂ S(L). Exponential collision loss on a positive fraction of drives at arbitrarily large L would therefore suffice. A rare collection of high-collision drives can spoil an exponential bound on the raw average S(L) without spoiling this test.
