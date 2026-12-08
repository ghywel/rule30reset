# Agreement sampling, front contacts and forecast error

## What the cloning run estimates

Let S(t) be the probability that the first t masked readings of two independent fair eastern starts agree when both receive the same independent fair driver. Bits beyond the light cone do not affect a reading. Both K135 generators keep enough eastern cells. The cloning code applies the survival test before evolving the halves and passes a chosen survivor's current driver bit to its copies.

Under independent ideal input bits and exactly uniform selection of surviving parents, the product of surviving fractions is an unbiased estimator of S(t), including at finite population size. Conditional on a pre-copy population, each survivor has expected offspring P/(number surviving). Multiplying by the observed surviving fraction cancels this factor. Iterating the weighted empirical-measure identity gives the physical unnormalized law at each time. The raw logarithm has a different expectation by Jensen. The size dependence of the logarithm can reflect its entire distribution, including genealogical correlations and rare large products. A separate bias of the ideal raw *product* does not follow from the population scan. The C++ parent selector uses a 64-bit residue modulo the survivor count; its tiny unevenness also distinguishes the executable from exact uniform sampling. [Algorithm reviewed](../claudeCloud_agree_mc.cpp) · [Feynman–Kac particle estimates](https://people.bordeaux.inria.fr/pierre.delmoral/GA-web.html) · [Lognormal asymptotics and hypotheses](https://arxiv.org/abs/1307.0181)

For a run write C(t) = −log₂(product through t). The second-order estimate of log bias in bits is (ln 2)/2 times Var C(t). For the difference C(b)−C(a), the corresponding endpoint correction uses Var C(b)−Var C(a). K135's script uses Var(C(b)−C(a)), which omits twice the covariance Cov(C(a),C(b)−C(a)). Neither form bounds the higher cumulants. Resampling blindly across generations changes these variances and the distribution of endpoint contacts. To illustrate the scale, the following are bits per tick over the indicated window. The last column gives the share of the final sum of the 16 raw probability estimates supplied by its single largest run.

| Population | Window | Raw mean log loss | K135 subtraction | Endpoint variance subtraction | Loss from ratio of arithmetic means | Largest run |
|---:|---:|---:|---:|---:|---:|---:|
| 16,000 | 1,024–8,192 | .040182 | .000736 | .000848 | .039335 | 96.5% |
| 64,000 | 1,024–8,192 | .039245 | .000436 | .000388 | .038905 | 50.0% |
| 256,000 | 1,024–4,096 | .038759 | .000701 | .000846 | .037494 | 86.0% |

The finite-P raw windows support an approximately level log-loss over the measured ages. A rate near .038 is an extrapolated measurement. The number 319.9 for −log₂ S(8192) and forecast ceilings derived from it have no validated confidence coverage. Both possible second-order corrections and the ratio of arithmetic means are diagnostics on the sixteen runs. [Recalculation](forecast_audit.py) · [Source data](../results/)

## The front contact has an exact interpretation

Let p(t) be the conditional probability that the halves differ at site 1 at tick t, **among pairs that survive the reading at t**. Condition first on the eastern states and on all previous readings. On a site-1 difference, a fresh black driver allows the pair to survive and a fresh white driver kills it. Their probability masses are equal. Therefore the mass lost at the tick equals the mass of surviving site-1 differences:

```text
S(t) − S(t+1) = S(t+1) p(t)
−log₂ S(L) = Σ[t<L] log₂(1+p(t)).
```

The bounds p ≤ log₂(1+p) ≤ p/ln 2 hold on [0,1]. Consequently exponential loss in the lower-asymptotic-rate sense is equivalent to a strictly positive lower limiting time average of this conditional front-contact probability. The two diagnostics concern the same local event. The finite integer balance, twice the incoming count = surviving count + surviving contacts, is checked on an arbitrary finite multiset of starting rows at every layer, with actual driven Rule 30 updates. Uniformly enumerate the finite right cones to obtain the fair identity at any prescribed horizon. [ContactRate.layers_balance](ContactRate.lean)

Count a contact against **all** survivors, including those with a censored first-difference depth. At tick 8,191 the archived table reports 6,952 contacts, 45,848 finite-depth survivors and 202,955 censored-depth survivors. The contact estimate is 6,952/248,803, or 2.794%. The summary script's 15.16% conditions on a resolved depth. The K135 plot omits this terminal mean depth. [Archived depth counts](../results/agree-depth.tsv)

## A sharper test using the shared driver

For a fixed temporal word c, let S_c(L) be the probability of agreement between two independent eastern starts. The physical change of coordinates writes the Shannon excess G(L) as the mean, over c, of the Shannon entropy of the masked output of one uniform eastern start. Applying the collision lower bound within each drive fibre and then Jensen's inequality gives

~~~text
G(L) ≥ E_c[−log₂ S_c(L)] ≥ −log₂ S(L).
~~~

Consequently it suffices, for each sufficiently large L, to find a proportion at least δ of length-L drivers with S_c(L) ≤ 2^(−aL), for some fixed a,δ>0. This gives liminf G(L)/L ≥ aδ and the same lower bound on the lower mean historical single-flip speed. Exceptional drivers may keep S(L) from decaying exponentially. The change of coordinates, the unconditional collision bound and the physical record bound are kernel-checked. The conditional comparison here applies the usual Shannon–collision inequality separately to each finite output distribution. [Physical change of coordinates](DrivenCollision.lean) · [Finite collision and record bounds](DrivenCollisionBits.lean)

Even the last few driver bits improve the collision floor with the existing counts. If the final r bits are black and the preceding bit is white, those black bits impose no further tests. Before that suffix, conditioning the fresh last bit to be white gives agreement probability 2S(L−r)−S(L−r−1). The class has probability 2^(−r−1). If only the last k bits are inspected, the remaining all-black suffix class has probability 2^(−k) and agreement probability S(L−k). Average the negative base-two logarithms of these probabilities with their class weights. At L=27 and k=5 this gives 3.97979185 bits, up from 3.97438426 bits using the unconditional collision probability. The exact Shannon excess is already larger at this finite length. The potential gain for the wall is the weaker requirement on long typical or positive-proportion drivers. [Exact S(22) through S(27)](physical-counts.tsv)

## What the plain run supports

The no-copy control has 6,490 survivors out of 20,000,000,000 at L=384. Under ideal independent fair trials the count has the binomial law. At S(384)=0.000000334 the exact lower-tail probability of observing at most 6,490 is less than 0.009967. It decreases for all larger probabilities. Inverting this test gives a one-sided 99% upper confidence bound 0.000000334 for S(384), or a lower confidence bound of 21.513648 bits for −log₂ S(384). The replay bounds the binomial sum by positive, outward-rounded decimal arithmetic. The actual code takes a fixed seed for xoshiro256** with SplitMix initialization by OpenMP thread. The confidence statement models this pseudorandom sample as independent, ideal fair bits. The 16-run cloning estimates play no role here. [Plain sampler](../claudeCloud_agree_plain.cpp) · [Counts](../results/plain384.txt) · [Replay](forecast_audit.py)

For a memory of m observed ticks, write e(m) for the minimum fair next-bit error and η(m+1) for its conditional entropy. Since these entropy increments are nonincreasing, for 26 ≤ m < 384 we have

```text
G(384) ≤ G(26) + (m−26)η(27) + (384−m)η(m+1).
```

Use G(384) ≥ −log₂ S(384). The saved exact finite table gives G(26) approximately 4.7968804915 and η(27) approximately .1105775557. The following limits from the direct sample are simultaneous in the listed m because they all use the same single confidence event.

| Paired past ticks m | Conditional entropy greater than | Forecast error greater than |
|---:|---:|---:|
| 50 | .04210 | .00710 |
| 64 | .03910 | .00644 |
| 100 | .03004 | .00456 |
| 128 | .02124 | .00293 |
| 160 | .00847 | .00095 |

## Why the error bounds improve on ordinary binary Fano

Only U = 736647268226616 / 4²⁶ = .163568551642… of the length-26 paired pasts permit both next outcomes. A longer past ending in a forced suffix still has zero conditional error and entropy. Concavity of binary entropy h, applied on the unforced subpopulation, gives η(m+1) ≤ U h(e(m)/U). This sharpens h(e(m)) and also holds for the infinite past. Thus a **hypothetical** limiting excess of .038 bits would imply error at least .0061901, compared with .0040474 from ordinary Fano. This implication holds whether or not the proposed entropy floor is true. [Finite masses](../results/levels26.tsv) · [General entropy/error framework](https://www.eng.tau.ac.il/~meir/articles/16%20Relations%20Between%20Entropy%20and%20Error%20Probability.pdf)

The preceding table also uses the 20 integer histogram bins of K135. For bin j of mass wⱼ, the mean Bayes error of a more informed forecast within that bin cannot exceed the old mean and hence cannot exceed bⱼ=(j+1)/40. Write rⱼ for the new mean within-bin error. Then e=Σwⱼrⱼ, η≤Σwⱼh(rⱼ), 0≤rⱼ≤bⱼ. At fixed e the largest possible right side takes rⱼ=min(λ,bⱼ) with a common λ. Indeed, moving some error from a higher level to a lower uncapped level increases entropy by concavity. Inverting this envelope raises the hypothetical .038-bit floor to an error of at least .0061995. This inversion and all the finite limits are reproduced by the script.

There is an exact alternate quantity for the open infinite-entropy question. Draw a genuine paired past with its physical probability, then draw two next eastern bits independently from its posterior. If p is the posterior black probability, the rival disagreement probability D(m) is E[2p(1−p)]. It lies between e(m) and 2e(m), and decreases with m by conditional variance. Since 2e(m) ≤ η(m+1) ≤ h(e(m)), positive limiting Shannon excess is equivalent to a positive limiting D(m). This posterior experiment weights pasts by their physical mass. Conditioning two fresh halves to agree weights masked pasts quadratically at each fixed driver, which accounts for the different collision question.
