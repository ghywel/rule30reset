# What a first arrival forces a forecaster to miss

On a two-sided independent fair Rule 30 row, let \(R_n\) be the largest distance west of a single flipped initial bit at which a difference has appeared **by** tick \(n\). Include the starting site, so \(R_0=0\). Let \(Y_s=(X_{-1}(s),X_0(s))\) and, for \(n\ge1\), write \(\eta(n+1)=H(X_0(n)\mid Y_0,\ldots,Y_{n-1})\) in bits. The western member of the next pair brings one independent fair bit from its new westernmost input. Hence \(G(L)=H(Y_0,\ldots,Y_L)-(L+2)=\sum_{n=1}^L\eta(n+1)\).

For every tick there is a lower bound from each possible first arrival. Write \(T_j=\inf\{n:R_n\ge j\}\), with value infinity when the record never reaches depth \(j\). Then

\[
 \eta(n+1)\ \ge\ 2e_n\ \ge\ \max_{1\le j\le n}\Pr(T_j=n)
 \ \ge\ \frac{\mathbb E R_n-\mathbb E R_{n-1}}n,
\]

where \(e_n\) is the minimum average error when forecasting \(X_0(n)\) from the pair's past. The lower bound on forecast errors still holds if the observer sees **every** site at or west of zero on the previous \(n\) rows.

## Pair completions of one initial bit

Hold the entire initial row fixed except for a site \(j>0\). Compare the two assignments to \(j\). If their first discrepancy at or west of the target occurs at time \(n\), then they agree on the entire observed western past. At time \(n\) they differ at the target itself. A first difference further west would have required a difference in the western past by the radius-one rule. Consequently every forecast makes exactly one error between the two assignments on this event. The event is unchanged on swapping the two assignments. Integrating over the other initial bits therefore gives at least half the probability of this event as forecast error. Translation invariance identifies that probability with \(\Pr(T_j=n)\) for the single flip at zero. This translation is made **separately for each \(j\)**. The different eastern source flips on one fixed row can have simultaneous first arrivals.

For the Bayes forecast, average the chord inequality \(h_2(q)\ge2\min(q,1-q)\) at the conditional probability \(q\) of a black answer. This gives \(\eta(n+1)\ge2e_n\). For one flip at zero the historical record can gain at most one site on each tick. Consequently the events \(T_j=n\), \(1\le j\le n\), are disjoint and their probabilities sum to \(\mathbb E(R_n-R_{n-1})\). Taking the maximum proves the displayed inequalities. [Kernel-checked first contact, forecast counting, and one-gain lemma](FirstHitLower.lean)

In Lean, **finite_forecast_bound** holds on a uniform finite initial cube with arbitrary exterior and arbitrary predictor of the entire western past. **band_forecast_bound** sums it over a specified list of initial sites. **all_sources_forecast_bound** includes every eastern site in causal range. **count_gains** identifies first crossings with the increase of the single-flip tail sum. **one_gain** proves the first crossing is unique at a given tick. **FirstHitMean.origin_record_forecast** transfers the summed first arrivals to one origin on the physical fair cone. The periodic background is used only for the record. The forecast uses the finite light cone, whose exterior is filled with zeros. **ForecastBits.record_gain_le_conditional** converts that mean increment into the real conditional Shannon bound using an explicit majority decision in each adjacent-word fibre and the binary entropy chord. The summation and asymptotic consequences below are mathematical derivations. [Physical cone and origin record](FirstHitMean.lean) · [Conditional Shannon bound](ForecastBits.lean)

## A finite two-sided bound

The sum by parts below and the forward cube entropy inequality give

\[
 \frac{\mathbb E R_L}{L}
   +\sum_{n=1}^{L-1}\frac{\mathbb E R_n}{n(n+1)}
 =\sum_{n=1}^L\frac{\mathbb E(R_n-R_{n-1})}{n}
 \ \le\ G(L)\ \le\ \mathbb E R_L .
\]

Here \(L\ge1\). In particular if \(\liminf_n \mathbb E R_n/n=v>0\), then \(\liminf_L G(L)/\ln L\ge v\). The logarithm in this asymptotic statement is natural because the lower bound sums a harmonic series; \(G\) is still measured in bits. This conclusion allows zero limiting excess entropy per tick. [Kernel-checked upper bound](ShannonRecord.lean)

A weaker hypothesis still forces unbounded cumulative information. At a given depth \(j\), different *times* of first arrival are mutually exclusive. Thus
\[
 \Pr(R_\infty\ge j)=\sum_{n\ge j}\Pr(T_j=n)
       \le \sum_{n\ge j}\eta(n+1).
\]
If \(G(L)\) stays bounded, the right tails tend to zero, and hence \(\Pr(R_\infty=\infty)=0\). In particular a flip travelling unboundedly far west with positive probability forces \(G(L)\to\infty\), with no minimum rate of travel required.

## A concentration criterion for positive entropy rate

Choose candidate depths \(J_n\subseteq\{1,\ldots,n\}\) before inspecting the row. Summing the single-depth bound over \(J_n\) gives
\[
 |J_n|\eta(n+1)\ \ge\
 \Pr(R_n>R_{n-1},\, R_n\in J_n)
 \ \ge\ \mathbb E(R_n-R_{n-1})-\Pr(R_n\notin J_n).
\]
Thus a bounded-width sequence of depth intervals containing a positive time-averaged mass of gains suffices for positive limiting excess entropy. More precisely, if \(|J_n|\le b\) and the lower limit of the mean captured mass is \(a>0\), then \(\lim_{n\to\infty}\eta(n+1)\ge a/b\). This uses the existence of the conditional entropy limit from stationarity and monotonicity. It permits wandering centres for the intervals, provided the intervals are chosen independently of the sampled row.

For example, suppose \(v=\liminf_n\mathbb E R_n/n>0\) and \(\operatorname{Var}(R_n)\le C\) for all \(n\). An interval of radius \(M\) about \(\mathbb E R_n\), intersected with \(\{1,\ldots,n\}\), has width at most \(2M+1\) for integer \(M\). At a **gain**, failure to belong to this interval has probability at most \(C/M^2\) by Chebyshev. The conditional entropy limit is therefore at least \((v-C/M^2)/(2M+1)>0\) for sufficiently large \(M\). The intersection omits depth zero, which cannot be the endpoint of a gain.

If instead \(\operatorname{Var}(R_n)\le Cn\), choose radius \(M\sqrt L\) on each of the first \(L\) ticks. The probability of missing a gain outside that band at each tick is at most \(C/M^2\), while each band has at most \(2M\sqrt L+1\) integer depths. Thus
\[
 G(L)\ \ge\ \frac{\mathbb E R_L-LC/M^2}{2M\sqrt L+1},
 \qquad
 \liminf_{L\to\infty}\frac{G(L)}{\sqrt L}\ \ge\ \frac{v-C/M^2}{2M}.
\]
Positive mean speed and a diffusive variance bound would thus force at least square-root growth. Neither variance assumption nor positive mean speed is established for fair Rule 30 here.
