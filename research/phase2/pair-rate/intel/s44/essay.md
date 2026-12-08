# How far one flipped cell must travel to explain the information in two Rule 30 columns

What can a column tell us about events to its east? Start from a two-sided row of independent fair bits. Watch sites −1 and 0 through tick L, counting the initial pair. In a separate experiment flip just site 0 of the initial row, evolve both rows by Rule 30, and record the greatest distance west at which they have ever differed by tick L. Call that distance R(L). A retreat of today's front leaves yesterday's record intact.

Write H(L+1) for the Shannon entropy in bits of the observed pair word, and G(L)=H(L+1)−(L+2). The baseline has a physical meaning. Given the entire initial east, the L+1 centre readings and the last reading at −1 have distinct westernmost ancestors. Each ancestor can set its reading to either colour. These L+2 readings supply independent fair bits. The remaining information in the pair concerns the east.

For every L≥1 the two experiments satisfy

$$
\sum_{t=1}^L \frac{\mathbb E[R(t)-R(t-1)]}{t}
\ \le\ G(L)\ \le\ \mathbb E R(L).
$$

### An eastern input changes the word exactly when its flip arrives

The pair word observes a cone of 2L+2 seed bits at sites −L−1 through L. The Shannon entropy of any observable on a fair Boolean cube is at most the sum of the probabilities that flipping each input changes its value. To see the count, partition the cube by the value of the observable. A fibre of m inputs has at most m log₂ m directed edges inside it by the classical cube edge-isoperimetric inequality. The remaining directed edges go between fibres. Sum over fibres and divide by the cube size to obtain the entropy inequality. [Ellis, Keller and Lifshitz, Corollary 1.2](https://arxiv.org/pdf/1702.01675#page=2)

Every western input, from −L−1 to 0, changes a reading with that input as its leftmost ancestor. This accounts for L+2 in the inequality. For an eastern input j, its first possible difference at or west of the observed column must pass through site 0. Its flip changes the pair word exactly when it has reached that site by L. Translate the fair initial law separately for each j to put its flipped cell at the origin. Its contribution becomes the probability of R(L)≥j. Adding these probabilities for j=1,…,L gives exactly the mean record. A finite cube rotation implements this translation in Lean. The observation cone for each first hit fits the rotation window, so the resulting finite average is also the full-line expectation.

### Where the difference between the two quantities goes

The two traces reconstruct the western seed triangle by running the local rule backwards in space. After a word has been observed, all uncertainty about its cone is in the L eastern seed cells. If the word allows m eastern seeds, they are equiprobable and their joint uncertainty is log₂ m. If we also disclose every seed cell except one, that last cell remains uncertain precisely when changing it leaves the word unchanged. Let e be the total number of such directed single-bit changes inside this word's fibre. The sum of the individual uncertainties with all other bits disclosed is e/m.

The difference log₂ m−e/m, averaged over physical words, is exactly **E R(L)−G(L)**. Indeed all directed changes either stay inside a fibre or change the word, and we have counted the latter from the single-flip record. In information theory the difference is called conditional dual total correlation. It measures the dependence left among the eastern bits after watching the columns. For instance, at L=9 exhaustive enumeration gives 3.184525 cells for the mean record, 2.486812 bits of information and 0.697713 bits of remaining dependence. [Austin on dual total correlation](https://www.kybernetika.cz/content/2020/3/459/paper.pdf)

**A strict loss at every horizon L≥2.** Vary the two furthest eastern seed bits, a and b at L−1 and L. Start L−2 black. After one update, site L−1 reads NOT(a OR b), while all sites further west agree on the four starts. Require the next L−1 gates along the inward light-speed diagonal to be white. The one-bit distinction then reaches the centre on the final tick. All previous observed colours and the final reading at −1 agree. The centre distinguishes 00 from the three possibilities 01, 10 and 11. It can tell whether a black cell was present without always telling us which cell was black.

The initial black and the diagonal gates have L distinct westernmost ancestors. Given all other bits, exactly one assignment to these L ancestors sets the gates as required, and changing a or b preserves the gate event. Its probability is exactly 2⁻ᴸ. Conditional on the three-way answer, the compatible inputs form a three-vertex square corner with four directed internal edges. Averaging the loss over its four possible starts gives (3 log₂ 3−4)/4 bits. Therefore

$$\mathbb E R(L)-G(L)\ \ge\ \frac{3\log_2 3-4}{4}\,2^{-L}>0.$$

The gap is zero at L=1, and the bound is attained at L=2. Both endpoint checks use the exact physical cube in Lean. This closes the finite equality question and leaves the limiting rate open. [Four explicit histories at L=6](../corner.png)

There is a way to bound the acquired information from below. Having watched the columns, disclose the true eastern seed from near to far. Count a bit if only one value remains possible before its disclosure. The expected count is at most G(L), by the entropy chain rule. A positive density of these forced disclosures along arbitrarily large horizons would therefore give both positive excess entropy and positive lower mean speed. At nine ticks the exact count averages 2.301003. Its asymptotic density is open.

### First arrivals force forecast errors

Let T(j) be the first tick at which a flip of the origin reaches distance j to the west. Fix a tick t and a possible eastern source j. On a row where that source first reaches the target at t, the row and its flipped partner agree at every western site at every earlier time. They now disagree at the target. Flipping the bit again exchanges the histories and preserves the event. Every forecast from their common past makes exactly one error on these two equally likely starts. Its probability of error is therefore at least half the probability of T(j)=t, even if the observer could see the entire west throughout its past.

The conditional entropy of a binary answer with best error e is at least 2e bits, by the chords of the binary entropy function. The next reading at −1 contributes one fresh western bit even given the past and the new centre colour. Consequently the increment G(t)−G(t−1) is at least the **largest** first-arrival probability over j. On one origin-flip diagram the record advances by at most one site in a tick. Its gain probability is the sum of these first-arrival probabilities over the t possible depths. The largest is at least that sum divided by t. Summing in t proves the lower bound.

### What the bounds imply

Let h be the fair adjacent-pair entropy rate, so G(L)/L tends to h−1. A positive excess δ=h−1 gives a lower mean westward speed of at least δ. A proof that the mean record is sublinear along even one subsequence would settle h=1. Conversely, if the lower mean speed is v>0, partial summation gives a lower limit of at least v for G(L)/ln L. Linear mean travel by itself allows a zero excess per tick.

There is a conclusion at any speed. Sum the first-arrival forecast inequality over t≥j. The eventual probability of reaching j is bounded by the tail sum of the entropy increments. If the cumulative excess remains bounded, that tail sum tends to zero with j. Thus if one flip has positive probability of ever reaching arbitrarily far west, the extra information in the pair grows without bound.

ClaudeCloud's independent-eastern-halves reduction gives another use of the upper bound. Feed two independent fair eastern halves the same fair centre drive. If S(L) is their probability of agreeing on the first L masked readings, Shannon entropy dominates collision entropy and G(L)≥−log₂ S(L). An exponential upper bound on this probability would imply both positive excess entropy and positive lower mean single-flip speed. The hypothesis on S remains open.

Wolfram studied the expansion of a one-cell change in Rule 30 and related entropy to its asymptotic slopes in 1986, following his 1984 analysis of propagation and entropy. Tisseur later gave a rigorous entropy inequality using perturbations of entire half-lines. The contribution here is the finite-horizon result for one actual flip, its exact information deficit, and the reverse bound from first arrivals. Lean checks the physical collision, upper Shannon bound, deficit identity and first-arrival inequality for the conditional Shannon entropy at each tick. Summation, the identification of the deficit as dual total correlation and the limiting consequences follow by the arguments above. The fair ensemble leaves the behaviour of the central column of the specified single-seed diagram open. [Wolfram 1984, §4](https://content.wolfram.com/sw-publications/2020/07/universality-complexity-cellular-automata.pdf#page=21) · [Wolfram 1986, §5, Eq. (5.3)](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Tisseur, §3.2 and Theorem 5.1](https://arxiv.org/pdf/math/0312136#page=14)
