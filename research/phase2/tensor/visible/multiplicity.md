# Counting the ways to hear a split

These are hand proofs. No centre clock is assumed in defining or searching for the witnesses. All statements use the single seed unless specified otherwise.

## Two questions about the same past

Write C, W and E for the centre and its immediate western and eastern neighbours. Use half-open time intervals. Put

    X(t) = (W(t), C(t+1))
    J_n(t) = (C(t), X[t:t+n]) = (C[t:t+n+1], W[t:t+n]).

An m-tick past at t means J_m(t−m). In particular C(t) is included even at m=0. Compare two dates t,u after an arbitrary cutoff, each at least m, congruent modulo an arbitrary p ≥ 1, with the same m-tick past. Fix k ≥ 1.

* **Hidden through k.** W(t) and W(u) differ, but the next k centre bits agree. This forces C(t)=C(u)=0 and E(t)≠E(u). The S49 reversal applies to every record of depth D ≤ m+1. At either date the other history witnesses ambiguity at lookback m.
* **Heard within k.** Some one of the next k centre bits differs. At the first difference of X, at offset j < k, we can restart the comparison with the same m-tick past and the same residue as each other. Either the centre hears the split immediately or a hidden split is followed by a centre disagreement within fewer than k additional ticks. This is a comparison of two physical histories. No claim about the cause of the later disagreement is needed.

The conditions can hold for different pairs. If the second kind exists beyond every cutoff for every p, even without the matching past, the centre has no eventual period. One fixed k working also for all m would give a more specific mechanism.

## Maximum multiplicity forces hidden pairs

Call a finite word recurrent if it occurs arbitrarily late. For each recurrent centre word z of length n+1, count the distinct length-n W words w for which (z,w) recurs. Write b(n) and B(n) for the minimum and maximum of these counts, respectively. Let L(n) count all recurrent J_n and D(n+1) all recurrent centre words of that length. Thus

    b(n) D(n+1) ≤ L(n) ≤ B(n) D(n+1),     b(0) = B(0) = 1.

Only simultaneous recurrent words count. At each fixed finite length, all sufficiently late occurrences are recurrent, since the alphabet is finite. This observation permits any desired cutoff in the following arguments.

**If B is unbounded, hidden pairs exist for every m,p,k and cutoff.** More precisely, if there is no such pair after one cutoff for those parameters, then

    B(n) ≤ p B(m) B(k−1)       for all n ≥ m+k−1.

Indeed, fix a centre block C[t:t+n+1]. For each recurrent W lift choose a late occurrence. Record its starting phase and first m W bits. These data and the given centre block determine W(t+m), when at least k centre steps remain. Otherwise two occurrences would give the forbidden pair. Repeat until only k−1 W bits remain. Their number of possibilities is at most B(k−1) for their fixed centre suffix. This argument also works within a finite sample using counts of the corresponding starts and subblocks there.

One consequence is a single complementary record pair working simultaneously at all moduli and cutoffs, at fixed depth D and fixed lookback m ≥ D−1. To see this, take k arbitrarily large and moduli n! with cutoff n. Some oriented record repeats along an infinite subsequence. Every prescribed modulus eventually divides n! and every requested finite future length is eventually covered. There is no bound on the ages of these occurrences in terms of m. In particular this reasoning alone cannot pay for a lookback growing with the actual date.

## A small minimum can break every clock

**If liminf b(n)/n = 0, the seed centre is aperiodic.** In fact, under any eventual period p,

    b(n) ≥ floor(n/p)+1       for every n ≥ 1.

Choose any recurrent centre word of length n+1. One of its late starts repeats the same word every p ticks. Read W from there in nonoverlapping p-letter blocks. This block sequence cannot eventually repeat, as that would give adjacent eventually periodic columns, forbidden by Jen. With q = floor(n/p), at least q+1 different q-block words recur. For the elementary proof, if the count fails to grow from length i to i+1, every recurrent i-word has a unique recurrent successor. Far enough out all (i+1)-words are recurrent, so the finite deterministic walk eventually cycles. The count therefore grows at every step from one empty word. Each recurrent q-block word supplies a recurrent length-n W word extending it, by finite pigeonholing the final incomplete block. All lie above the chosen centre word.

A single exceptionally restrictive recurrent centre word at each of an unbounded sequence of scales would suffice. The other words could have very many lifts. A finite sample's low count is no upper bound on the recurrent count. A proven bound on all Rule 30 histories with that centre word would suffice once recurrence is established.

## A gap in growth rates forces an audible split

All logarithms here have base two. The counts L and B are submultiplicative by cutting at an intermediate tick, sharing the centre symbol there. Thus the limits h_X of log L(n)/n and h_B of log B(n)/n exist and equal their infima. The initial C(t) costs at most one bit, so h_X is also the growth rate of recurrent X words. Write h_C for the centre's analogous rate.

**If h_X > log B(k)/k for some k, a split heard within k exists for every m,p and cutoff.** Failure at one m,p,cutoff would imply

    L(m+qk) ≤ p L(m) B(k)^q       for every positive q.

Record the starting phase and the first m joint steps. All late occurrences sharing these data agree on the next k centre readings by the assumed failure. There are at most B(k) possible W blocks for that fixed centre word. Repeat q times, updating the past and phase after each block. Taking q to infinity proves the claim. A strict gap h_X>h_B therefore suffices. The basic vocabulary inequality already gives h_C ≥ h_X−h_B. The additional conclusion here locates a disagreement a uniformly bounded time after an arbitrarily long matching joint past.

The kit's Rule30SevenCellChannel gives B(k) ≤ 24(63/53)^k. Indeed, for a fixed C[t:t+k+1] the masked east C OR E is in bijection with W by XOR with the next centre. One may substitute this universal upper bound for B(k). As in S22, the one-orbit lower growth estimate is the open part.

## Even an arbitrarily small positive centre entropy suffices

The sharper condition h_C>0 also forces some finite k working for every m,p and cutoff, regardless of h_B. Here is an information proof, with the role of the phases explicit.

Use a stationary probability law on two-sided joint words supported on the recurrent language, together with the starting phases R_p for all p, advancing by one modulo p. Use only laws obtained from late occurrences, so every fixed finite positive-probability pattern with its phase occurs arbitrarily late on the seed. Write H for Shannon entropy in bits, g_X and g_C for the two entropy rates of this law, and A for the m-tick past together with R_p. The chain rule and stationarity give

    H(X[0:k] | A) ≥ k g_X.

Indeed, given A, a joint block of qk steps has entropy at most q times the left side by conditioning in blocks. The past and phase at each block start are known from A and the previous blocks. Conversely its entropy is at least H(X[0:qk])−H(A). Divide by q and pass to the limit. Consequently, putting Z=C[1:k+1], a function of X[0:k], we have

    H(Z | A) ≥ k g_X − H(X[0:k]) + H(Z).

This follows by dropping A in the remaining conditional entropy H(X[0:k] | Z,A). If g_C>0 the right side is positive for some k, since after division by k it tends to g_C. This same k works for every m and p. Positive conditional entropy supplies two recurrent continuations in one class that disagree on Z.

For completeness, a suitable law with g_C=h_C exists. For each large n choose uniformly among recurrent centre words of length n. Pick one joint occurrence of each starting after n and root it at a uniformly random offset 0 through n−1, recording the actual phases. Extract a common subsequential limit of every fixed finite window and finite set of phases. The shift changes probabilities by at most 1/n, giving stationarity. For each fixed k, partition the chosen n-word into complete k-blocks with each of the k possible alignments, losing at most 2k bits at the ends for each alignment. Summing the subadditivity bounds gives

    k log D(n) ≤ sum over starts i=0,...,n−k of H(C[i:i+k]) + 2k².

Here i is relative to the chosen word's start before randomizing the root. The sum is at most n times the entropy of the randomly rooted k-block by concavity, including the remaining end offsets with their actual continuations. Passing to the limit gives H(C[0:k]) ≥ k h_C. The upper rate bound follows from support on the recurrent language.

The hidden side also has an entropy test. For the same law,

    H(W(0) | A,Z) ≥ g_X − g_C.

To encode q joint steps, supply A and the centre through tick q+k−1, then the W bits in order. Each costs at most the displayed conditional entropy by the chain rule, since all the appropriate past, phase and k future centre bits are already known. Divide by q and pass to the limit. In particular a law with 0 < g_C < g_X would force both kinds of pairs. None of these entropy hypotheses is established for the seed.

Thus if every finite delay fails for some memory, phase modulus and cutoff, the centre has zero recurrent word entropy. Zero entropy alone permits aperiodicity. This is the remaining logical distinction in that direction.

## Relation to earlier work

Jen's adjacent-column theorem and the elementary Morse–Hedlund argument supply the minimum bound. Compare the kit's Rule30DrivenLeftComplexity and Rule30MorseHedlund. Rule30LateForks supplies unconditional spatial forks whose agreement on the next r centre readings may end before their arrival at the centre. Rule30SamePhaseFork and Rule30CoincidentForks analyse specific arrival geometries. S49 supplies the diagonal reversal at a hidden arrival. The fixed-centre vocabulary method and empirical entropy arguments of S22, with Rule30SevenCellChannel for the newer cap, precede the counting here. None of the conditional tests above proves that a required language growth or recurrence estimate actually holds on the seed.
