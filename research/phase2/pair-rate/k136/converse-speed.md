# A westward speed ceiling sharpens S44's logarithmic converse

Write $R_t$ for the furthest distance west ever reached by time $t$ when the bit at zero is flipped on a two-sided fair row. Set $a_t=\mathbb E R_t$, $v=\liminf a_t/t$, and let $G(L)$ be the entropy in bits of the adjacent pair through tick $L$, less the $L+2$ western bits. Suppose $c>0$ satisfies $\Pr(R_t>Ct)\to0$ for each $C>c$. Then

\[
\liminf_{L\to\infty}\frac{G(L)}{\ln L}\ge\frac{v}{c}.
\]

**Proof.** Put $T_j=\inf\{t:R_t\ge j\}$. The record gains at most one site at each tick. On the single-origin-flip experiment the events $T_j=t$ are disjoint as $j$ varies and their probabilities sum to $a_t-a_{t-1}$. In the forecast experiment every single such probability, translated separately, is a lower bound on $\eta_t=G(t)-G(t-1)$. [S44 first-arrival lemma](../intel/first-hit-lower.md)

Fix $C>c$ and write $q_t=\Pr(R_t>Ct)$. All gains outside the first $\lfloor Ct\rfloor$ sites have total probability at most $q_t$. Therefore $Ct\,\eta_t\ge a_t-a_{t-1}-q_t$, including ticks with $Ct<1$. Summing gives

\[
C G(L)\ge \frac{a_L}{L}+\sum_{t=1}^{L-1}\frac{a_t}{t(t+1)}
             -\sum_{t=1}^{L}\frac{q_t}{t}.
\]

For every $\epsilon>0$, $a_t\ge (v-\epsilon)t$ eventually. The last sum divided by $\ln L$ tends to zero because $q_t\to0$. Divide the inequality by $\ln L$, take the lower limit, then let $\epsilon\downarrow0$ and $C\downarrow c$. No independence of gains at different ticks enters this argument.

**Two applications.** K136's pathwise bound by the number of white healing reads and their fair binomial law give $c=1/2$. Thus the factor $2v$ is valid using the healing frontier alone. The existing K83.B width-eight certificate gives $c=1142503/4194304$ almost surely for the historical record of a finite flip. It applies even with a prescribed east and a common fair west. A single flip on the ordinary fair row has these hypotheses after conditioning on its initial east. The scalar verifier reproduced this exact rational on all 65,536 pair states with four exterior actions each. The resulting coefficient is

\[
\frac{4194304}{1142503}v = 3.6711535987\ldots\,v.
\]

The compact 16-state width-two table already gives $5v/2$. This is a hand consequence of S44 and the previously checked finite certificate. The existence of positive lower mean speed, positive limiting entropy excess, and aperiodicity on the singleton all remain open. [Physical record and certificates](../../../rule4/k83b/lower.md) · [Independent certificate read](../../../rule4/k83b/claudeM5-k83b-read.md)
