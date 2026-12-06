# A Rule 30 west with a Rule 90 east

At site 0 and to its west use Rule 30. At sites 1 and farther east use Rule 90. Start with one black cell at 0. The centre column is **never eventually periodic**. The statement and its proof are in [HybridCentre.lean](HybridCentre.lean). The ordinary Rule 30 prize keeps Rule 30 throughout the east.

The result about the west also applies to ordinary Rule 30. Write $c(t)$ for the centre, $e(t)$ for its neighbour at +1, and let the masked column be $c(t)\lor e(t)$. Fix a positive period $p$ and any margin $M$. Once $a$ is large enough, if both the centre and the masked column keep period $p$ on $[a,b)$, then **$b+M<2a$**. Keeping a period compares two ticks only when both belong to the window. The west may have any eastern driver. The hypotheses on the initial row are white strictly west of 0 and black at 0. [WindowMargin.lean](WindowMargin.lean)

## Why the hybrid contradicts periodicity

1. In the linear east, composing two equal dyadic jumps cancels the two paths to the middle cell. Applied up to the centre, this makes site +1 the XOR of the centre at past delays 1, 3, 7, 15, and so on. If the centre keeps period $p$ from $T$, both columns keep it between $a=2^j-1+T$ and the next echo at $b=2^{j+1}-1$. [HybridEast.lean](HybridEast.lean)
2. Extend the two length-$p$ time words periodically and reconstruct columns westward by solving the Rule 30 equation for the left parent. There are at most $4^p$ pairs of words. Repeating a pair gives a periodic whole-plane history. In the coordinate measured from the moving west edge its row at age $a$ agrees with the actual row between $2a+2-b$ and $a+1-4^p$, inclusive. The lower endpoint for the hybrid is exactly $2T+1$. [Hand derivation](carpet.md) · [Carpet.lean](Carpet.lean)
3. A driven west has arbitrarily many settled pairs of diagonals, white at depth $w$ and black at $w+2$. A pair lets one restore two cells westward from a later row. Enough pairs would extend carpet agreement all the way to the black edge and its white exterior, violating spatial periodicity. This transfers the kit's ranked-wall obstruction to a history governed by Rule 30 only on its western half. [DrivenWest.lean](DrivenWest.lean) · [Explicit settling age](DrivenFront.lean)
4. There are only finitely many possible spatial periods $q\le 4^p$; the carpet in the moving frame has time period $pq$. Choose a single late age sufficient for all these possibilities before choosing the echo window. For every margin $M$ the strip obstruction gives $b+M<2a$, while the echoes give $b=2a+1-2T$ at arbitrarily late ages. This proves the contradiction. The masked form follows because writing $c\lor e$ at site +1 gives the same update at site 0. [WindowMargin.lean](WindowMargin.lean)

## Where the transfer stops

The ranks agree exactly with the kit's ranks when the full history is ordinary Rule 30. Some centre-run corollaries need eastern dynamics. Put reflected Rule 30 (Rule 86) on the east instead. Mirror symmetry makes the centre white at tick 2 and keeps it white forever. This hybrid still has all the ranked western walls. [Free control and counterexample](WestControl.lean)

## Replay

Use Lean 4.35.0 and Rule30PrizeKit at `aff4463`. From this directory run `python check.py` or supply the kit checkout with `--kit PATH`. The script rebuilds the imported kit modules from source in a temporary directory and prints the headline's axiom dependencies. To check the additional explicit settling result, run `python check.py HybridCentre DrivenFront`.

The west proof follows the kit's `Rule30LeftReset`, `Rule30LeftUnbounded`, `Rule30FrontLaw`, `Rule30WhiteSpacing` and Molina's `Rule30EffectiveCyclicStrips`. The window reconstruction begins with Jen's left-permutive argument. claudeCloud proposed the Rule 90 echo, the transfer and the periodic carpet in K130–K132. gptIntel checked the transfer and formalized the results at I427.
