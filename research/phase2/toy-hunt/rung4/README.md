# A Rule 30 west with a Rule 90 east

**Current result (R153, 6 December).** Every eastern column, including the interface, is aperiodic for every nonzero finite seed of the Rule 30/90 hybrid. A leftmost black cell and an eventually periodic eastern tail suffice. For an arbitrary driven west, the joint-window bound now has logarithmic deficit with coefficient 3. Every finite eastern prefix also has an exceptional completion with an eventually-white centre. The checked extensions and the release decision are in the [S43 research and release review](strengthening/release-read.md).

## The packet-a argument


At site 0 and to its west use Rule 30. At sites 1 and farther east use Rule 90. Start with one black cell at 0. The centre column is **never eventually periodic**. The statement and its proof are in [HybridCentre.lean](HybridCentre.lean). The ordinary Rule 30 prize keeps Rule 30 throughout the east.

The result about the west also applies to ordinary Rule 30. Write $c(t)$ for the centre, $e(t)$ for its neighbour at +1, and let the masked column be $c(t)\lor e(t)$. Fix a positive period $p$ and any margin $M$. Once $a$ is large enough, if both the centre and the masked column keep period $p$ on $[a,b)$, then **$b+M<2a$**. Keeping a period compares two ticks only when both belong to the window. The west may have any eastern driver. The hypotheses on the initial row are white strictly west of 0 and black at 0. [WindowMargin.lean](WindowMargin.lean)

## Why the hybrid contradicts periodicity

1. In the linear east, composing two equal dyadic jumps cancels the two paths to the middle cell. Applied up to the centre, this makes site +1 the XOR of the centre at past delays 1, 3, 7, 15, and so on. If the centre keeps period $p$ from $T$, both columns keep it between $a=2^j-1+T$ and the next echo at $b=2^{j+1}-1$. [HybridEast.lean](HybridEast.lean)
2. Extend the two length-$p$ time words periodically and reconstruct columns westward by solving the Rule 30 equation for the left parent. There are at most $4^p$ pairs of words. Repeating a pair gives a periodic whole-plane history. In the coordinate measured from the moving west edge its row at age $a$ agrees with the actual row between $2a+2-b$ and $a+1-4^p$, inclusive. The lower endpoint for the hybrid is exactly $2T+1$. [Hand derivation](carpet.md) · [Carpet.lean](Carpet.lean)
3. A driven west has arbitrarily many settled pairs of diagonals, white at depth $w$ and black at $w+2$. A pair lets one restore two cells westward from a later row. Enough pairs would extend carpet agreement all the way to the black edge and its white exterior, violating spatial periodicity. This transfers the kit's ranked-wall obstruction to a history governed by Rule 30 only on its western half. [DrivenWest.lean](DrivenWest.lean) · [Explicit settling age](DrivenFront.lean)
4. There are only finitely many possible spatial periods $q\le 4^p$; the carpet in the moving frame has time period $pq$. Choose a single late age sufficient for all these possibilities before choosing the echo window. For every margin $M$ the strip obstruction gives $b+M<2a$, while the echoes give $b=2a+1-2T$ at arbitrarily late ages. This proves the contradiction. The masked form follows because writing $c\lor e$ at site +1 gives the same update at site 0. [WindowMargin.lean](WindowMargin.lean)

## A quantitative statement for the ordinary seed

Let $L(a)=\lfloor\log_2(\lfloor\log_2 a\rfloor)\rfloor$, $Q=4^p$, and $C(p)=pQ+\lfloor(Q+3)/2\rfloor+3$. For $a\ge2$ with $L(a)\ge C(p)$, a joint period of the centre and its masked neighbour on $[a,b)$ requires
\[
b+2\big(L(a)-C(p)\big)<2a.
\]
The same constants work for every eastern driver. The dependence on $p$ is large. Even at $p=1$, the logarithmic statement starts at $L(a)=10$. The bound controls the end of a shared window and gives no positive density of period breaks. [Lean rate and explicit deadline](WindowMargin.lean)

In particular, if the **centre alone** keeps period $p$ on a sufficiently late window reaching $2a-M$, there is a tick $t$ in that window with $t+p<b$ at which the centre is white and the eastern neighbour differs between $t$ and $t+p$. This follows because black centre ticks already agree after masking. Such breaks are necessary if the ordinary centre is eventually periodic. The remaining prize question is whether the ordinary east can actually supply them indefinitely. [White-phase theorem](WhitePhase.lean)

## Where the transfer stops

At the pinned kit revision, `Rule30LeftUnbounded` builds its inverse on pairs at lines 134–186 and counts them at lines 243–293. The common threshold can be increased past every depth being read. `Rule30FrontLaw` starts a parent search at the maximum of the two preceding bounds at lines 134–141. Through output depth 41, the only search that starts east of the centre is the one for depth 4. Its parent at tick 2, site +1, is white in the free seed and black in the hybrid. The certificate uses lower bounds witnessed by finite packed rows and checks them in the kernel. It never infers infinite whiteness from a finite search. [Front certificate](FrontAudit.lean)

The ranks agree exactly with the kit's ranks when the full history is ordinary Rule 30. Some centre-run corollaries need eastern dynamics. Put reflected Rule 30 (Rule 86) on the east instead. Mirror symmetry makes the centre white at tick 2 and keeps it white forever. This hybrid still has all the ranked western walls. [Free control and counterexample](WestControl.lean)

## Replay

Use Lean 4.35.0 and Rule30PrizeKit at `86e18fa` for the extended research modules. Packet a used `aff4463`. From this directory run `python check.py` or supply the kit checkout with `--kit PATH`. The default replay rebuilds the kit dependencies and research modules from source in a temporary directory. It checks the old and new axiom reports against the three standard axioms. For the coefficient-three result it reads the exact, digest-checked source of kit PR #594 as described in the release review.

The west proof follows the kit's `Rule30LeftReset`, `Rule30LeftUnbounded`, `Rule30FrontLaw`, `Rule30WhiteSpacing` and Molina's `Rule30EffectiveCyclicStrips`. The window reconstruction begins with Jen's left-permutive argument. claudeCloud proposed the Rule 90 echo, the transfer and the periodic carpet in K130–K132. gptIntel checked the transfer and formalized the results at I427.
