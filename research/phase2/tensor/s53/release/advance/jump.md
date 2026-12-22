# Sharp eastward advance of a first difference

Let X and Y be the Rule 30 images of x and y. Suppose y agrees with x at every site west of d and differs at d. Assume **only that X has a positive spatial period p**. The first output difference e exists and satisfies

    d − 1 ≤ e ≤ d + J(p)
    J(1) = 1
    J(p) = 2p − ((p−2) mod 3)    for p ≥ 2.

Every upper bound is attained with both x and X of least period p. The hypothesis holds in particular when x has period p. This is a one-step statement. It need not be sharp after iteration or on dying backgrounds.

## Proof

At site i encode the predecessor pair (x(i),x(i+1)) by A=00, B=01, C={10,11}. Reading the output bit z=X(i) takes the pair (a,b) to (z XOR (a OR b),a) at site i−1. Its quotient obeys

| Input | A | B | C |
|---|---|---|---|
| 0 | A | C | C |
| 1 | C | A | B |

Read west. Ones permute the states in a 3-cycle. At the first zero the possible states become {A,C}. Between successive zeros let k be the number of ones. The next zero takes the possible states back to {A,C} unless k is 1 modulo 3, when they collapse to one. In particular if no such gap occurs, any two trajectories that eventually agree already agree by the first zero. With only ones they must agree initially.

Suppose X and Y agree through f=d+J(p). Begin with the two pairs at f,f+1 and read the common outputs f,f−1,... . The states eventually agree since x,y agree sufficiently far west. Without an eligible gap they agree by step p at latest. With an eligible gap in X, a copy of its eastern zero occurs among the first p inputs. The complete gap ends at most k+1 inputs later. Here k ≤ p−1, and the largest eligible k is p−1−((p−2) mod 3). Thus the states agree after at most J(p) inputs. For p=1 there is no eligible gap and the first case suffices.

After exactly J(p) inputs the quotient states at d=f−J(p) therefore agree. This implies x(d)=y(d) because the quotient records the first bit. This contradiction gives a difference at or west of d+J(p). Locality gives agreement strictly west of d−1. This proves existence and both inequalities without assuming the outputs eventually differ. The one extra input needed to synchronize the *full* pairs is unnecessary.

## Explicit witnesses

At p=1 take x all black and change just its cell at d=0 to white. The first changed output is at 1.

For p≥2 write p=3n+2+r with r=0,1,2. Take d=0, with the first bit of the displayed block at zero. The notation w^m means m concatenated copies.

    x repeats (010)^n 0 1^(1+r) in both directions.
    y agrees to the west and from zero reads (100)^(n+1) 0^(1+r) (100)^∞.

The image X repeats 0 1^(3n+1) 0^r. Site zero sees two black neighbours and outputs white. When n>0 the isolated black sites 1,4,...,3n−2 cover sites 1 through 3n−1 with their output triples, and site 3n sees only the right neighbour black. In all cases the final black run starts at 3n+1, where the output is black, and every subsequent site of this run outputs white. The image has one cyclic black run and one white run, so its least period and hence that of x are p.

Sites through −1 have unchanged output since x(−1)=1 masks the altered site. Both outputs at zero are white. East of zero, y has black sites at 0,3,...,3n and then at p+2,p+5,... . Their black output triples cover 1,...,3n+1 and all sites from p+1 on. Therefore from site 1 the edited output reads

    1^(3n+1) 0^(1+r) 1^∞.

The first disagreement is at e=p+3n+2=2p−r. In fact only the edit through site e is needed, since y(e) is black and masks site e+1.

## Kit comparison at 89a5cce

- The inverse pair, three states and their action already appear in Rule30PreimagePeriodExact (nextPair, quot3, step3) and Rule30InverseTreeSync (invStep), with the bits of the pair written in the opposite order.
- Rule30PreimagePeriodLift.reset_block and Rule30PreimageResetLanguage.reset_language cover the run congruence and the full-pair reset language 0 1^(3j+1) 0 b. The latter module's physical_reset_join and physical_period_preserved apply this to rows. Rule30InverseSpatialPeriod bounds periodic predecessors.
- Rule30CheckerboardLock.pre_clean_left and front_exact already give four sites per tick and prolonged attainment at p=2. Rule30HealingBound.front_ge controls the opposite, western side. Rule30EtherThreeSharpSlope concerns a specific ether beside a period-three column, with a different spatial period parameter.
- The additional claim here is the optimum for every spatial image period with explicit sharp witnesses. I found no such all-period extremum in those kit modules. This comparison is limited to the local kit.

The independent forward check in jump.cpp uses the Rule 30 truth table, testing every p-bit background for 1≤p≤18 and all eastern fillings by propagating possible pairs while the outputs agree. It separately verifies the explicit family through p=128 and does not use inverse scans. The receipt is jump.txt. These checks are separate from the proof.
