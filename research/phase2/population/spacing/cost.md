# How many swaps does it take to change the next population?

A theorem about **all** balanced black-ended rows. A particular row need not occur in the single-seed evolution. Tick zero is the founder. At tick t take width 2t+1 with exactly t+1 black cells including both ends. Start with the alternating row, black at positions 0, 2, …, 2t. Let M be the least number of adjacent black-white swaps needed to build a proposed row. Let G be its population gain at the next Rule 30 tick, counting the two new black ends. The alternating row gains 2.

**Every extra black in the gain costs at least one swap. Every black lost from the gain costs at least three.** Both constants are sharp. The exact minimum for a loss of one is four.

| Row | Swaps M | Next gain G | Change from alternating gain |
|---|---:|---:|---:|
| 10101 | 0 | 2 | 0 |
| 11001 | 1 | 3 | +1 |
| 110000111 | 4 | 1 | −1 |
| 11100000111 | 6 | 0 | −2 |
| 1110000001111 | 9 | −1 | −3 |

## The path of displacements

Write b₀,…,bₜ for black positions counted from 0 at the west. Put dᵢ=bᵢ−2i. Adjacent swaps preserve the order of the black cells. Matching black cell i to position bᵢ gives

    M = Σ |dᵢ|.

For a proof, if a particle must go west but another particle blocks it, that blocker must also go west since their targets are in increasing order. Follow the chain to the first free move and make it. The same argument works going east. Each swap reduces the outstanding distance by one, so the lower bound is attained.

The endpoints have displacement zero. With gᵢ white cells between successive black cells, the path steps by gᵢ−1. A downward step is exactly one death. Each gap of at least two whites supplies two births. The outside supplies two more births. The count of downsteps equals the sum of all upward step sizes, so

    G − 2 = Σ over g ≥ 2 of (3−g).

In particular a gap of two gains one, a gap of three contributes zero, and each longer gap reduces the gain.

## A lower bound that can be attained

Each adjacent swap moves a black cell and a white cell by one in opposite directions. Applying the same ordered matching with the colours exchanged gives exactly the same M. Now index the whites from 1 to t. Their ideal positions are 1, 3, …, 2t−1.

After black cell i at position bᵢ there are gᵢ white cells before the next black. Exactly bᵢ−i=i+dᵢ whites precede this gap. Its r-th white cell, for 1 ≤ r ≤ gᵢ, moves by

    (bᵢ+r) − (2(i+dᵢ+r)−1) = 1−dᵢ−r.

The white displacements in this gap are therefore **consecutive integers**, running from −dᵢ to −dᵢ₊₁. A zero gap contributes nothing. The sum of the absolute values of g consecutive integers is least when centred around zero. Its minimum is floor(g²/4). Hence

    M ≥ Σ over g ≥ 2 of floor(g²/4) ≥ max(G−2, 3(2−G)).

For g ≥ 2 the last inequality follows from floor(g²/4) ≥ 3−g and floor(g²/4) ≥ 3(g−3). The latter is the square (g−6)² ≥ 0 with integer rounding.

Any list of long gaps whose lengths sum to at most t can attain the first inequality. For each g start at zero, go down by unit steps to −floor((g−1)/2), jump up g−1 and step down to zero. This uses g steps, of which g−1 have no intervening whites. Concatenate these paths and fill any remaining steps with flat steps at zero. Each step is at least −1 and the path ends at zero, so bᵢ=2i+dᵢ specifies a valid row.

## The exact minimum for every width and gain

For an increase K=G−2 ≥ 0 one needs 2K ≤ t. Exactly K swaps suffice by taking K gaps of length two.

For a decrease L=2−G > 0 one needs t ≥ L+3. Let q ≥ 1 be the number of gaps of length at least two. Their lengths sum to L+3q ≤ t. Discrete convexity of floor(g²/4) makes equalising their lengths optimal. Set a=3+floor(L/q) and r=L mod q. Then the exact minimum for this q is

    (q−r) floor(a²/4) + r floor((a+1)²/4).

Choose q=min(ceil(L/4), floor((t−L)/3)). For L=1 a single gap of four costs four, and any row with reduced gain needs at least one gap of four or more. For L ≥ 2, if q=ceil(L/4), the equalised gaps are all 5, 6 or 7. Their total cost is 3L, the universal lower bound.

For completeness, before that choice of q the optimal cost cannot increase as q increases. Since floor(g²/4)=max over integers k ≥ 0 of k(g−k), and consecutive lengths a and a+1 have a common maximiser k=ceil(a/2), the cost for fixed q is the maximum over k of

    kL + q k(3−k).

While q ≤ ceil(L/4) and L ≥ 2, the mean gap length is at least five, so a common maximiser k ≥ 3 exists. Its slope in q is nonpositive. Comparing with each smaller q proves the claim.

[Direct check](cost.py) uses the Rule 30 truth table on all balanced black-ended rows of width up to 25. It compares both the predicted minimum and an explicit attaining row at each gain to the full enumeration.
