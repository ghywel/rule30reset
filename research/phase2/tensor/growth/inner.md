# Growing memory with a language of attainable eastern readings

**Conditional result.** In S49 an eventually periodic single-seed centre would leave every fixed positive-depth lossless report aperiodic after replacing all dispensable readings, provided the decoder's lookback grows slowly enough. There is another sufficient condition that allows **the whole past**. It concerns which eastern words we can really generate. It has not been proved for the single seed.

## The two exchanges

Write C, W and E for the single-seed centre and its immediate western and eastern neighbours. Set Y = C OR E. Thus W(j) = Y(j) XOR C(j+1). Fix an age a. A word of length n is attainable at a if some full Rule 30 history from an arbitrary row has centre C[a:a+n) and masked east equal to the word. These are exactly the outputs obtained by driving an arbitrary strict eastern half with this centre. Indeed, after extending the driver and evolving the east, recover the entire west recursively by
X(d+1,j) = X(d,j+1) XOR (X(d,j) OR X(d−1,j)),
with X(0,j) the driver and X(−1,j) the east. This gives a full history. We use half-open time intervals throughout.

Fix a report F of depth D ≥ 1 passing S49's losslessness test on full histories. On each sufficiently late white date v, keep its actual value unless the patch at memory M(v) determines W(v). Allow arbitrary bits at all other dates. Keep the dates in place.

Suppose the centre and the resulting labels have common period P from age S. Choose S large enough that the keeping rule applies. Suppose there are S ≤ t < u in one phase, matching the first D−1 western readings, with the two words

- Y[a:t) followed by Y[u:u+u),
- Y[a:u) followed by Y[t:t+u)

both attainable at a ≤ t. Then **some pair of labels differs despite the common period**, provided M(v) ≤ v−a throughout the relevant late dates. In particular a = 0 permits M(v) = v.

Indeed S49's moving-edge argument gives a first W disagreement at offset i < u. It comes at i ≥ D−1 on two white dates v = t+i, w = u+i, with opposite E. Until then the two streams Y agree across the compared windows. Each exchanged word therefore gives a possible eastern history agreeing with all earlier white readings from a and showing the opposite east on its respective terminal date. S49's eastern equivalence rules out determination at memories v−a and w−a, hence also at smaller memories. Both reports must survive. The two dates have matching recovered patches through the previous i ticks, so S49's full-history test makes the two reports differ. This contradicts periodicity.

The [Lean proof](Splice.lean) checks the finite statement `exchangeSeparation` and the conditional aperiodicity theorem `Full.exchangeAperiodic`. For a finite test it suffices that the centre windows agree through offset u. The first word may start at a and the second at a different b ≤ u. Then the lookbacks only have to fit M(t+i) ≤ t+i−a and M(u+i) ≤ u+i−b at the candidate offsets D−1 ≤ i < u. This permits moving restart ages. The graph bound is also checked in Lean. The grammar argument and the greedy characterization below are ordinary mathematical proofs.

## A physical test for a forced report

[FirstError.lean](FirstError.lean) proves a useful interpretation for every full orbit and every white date v ≥ M. **The patch fails to determine W(v) if and only if editing only sites +1 through +(M+1) in the actual row at v−M can produce the first centre error on tick v+1.**

For the forward direction S49 supplies another history with the same centre and earlier white-date eastern bits but opposite E(v). Graft the alternative eastern launch onto the original row, using only the M+1 relevant eastern cells. Up to v the nonpositive sites follow the original history, and the shrinking eastern cone follows the alternative. Then the western input stays the same but the eastern input at white v flips the next centre. Conversely an edit producing its first error there preserves every nonpositive cell through v by induction. All earlier white dates must have preserved E as well. On v the opposite E prevents determination. This edit leaves the actual launch west unchanged. S49’s separate west-flip splice is what relates the eastern test to agreement even on the *next* centre.

[intervene.py](intervene.py) directly evolves edited genesis rows. A single black cell added at +4 first changes the centre on tick 8. A separate edit at +13 first changes it on tick 33. Thus both of S49’s opening examples, dates 7 and 32, require reports **even with every tick from birth available**. They have common centre word 111001 and four matching western readings 0010, and their records 011010 and 100101 differ everywhere. Any full-history lossless observer of depth at most five must give opposite reports. A second pair, at 17 and 387, uses edits +6 and +62 and reaches depth six. Testing every single edit through +512 certifies 34 distinct white dates below 512 with no possible skip at full memory. This is a lower bound. Several edits at once might reach other dates. The finite panels do not assume an eventual centre period.

## A finite test by directed graphs

Take a directed graph with bit-labelled edges and g vertices. Suppose a path from a designated starting vertex spells the actual word Y[a:a+M). Every path from that starting vertex of length ≤ M must spell an attainable word. We may instead allow final states and require soundness only for prefixes of accepted words, including prefixes of accepted words longer than M. In this version the actual word must extend to an accepted word.

Let S ≥ a be late, put m = D−1 and H = S + g P 2^m. If a+M ≥ 2H, tag each vertex on the actual path at dates S through H by its name, date modulo P and the next m actual W bits. There is a repeated tag at t < u. Enter the path at t and continue from u, or enter at u and continue from t. The same vertex admits both paths. There are at least u more displayed symbols available because 2u ≤ a+M. Truncating gives both exchanges.

Consequently **even changing graphs with g = o(M) along arbitrarily large horizons suffice**. An eventual periodic filling with period dividing P would force g > ((a+M)/2−S)/(P 2^m) for every such graph. This lower bound counts vertices on a nondeterministic presentation. A path with a separate vertex for each date is too expensive. The graph must generate possible outputs throughout the horizon. [Graph.lean](Graph.lean) checks this bound for paths without final-state restrictions and proves the aperiodicity consequence whenever M/g is unbounded. It samples every Pth vertex to hold the phase fixed. A strip calculation that permits an unconstrained outside neighbour generally gives an overestimate, which cannot establish this hypothesis.

## A finite test by context-free grammars

One fixed context-free language suffices if every word is attainable at a and it contains, or has among its prefixes, arbitrarily long actual prefixes. The language need not cover the other attainable trajectories. We give a finite proof which handles horizon-dependent grammars too.

Use g variables and binary rules A → BC or A → one bit. This form suffices for nonempty words. Delete nullable children in every allowed combination, drop empty rules, replace single-variable rules by the non-unit rules reachable through them, separate terminals in mixed rules with fresh variables and split each long concatenation into pairs. In a finite parse, these operations just remove empty subtrees, contract unit chains and group children. Each step can be reversed on the resulting nonempty yields.

For clarity, use an actual word of length M produced by the grammar. If only its extension is produced, use the full extension's tree and the same M. Assume every prefix of every generated word through length M is attainable. Put

    H = S + g P 2^m,    c₀ = 1,    c_{d+1} = 4(1+c_d)^H.

The condition M ≥ c_H(a+1) suffices. For the extension version, to avoid using any unknown bits past the horizon, assign each node the length of its yield clipped at age a+M. A node at or beyond that age has clipped length zero.

Start at the root with absolute start s=a and clipped length at least c_H(s+1). From any current node of start s and clipped length at least c_{d+1}(s+1), follow the left-child chain down to the terminal at s. Walk back up. The successive end dates of the nested nodes, before clipping, are

    e₀ = s+1 < e₁ < e₂ < …

Each increment is the length of a right child starting at e_j. If such a right child has clipped length ≥ c_d(e_j+1), we can descend to it with a strictly later start. Otherwise the clipped ends satisfy

    min(e_{j+1},a+M)+1 ≤ (1+c_d)(min(e_j,a+M)+1).

For the first H steps this bounds each clipped end plus one by (1+c_d)^H(s+2), at most half the current node's clipped length. Hence the chain cannot yet have ended and these H+1 ends are genuine, all at most (a+M)/2. Either a qualifying right child exists, or this gives the first of the following two cases.

1. **Many nested ends.** Among the H+1 ends, at least g P 2^m + 1 are ≥ S. Two t < u have the same variable at their nodes, phase and next m W bits. Their subtrees start at the same s. Replacing the outer subtree by the inner one deletes the single block Y[t:u). Replacing the inner by a copy of the outer repeats that block. The continuations after these cuts give the required exchanges through u symbols since a+M−u ≥ u.
2. **Many nested starts.** If we descend H times we obtain H+1 nodes of strictly increasing starts s, each with clipped length ≥ s+1. Tag their starts in the same way. For a repeated late tag t < u, replace the outer subtree by the inner, or the inner by a copy of the outer. The inner yield has at least u bits and the outer at least as many. Thus both exchanges again occur as prefixes through the horizon.

In the second case replacing a subtree can also change the end of the generated word. Only the displayed prefixes matter. This proof needs neither infinite derivations nor a grammar whose productions start with a terminal. The large bound is only a sufficient condition. By letting M increase it applies to any one fixed context-free language as above.

## The greedy obstruction, with no grammar hypothesis

Take maximum memory v−a from a fixed age a, and fix an alleged eventual periodic filling ℓ. Choose S ≥ a+D−1 beyond the transient. Among attainable masked words agreeing with Y[a:S), compare a proposed continuation with the actual one at its first differing date j. Such a date must be white. Prior W bits agree because C through j agrees. For the last W bit use C(j+1) from the specified driver. Extending a finite eastern launch under the whole driver justifies that bit. The two reports must differ by the full-history test.

An exact preference test follows. Compute each report from the driver and each candidate mask, and prefer a match with ℓ(j) at the first difference. The actual sequence wins **every** such comparison exactly when ℓ agrees with all its undetermined white reports after S at full memory. One direction uses the opposing continuation to witness non-determination. For the converse, failure of determination at j gives the opposite feasible continuation by the eastern equivalence. It would win if the actual report failed to match ℓ(j). This argument compares finite words through j and does not require deciding infinite extendibility.

If C and ℓ are eventually periodic, the comparison uses finite state. The common phase gives C, next C and ℓ. Compute W by the XOR above and store its preceding D−1 values. Repeated use of the western inverse rule computes the report from this finite window. Thus this is ordinary lexicographic order on mismatch bits, with 0 preferred, using a finite-state transformation. A periodic filling at any smaller memory would also win every comparison, by monotonicity. The converse is for maximum memory only.

The exchange condition is sufficient, not known necessary. Failure of the two-cut argument at maximum memory could mean that a cut admits a switch in one direction only. The greedy test makes the missing direction precise. In particular this language argument does not follow merely from low entropy or a small grammar describing an outer approximation. The kit's `Rule30TwoColumnNotRegular` treats unmasked paired columns over **all** starting rows and drivers. It does not decide existence of an inner language for a single fixed masked trace. None of the claims above proves that a hypothetical periodic centre provides these exchanges.
