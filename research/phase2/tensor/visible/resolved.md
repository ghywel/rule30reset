# A long gap between compulsory dates forces a visible split

Set Y=C OR E, so C(t+1)=W(t) XOR Y(t). Write a ternary symbol for each tick.

| Symbol | C | Y |
|---|---|---|
| 0 | white | 0 |
| 1 | white | 1 |
| 2 | black | 1 |

At lookback r, take the previous r symbols and C now. The r symbols are equivalent to the previous r west bits and the centre through now, since W(s)=C(s+1) XOR Y(s). Call the date resolved if Y now is forced by those data across every possible eastern launch r ticks earlier. This includes all black dates. At a white date this is exactly S49's eastern test for dispensability. Two launches with the same earlier symbols and different current E give the ambiguity, using western reconstruction with the specified next centre.

## Why a long interval suffices

Fix r. Suppose arbitrarily long consecutive runs of dates are resolved. Then **a west-only split changing the next centre survives every joint memory, modulus and cutoff**. This hypothesis requires neither a chosen periodic word nor any positive lower density of resolved dates.

For joint lookback m and modulus p let L=max(r,m). At a sufficiently late run longer than p times the number of possible L-symbol histories with their current centre, two dates t<u share the same history and phase. The crude history bound is 2·3^L. Up to the first difference of (W,Cnext), their matched contexts repeat with gap u−t. More explicitly, at offset i each previous ternary history and current C equals the corresponding one at offset i modulo u−t on the first copy, by induction using all earlier agreements. That reference date lies inside the original run. Thus at the split itself Y still agrees, even if the pair has travelled beyond the run. The split must exist before offset u, by the kit's moving-left-edge theorem Rule30MaskedJen.window_jen. Only W can change and the next centre differs.

Under a hypothetical centre period p, a simpler consequence is that sufficiently late resolved runs have length at most p K(r), with K(r) the largest number of possible r-symbol histories for one given centre word. Use a fixed phase in the repetition argument, where the centre word is fixed. Rule30SevenCellChannel gives K(r) ≤ 24(63/53)^r. Unbounded runs at one fixed r would violate all such bounds.

## What the runs allow

The [check](resolved.py) enumerates all 2^(r+1) initial eastern prefixes, allowing both centre choices at each update. With j+1 live bits left, emit the ternary symbol and keep the j updated bits that can still influence the final E. Deduplicate equal history and live-prefix pairs. At the end store for each history the nonempty subset of {0,1} possible for E. A resolved step can always append 2. It can append a white symbol only when the set is a singleton, and then only that symbol.

Every admissible resolved path from a realized suffix is physically followable with freely chosen initial west. Prescribe C from its symbols, use any actual eastern launch realizing that starting suffix, and run the east forward. Whenever C is white, the singleton condition forces exactly the next Y claimed, regardless of every hidden eastern bit. At black dates Y is automatic. Induction realizes every prescribed path. Use Rule30Realization's western reconstruction once to recover the whole autonomous initial row. The recovered west might be infinite.

At memory one a white is resolved precisely after symbol 1. At memory two the suffix 12 also resolves a white, now to 0. Memory three adds no new cases. Through memory eight the only closed walks repeat a single symbol. The code removes constant self-loops and checks that the rest of the graph is acyclic. On arbitrarily long paths at those memories there must therefore be arbitrarily long constant stretches. Memory nine first allows the nonconstant cycle consisting of a white 0 followed by nine black dates.

At memory fifteen a stronger example starts with suffix **111111221111112**, realized by an initial black at +1 and all further eastern sites white. Append either of these words, in any order, with repetition.

    21111112
    0220111122111111221111112

Both return to precisely the starting suffix. Every appended date is resolved and the two choices already have different first centre bits. No monochromatic centre run exceeds six, including at joins, since the common suffix itself is longer than six and both joins are checked. The freely selectable sequence has exponentially many centre words. For instance the two equal-length concatenations AB and BA may be chosen independently. The smaller requirement of runs at most five admits no closed walk through memory fifteen by the same graph test, deleting histories containing a run of six. No conclusion about larger memories follows from that finite test.

## Single seed

Run `python3 -B resolved.py` and compare [resolved.txt](resolved.txt). Small tables through r=6 also match direct scalar enumeration and the S49 omission census. Each sample uses dates r through 131071 inclusive. The largest resolved run is 21 dates at r=0 through 5, 22 at 6 and 7, 24 at 8, 27 at 9, 30 at 10 and 11, and 42 at 12 through 15. The 42 dates are ticks 79196 through 79237. These are finite observations. Unbounded lengths at any fixed r remain open.
