# Direction of a phase change costing six slips

**Computed finite tightening of the bracket theorem.** In Condrey’s component A, take a nonempty group of slips with 100 quiet comparisons immediately on each side. Assume the two surrounding patterns are both nonwhite. If the group costs exactly six, every possible record appears among the following three. A surviving record has not been proved attainable.

| Phase before | Phase after | Slip offsets from the first slip |
|---|---|---|
| 6 | 6 | 0, 10, 12, 28, 38, 40 |
| 6 | 9 | 0, 7, 9, 10, 12, 19 |
| 18 | 5 | 0, 1, 10, 11, 16, 23 |

Both phases are referred to the same clock. Put sample zero at the first slip i. At offset k the phase p gives M[(p+k) mod 28], where M has ones at 0, 3, 6, 16 and 18. For a Lean bracket with absolute phases p and q the first two columns are therefore (p+i) mod 28 and (q+i) mod 28. Their difference is invariant under this change of origin.

**Consequences.** A change of phase costing six adds 3 or 15 modulo 28. All other nonzero changes cost at least eight by parity. The Hamming bound is symmetric, yet neither reverse change can cost six. Reduce modulo four and every such change subtracts exactly one. In a chain of six-slip nonwhite groups, let n count the actual phase changes, omitting groups that return to the same phase. If b of the changes add 15, the total advance is 3(n+4b). A return with n positive requires n+4b divisible by 28. Then n is divisible by four and n=4 is impossible since n+4b ≤ 20. Thus at least eight changes are required for a return, without any assertion of attainability.

## Why the search is exhaustive

Number samples relative to i. Let h=j−i+1 for the last slip j. The old calendar P is prescribed on [−100,27]. The new one Q is prescribed on [h,h+127]. Hence the finite record has h+228 samples. These endpoints can overlap.

1. Gaps between successive slips are at most 100. Otherwise split the group in the gap. Both parts have 100 quiet comparisons on either side. The packet’s group bound makes each cost at least four.
2. Count toggles separately on the 28 residue classes. When P and Q differ their Hamming distance is at least six. At cost six every differing residue flips exactly once. When P and Q agree, each changed residue flips at least twice. The packet’s departure test requires at least three changes among the first 28 comparisons because P is nonwhite. Thus there are exactly three, one per changed residue, and each will reverse exactly once.
3. Let R be the block of changed outputs at [28,55], including the first changed bit. The first 28 comparisons cost d(P,R). In either case d(P,R)+d(R,Q)=6. Every subsequent slip must replace a mismatch with its final value. Reaching Q ends the group. These facts apply also when h ≤ 28. For a change between white and nonwhite at cost five the corresponding identity has 5 on the right, since the Hamming distance is five.
4. Enumerate R from the 3,253 words of the A graph, require R[0] ≠ P[0], and check the distance identity and every complete 28-sample factor of P followed by R. Prune when the existing widening test empties a layer for P repeated four times followed by R. For each remaining prefix, try every next slip up to 100 positions after the latest one. Intermediate samples repeat the bit 28 earlier. At the new slip only the target bit is possible. Require each new 28-sample factor to be in the graph language. On reaching Q, append the prescribed suffix and verify the complete list of slips, including any overlap.
5. Prune by the same widening test on the last 28 samples before Q starts followed by its first 112 samples, then on the full records. The finite test keeps every row that can occur. The budgets control how far to widen, never how many compatible assignments may survive.

Run `python3 -I lowcost.py path/to/schedule.cpp six` using the packet’s public schedule program. The wrapper compiles its graph and widening functions with a new main routine. The separate `five` mode tests changes of type at cost five. Neither mode adds a Lean proof of the exclusions.
