# Counting the audible offsets as well

A hand strengthening of [the cancellation estimate](bill.md). It measures
the visible side directly, with **no** hypothesis on the centre. In the
notation there take starts A ≤ s < B, with N=B−A and any auxiliary modulus
p ≥ 1. For each s count the number a(s) of distinct offsets i ≥ 0 for which
there is another start u ≥ A on the same phase modulo p with

* both s+i and u+i less than 2B,
* identical joint histories of length i at those dates, and
* different next centre bits.

The initial centres must match. At every earlier step the two inputs W,Y
are identical, since the earlier W bits and next centre bits determine Y.
Thus these offsets are precisely audible first splits from s. The partner
may change with the offset. We allow u ≥ B provided its split is in range.
Write a for the average of a(s) over the N starts.

## A two-part prefix code

Group starts by phase and starting C. Within a group build the tree of
length-B words of (W,Y). Every start is distinct by the moving edge, as
its first difference from a later start u occurs before offset u.
At a node, encode the next pair in two stages.

1. Encode its XOR, the next centre bit, only if both choices occur. This
   costs a bit only with an audible partner at that offset.
2. Among pairs with that XOR, encode W only if both choices occur. This
   costs a bit only with a hidden partner at that offset.

Zero-bit steps are deterministic at the node reached so far. This gives
a binary prefix code in each group. The total bit count over all starts
is at most N a + D(2B), by the charging rule in the previous note.
The mean code length and the at most 2p groups therefore give

    a + D(2B)/N ≥ log₂(N/(2p)).                                 (A)

## How the charge from an isolated return propagates

For 1 ≤ l ≤ B, truncate the trees after l steps. A leaf now represents a
group G of k copies with the same starting C, phase and l-letter word.
The code lengths b(s) are equal within each leaf. Their binary weights
satisfy sum over s of 2^(−b(s))/k(s) ≤ 2p, where k(s) is the multiplicity
of the leaf of s. The same mean argument yields

    a + D(B+l)/N ≥ log₂(N/(2p)) − mean over s of log₂ k(s).

Order the copies in G by starting time. For each consecutive pair t,u=t+d
with first split at i ≥ l, put w=u+i. As in [the repetition argument](bill.md),
t and t+jd split at w−jd and w for each j=1,…,1+floor(l/(2d)).
Indeed the pair word repeats with period d up to w, exclusive.
The centres also repeat with this period through w inclusive, since they
start equal and update by XOR of the previous pair. Each of the shifted
splits therefore has exactly the same input pairs as the original.

* A hidden split costs at least l²/(4d) in D(2B).
* An audible split gives at least l/(2d) **distinct** offsets charged to
  a(t). The other starts t+jd have the same phase, and the split endpoints
  are below 2B. This is why those other starts need not themselves be below B.

Let a_G be the mean of a(s) in G. Since the consecutive gaps sum to at most N,
summing 1 ≤ 4d D(2B)/l² on the hidden gaps and 1 ≤ sqrt(2d a(t)/l) on the
audible gaps, then using Cauchy–Schwarz, gives

    k−1 ≤ 4N D(2B)/l² + sqrt(2N k a_G/l)
        ≤ 4N D(2B)/l² + k/2 + N a_G/l.

Average the resulting upper bound on k over starts, giving each group
weight k/N. By concavity of the logarithm,

    a + D(B+l)/N ≥ log₂(N/(2p)) − log₂(2 + 8N D(2B)/l² + 2N a/l).    (B)

In this argument the charges from different gaps need not be disjoint.
We only used the global bill to bound each hidden gap separately.

## Consequence

Let H be large, l=floor(H/log₂ H), B=H−l, keeping p and A fixed. If
D(H) ≤ α H log₂ H and D(2H) ≤ K H log₂ H for fixed α < 1 and K,
then

    a ≥ (1−α−o(1)) log₂ H.

Indeed if a ≥ log₂ H there is nothing to prove. Otherwise the argument of
the second logarithm in (B) grows only as O((log H)^3). This conclusion
applies on every horizon where the two inequalities hold. Even the **mean**
number of distinct audible first-split offsets must then grow. The largest
offset attained is at least that mean minus one. If this happens infinitely
often, the centre cannot be eventually periodic.

This is one way a single long return can force many additional witnesses.
Either the cost of hiding the repeated copies is high, or one start itself
has many audible offsets. The upper estimate for D remains unproved.
