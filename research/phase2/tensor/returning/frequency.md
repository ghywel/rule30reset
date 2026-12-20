# How many different ways must one frequent word continue?

Let X be a one-sided word on a finite alphabet that is not eventually periodic.
Fix any nonempty marker U of length L. Let δ be the upper Banach density of
its starting positions, the limsup as N grows of the largest fraction of
marked starts in an interval of N consecutive starts. Let F(n) count the
distinct strings V of length n for which UV occurs arbitrarily late in X.

**For δ>0 and every n ≥ 1, F(n) > nδ.** Equivalently, F(n) ≥ 1+floor(nδ).
The upper density of initial prefixes can be used in place of upper Banach
density. No recurrence or frequency assumption is made about other words.

This is a local version of the usual word-count argument. Only words beginning
with U are counted, and only those occurring infinitely often. The coefficient
cannot be increased. Put a 1 at each positive square and zeros elsewhere.
For U=0 the density is one and the recurrent extensions of length n contain
at most one 1, giving exactly n+1.

## Recurrent words on a cycle

Make a directed graph whose vertices are the recurrent words of length L+n.
Its edges are the recurrent words of length L+n+1 with their usual prefix
and suffix endpoints. Mark a vertex if it starts with U. Exactly F(n)
vertices are marked. Beyond a fixed cutoff every window and step belongs
to this finite graph, and the walk visits each vertex arbitrarily late.
The graph is strongly connected. It cannot be a simple directed cycle,
since that would force X to be eventually periodic.

Some simple directed cycle has a fraction k/d ≥ δ of its vertices marked,
where d is its length. Indeed a walk splits into simple cycles and a
leftover simple path shorter than the number of vertices. The cutoff and
the leftover path cost a bounded number of positions. Also some vertex
of this cycle has a recurrent outgoing edge different from the next cycle
edge. Otherwise strong connectivity would make this cycle the whole graph.

Spelling out the cycle gives a periodic word z of least period d, since
distinct vertices are different windows. Put the alternative outgoing
letter at time 0. Its vertex is z[−L−n,0), with intervals half open.
Define the periodic indicator

    b(i) = 1  if z[−L−i,−i) = U,     b(i) = 0 otherwise.

There are k ones per d positions. For each 0 ≤ i < n with b(i)=1, the
suffix z[−L−i,0) has at least two recurrent next letters, the genuine
cycle continuation and the alternative edge. Thus it contributes at
least one branching unit in the tree of extensions of U. The challenge
is to avoid counting branches already supplied by the cycle itself.

## Counting exits without duplication

For each i put J_i=z[−L−i,0). Call J_i ambiguous on the cycle if it
occurs there with two different next letters. If any J_i is ambiguous
then each shorter J_j with j≤i is ambiguous as well. No J_i with
L+i ≥ d is ambiguous. Let m be the last ambiguous index, or −1 if
there is none.

The k marked cycle vertices alone give k different extensions of U
by n letters. For each m<i<n with b(i)=1, the alternative outgoing
letter adds a branch absent from the cycle at the prefix J_i. Distinct
values of i give distinct nodes. More formally, at each node in the
tree of recurrent extensions through depth n, count its number of
children minus one. These counts add to F(n)−1. The subtree of cyclic
extensions contributes k−1, and each indicated node contributes at
least one additional unit. Thus

    F(n) ≥ k + sum_{m<i<n} b(i).

If n<d then k ≥ δd > δn already. For n≥d put ρ=k/d and
a=sum_{m<i<d} b(i). Writing B(r)=sum_{0≤i<r} b(i) and f(r)=ρr−B(r),
the displayed lower bound is B(n)+a = ρn+a−f(n). We will show f(r)<a
for every integer r. Both f and b are extended periodically modulo d.

## The remainder estimate

If m=−1 then a=k and f(r)≤ρr<k on 0≤r<d. Otherwise choose a nonzero
shift h modulo d such that z agrees with its shift by −h throughout
[−L−m,0) but z(0) ≠ z(−h). Such a shift exists by ambiguity. Put
g=gcd(h,d). In the residue class of 0 modulo g, another mismatch must
occur in comparing z with this shift. A cyclic list of letters cannot
change exactly once. Thus there is a mismatch at a negative site
−j with g≤j≤d−g. Agreement implies L+m<j, so d−m−1≥g.

For 0≤i≤m we have b(i+h)=b(i). Consequently, with r in [0,m+1],

    f(r+h)=f(r)+f(h).

The terminal interval I=[m+1,d) meets every orbit of addition by h
modulo d, since it consists of at least g consecutive integers. The
sum of b over I+h equals the sum a over I, by agreement on the complement.

For r in I, f(r)=sum_{r≤i<d} b(i)−ρ(d−r)<a. For r outside I and
f(h)≥0, follow additions by h until reaching I. The value of f can only
increase until that first visit, so f(r)<a. When f(h)<0, go backwards by
h to the first y in I. From y+h forward to r, f can only decrease.
Moreover

    f(y+h) = f(h) − ρ(d−y) + sum_{y≤i<d} b(i+h) < a.

This proves the desired strict bound for every remainder. Hence
F(n)>ρn≥δn. The proof uses neither a statistical model nor full
recurrence of X.

## Application to the single seed

Use X(t)=(C(t),W(t),Y(t)), with Y=C OR E. Each record determines C at
the next tick by W XOR Y. A length-L word, L≥1,
is exactly the joint history with L+1 centre bits and L western inputs.
The moving left edge (Rule30MaskedJen.window_jen) forbids an eventually
periodic X.

Suppose U is a predictor in M305's sense and δ>0. Every recurrent
extension UV of length L+n is fixed by its n subsequent Y bits:
the initial Y bits are already fixed by U and M305's predictorSlaving
applies to any two such visits. Consequently **more than nδ distinct
masked-east continuations** must occur arbitrarily late after U, for
every n. In the branching tree above all true forks under U are binary
white cancellations by predictorCancels. There are therefore at least
floor(nδ) different recurrent joint contexts extending U by fewer than
n steps, each supporting a cancellation whose two branches both recur.
These need not lie at different depths.

In particular a clock supplies a positive-density predictor independently
of the bounded-width proof. For eventual period p from T, every joint
word with L≥T+p fixes the next C at all visits by reading p steps back,
as do all its extensions. At least one such word has positive upper
density by the finite alphabet. For the same reason one can start at T
and apply the bound to the phase-coloured stream, or to groups of p
steps. This is a necessary growth condition.

## Finite checks

Run `python3 -B frequency.py` with assertions enabled and compare
[frequency.txt](frequency.txt). The checks enumerate all strongly connected
binary factor graphs with a branch at vertex lengths two and three.
The cyclic remainder inequality is also tested directly on 4,465,338
oriented markers across all primitive binary cycles through length 14.
The proof above applies to every finite alphabet and length.
