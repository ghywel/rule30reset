# How much cancellation does silence cost?

This is a hand proof. It gives an aggregate way to force audible first
differences with no centre clock assumed. All logarithms are base two.

M304's first-split census asks how often each type occurs among **consecutive**
visits to one context. Here we allow any pair of actual visits, count every
past length, and charge each date at most once at each length. A test for
this quantity cannot be inferred from the M304 percentages.

## Measurement

On the seed put Y = C OR E and write the joint history of length m at a
date v as C[v−m:v+1], W[v−m:v]. Intervals are half open. At two dates with
the same joint history, changing only one of W,Y is audible. Changing both
is hidden. Count dates v below H, including zero.

* d_H(v) is zero if v has no hidden partner below H. Otherwise it is one
  plus the longest joint history it shares with such a partner.
* D(H) is the sum of d_H(v). This is a count of incidences (date, history
  length), since every shorter history also matches. The partner can be
  earlier or later. The definition contains no periods or fitted parameters.
* Each incidence also forces both dates to be compulsory at that lookback,
  by S49. Counting only actual hidden partners can cost much less than
  counting every possible eastern alternative.

## A finite lower bound

Suppose the centre repeats from A with period p. Let A < B and N=B−A.
For each start s in [A,B), consider the length-B word of W beginning there.
Within a common phase modulo p the words are distinct. Indeed two starts
s<u have a first difference before offset u, by the moving left edge
(`Rule30MaskedJen.window_jen` or M304's `periodicCancel`).
At this difference the two inputs W,Y both change.

Group these words by phase and form the tree of prefixes within each group.
Erase all steps at which only one next bit occurs. Write b(s) for the number
of remaining binary choices on the path to s. The shortened words are still
prefix-free, so by assigning half the parent mass to each child,

    sum over s of 2^(−b(s)) ≤ p.

Each of the b(s) choices at offset i has a partner on the other branch.
Then v=s+i is charged at depth i in D(2B). A charge (v,i) uniquely specifies
s=v−i. Thus b(s) is at most

    h(s) = number of v below 2B with v−d_{2B}(v) < s ≤ v.

All charges are counted, including other phases, when computing h(s).
By the preceding inequality and the arithmetic/geometric mean inequality,

    p ≥ sum over A ≤ s < B of 2^(−h(s)),
    D(2B) ≥ sum b(s) ≥ N log(N/p).

In particular, among these starts at most p·2^k have at most k choices. The lower bound
is on distinct offsets with actual cancellation partners on each start's
own phase. The most convenient unconditional consequence for a putative
clock is a lower limit of 1/2 for D(H)/(H log H).

## A long repeated word must pay for its repetitions

An adjacent pair of horizons improves the coefficient from 1/2 to 1.
For 1 ≤ l ≤ B define

    M = 1 + 4N D(2B) / l².

Then

    D(B+l) ≥ N log(N/(p M)).                                      (1)

To see why, consider two starts t < u=t+d in [A,B) on the same phase
with identical first l letters. Their first difference comes at offset
i ≥ l, i < u. Put w=u+i. On the interval [t,w) the word W has period d,
and at w it differs from the bit a distance d earlier.

For k=1,…,1+floor(l/(2d)), compare t with t+kd. Their first split now
occurs at

    v_k=w−kd, w,     at offset j=i−(k−1)d ≥ l/2.

Indeed all earlier comparisons step through equal letters of the repeated
interval. At v_k the value of W is that at w−d, opposite that at w.
The two centres match throughout, so this is another hidden partner.
The auxiliary start t+kd can lie outside [A,B), but both split dates
are below 2B. The v_k are distinct. Their charges alone give

    D(2B) ≥ l²/(4d).

Hence consecutive occurrences of that prefix on the phase are at least
l²/(4D(2B)) apart. If D(2B)=0 no such repetition is possible. In either
case its multiplicity among the N starts is at most M.

Now truncate all prefix trees at depth l. Each resulting leaf represents
at most M starts, so the sum of the shortened binary weights, **counting
each start**, is at most pM. The branching offsets now cost charges only
below B+l. The same mean argument proves (1).

## The test does not require a period

There is a stronger interpretation. Fix an auxiliary p ≥ 1, an integer m ≥ 0,
and take 2m ≤ l ≤ B. Suppose that below 2B there is no audible pair with
matching joint history of length at least m, common residue modulo p and
history starting at or after A. The same bounds hold with p on the right
replaced by

    q = p times the number of different initial m-step joint histories
        among the N starts ≤ p·2^(2m+1).

Here an initial history of start s ends at s+m. To verify this, group by
that history and the residue of s. Use words of (W,Y) in place of W.
Starting from the same C, the common prefix determines all centre bits
through the split. If no split occurs before offset u for s<u,
`window_jen` gives a contradiction. At any split between members of the
group, the assumption implies that both inputs change. The node has at
most two children, since all distinct successor pairs must give the same
XOR. This is again a binary tree.

The repetition argument also applies. Prior to w both (W,Y) and C repeat
at lag d on the relevant overlap, with C repeating through w because
C at the end is determined by the previous inputs. Shifting by any of the
listed multiples of d therefore gives the same joint history through the
new split and both inputs change there. The gap argument and (1) follow.
This stronger interpretation asks for **no** hypothesis of centre periodicity.

## What an infinite proof could use

Take H large, l=floor(H/log H), B=H−l and A fixed. If D(2H)=O(H log H)
then M=O((log H)^3). Under a centre clock, (1) forces

    D(H) ≥ (1−o(1)) H log H.

In particular, if the upper limit of D(H)/(H log H) is finite then its lower
limit must be at least 1 under a clock. If the upper limit is infinite,
the lower limit must still be at least 1/2. More locally, for each fixed
α<1 an undershoot D(H) ≤ α H log H would force

    D(2H) ≥ H^(2−α−o(1)).

This follows by solving (1) for M and using D(2H) ≥ D(2B).
The argument allows rare undershoots. It requires a very large cost close
behind each one. Checking only consecutive dyadic horizons suffices.

Under **no clock assumption**, suppose instead that for infinitely many H

    D(H) ≤ α H log H    and    D(2H) ≤ K H log H

for some fixed α<1 and fixed K. Fix any cutoff A, modulus p and
0<β<(1−α)/2, and set m=floor(β log H). If there were no audible pair as
above, (1) with q in place of p would give

    D(H) ≥ (1−2β−o(1)) H log H,

a contradiction. Thus such horizons would force audible joint matches of
at least this logarithmic depth on every fixed clock beyond every cutoff.
In particular this would prove Problem 1. A simple alternative sufficient
condition is that the ratio at dyadic H has upper limit below 1.

This strategy avoids proving repetition of a particular word or date.
The open step is an **upper** bound on the total length of actual hidden
context matches. The eastern word count alone is an upper bound on choices,
not on how often the seed can reuse a long choice. Sampling cannot settle it.

## Computation

Use the CWE file generated by M304's `splits.cpp`. RMAX=0 is sufficient
because the test uses no computed skip status. Run with assertions enabled.

```sh
out=$(mktemp -d)
c++ -O3 -std=c++17 ../splits/splits.cpp -o "$out/splits"
"$out/splits" 1048576 0 1 "$out/seed20"
c++ -O3 -std=c++17 bill.cpp -o "$out/bill"
"$out/bill" "$out/seed20.cols" 1048576 | diff -u bill.txt -
python3 -B recount-bill.py "$out/seed20.cols" bill.txt
```

The .cols SHA-256 is
`98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595`.
The [C++ scan](bill.cpp) sorts white dates by their reversed pasts of
(C,W). The best opposing match is a nearest predecessor or successor
among records with the required complementary pair, since equal prefixes
occupy intervals in sorted order. It checks all pairs directly through
4096 dates. The [independent Python scan](recount-bill.py) groups contexts
by incremental length, discarding dates without partners at the previous
length. It checks every integer column in [bill.txt](bill.txt).

For H=2^20 the total cost is 4,144,381. The mean per date is 3.952390.
The ratio to H log H drops from 0.216113 at 2^10 to 0.197619 at 2^20.
The last three columns count the smallest and largest h(s) and the
ceiling of the corresponding Kraft sum for A=0, B=H/2. The last value
45,899 bounds the period from below for a clock beginning at birth.
For an arbitrary onset T we can discard at most T unit weights. Thus
T+p ≥ 45,899. See `combined` in [Payment.lean](Payment.lean). The code
counts every marked offset still inside the horizon. Lean only needs
offsets below B, which gives at least as large a lower bound.
