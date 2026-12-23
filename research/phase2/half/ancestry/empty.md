# A rapid return to equality forces long waves in its ancestry

R380 follow-up · PROOF-SKETCH with finite integer certificates · [R374 target](../watch/ancestry.md)

A tie near the fastest possible recovery from a white lead would require
extensive order. At the R374 test height, over **60% of all length-256
windows** in the affected suffixes during the recovery must be pieces of
the repeating word `11100`. At least one of the intervening rows must
have so few departures from that wave that it specifies the starting
suffix in under **2.34 million bits** instead of its 20.86 million sites.
The same record recovers any earlier suffix on this ancestry, however far
back it goes. The number of histories is bounded absolutely, without a
random-row hypothesis. Using the [three-mask decoder](masks.md)
lowers this further to under **1.62 million bits**.

The price is the required speed of recovery. The argument is informative
when the required gain is close to one fifth of the affected area.
An eventual crossing near the smooth western forecast can be much slower.
Also, the single founder itself has a very short description. Sparse
possibilities alone cannot show that it misses the target.

## Coordinates and quantities

Start at the last counted row and hold a cut fixed in distance from the
western edge. The suffixes x₀ through xₕ have widths Wₜ = W+2t, end
in black and have two white exterior cells on the right. On each row
index the suffix locally from 0. Negative indices read the actual
western context, including the white background if necessary. Then

    xₜ₊₁[j] = xₜ[j−2] XOR (xₜ[j−1] OR xₜ[j]).

Write Bₜ for the black population of this suffix and sₜ = 2Bₜ−Wₜ.
The new h suffixes have total area A = h(W+h+1) and total signed
margin S = s₁+⋯+sₕ. Put Δ = A−5S. To test a tie, S is determined by
the earlier accumulated tally and the western contribution during
the h new rows. An upper bound for Δ also suffices in what follows.

The R374 instance takes h=786, W=20,859,300, B₀=10,430,468 and
S=3,274,975,542. Thus A=16,396,028,382 and Δ=21,150,672.
The required S is for **any** successful replacement with this cut and
prior tally. The real seed did not tie at that height.

## 1. Empty events have an exact cost

A physical site is empty on the transition if both its parent at the
same site and its child are white. Thus the two possibilities are
`000` and `101`. Give the former cost three and the latter cost one.
Let K be the sum of these costs on the h transitions, counting precisely
the sites of each child suffix. In the moving coordinates the parent at
the same site as child j is j−1. This includes one parent site immediately
west of the cut and one outside the old eastern edge.

Let q(00), q(01), q(10), q(11) be 2, 0, 1, −2 in that order.
For each triple abc giving child y, the eight cases verify

    3c + 2y + 3[abc=000] + [abc=101] + q(bc) − q(ab) = 3.

This is a local form of the birth, survival and empty accounting in
[the population study](../../population/README.md). Summing j from 0
to Wₜ+1 cancels the internal q terms. The final two parents are exterior
zeros, so the eastern q is 2. Write qₜ for q on parent positions −2,−1.
With Kₜ the charge on this transition,

    3Bₜ + 2Bₜ₊₁ + Kₜ = 3Wₜ₊₁ + qₜ − 2.
    2K = Δ + 6(Bₕ−B₀) + 2 Σₜ(qₜ−2) ≤ Δ + 6(W+2h−B₀).

At the test height, K ≤ **41,866,548**. Thus at most 0.256% of the
new sites can be empty events. This is a necessary condition on the
entire stretch of recovery. For the full founder pyramid a separate
exact formula follows by taking W=1, B₀=1 and qₜ=2. If Aₙ denotes
the total black population in N rows starting with the founder, take
h=N−1. Then

    K − 3Bₙ₋₁ + 5Aₙ = 3N² − 1.

In particular a tie requires K − 3Bₙ₋₁ = N²/2 − 1. This identity alone
is another description of a tie.

## 2. Count the departures from the travelling wave

A good five-bit window is one of the five rotations of `11100`.
Their four-bit prefixes are distinct, so each next good window
continues the same wave. This is the wave in the
[three active columns study](../../population/events/neighbours.md).
The counting argument below needs only the truth table.

Across the **parent** suffixes t=0 through h−1 let D count the bad
five-bit windows wholly in the suffix, and U count the bad ones whose
immediately preceding five-bit window is wholly in the suffix and good.
The following estimates hold for all widths.

    D  ≤ 2Δ + 8W − 3s₀ + 40h
    20U ≤ 5Δ + 19W − 4s₀ + 110h.

For each length L≥5 the number of length-L windows which fail to be
wave segments is at most D+(L−5)U. Indeed either the first five letters
are bad or some later five letters are the first failure after a good
window. Such a transition can be the first failure for at most L−5
starts. With W≥L the total number of windows is h(W+h−L).

At the test height D≤209,202,276 and U≤25,107,998. These are counts
of windows across rows, with overlap.

| Length | Windows tested by the bound | Guaranteed wave windows | Guaranteed fraction |
|---:|---:|---:|---:|
| 5 | 16,396,023,666 | 16,186,821,390 | 98.72% |
| 64 | 16,395,977,292 | 14,705,403,134 | 89.68% |
| 128 | 16,395,926,988 | 13,098,440,958 | 79.88% |
| 256 | 16,395,826,380 | 9,884,516,606 | 60.28% |
| 512 | 16,395,625,164 | 3,456,667,902 | 21.08% |

The fractions are rounded down. For a general recovery with h≤W,
h growing and Δ≤cW for a fixed c≥0, both D and U are O_c(W). Thus
a fraction tending to one of the windows of any length o(h) must
be wave segments. Even at a sufficiently small positive multiple
of h, a positive fraction of all windows is forced.

### Verification of the two inequalities

Take the seven parent bits ending at position j in western-to-eastern
order, and encode them as w in binary, the newest bit at the low end.
Let X be its last five bits, Y the five child bits ending at j,
a the first six parent bits, b the last six. Define d to mark a bad X
and u to mark a bad X preceded by a good window.

The certificate below gives nonnegative functions P on five bits and
Q on six bits. For the two rows of parameters it verifies at every w

    cost + e(10y−6) ≤ P(X) − P(Y) + Q(a) − Q(b)
    P(X) ≤ m − r(2c−1),    0 ≤ Q ≤ g,

where c and y are the last bits of X and Y respectively.

| Cost | e | m | r | g |
|---|---:|---:|---:|---:|
| d | 2 | 8 | 3 | 18 |
| 20u | 5 | 19 | 4 | 64 |

For a transition sum over j=0,…,Wₜ+1. This includes all internally
counted windows plus extra nonnegative costs. The Q terms leave at
most g. The two P(X) terms ending past the parent suffix add at most
2(m+r). Every remaining P(X) cancels with a P(Y) at the preceding
transition except on the first parent row, whose sum is at most
mW−rs₀. The last negative P terms may be discarded. Finally,
the sum of 10y−6 is 5S−A. This proves the two claimed bounds.
The potentials were found by integer linear optimisation. All checks
below use ordinary integers.

## 3. A record that reconstructs every earlier suffix

Some parent row t<h has at most m=⌊(2Δ+8W−3s₀+40h)/h⌋ bad windows.
For W≥5, record t, the first four bits, the bad-window positions and
one bit at each bad position. At each good position the preceding
four bits admit at most one good next bit. This recovers all of xₜ.

To recover xₜ₋₁, begin at its two exterior zeros. From right to left
for j=Wₜ−1 down to 2 compute

    xₜ₋₁[j−2] = xₜ[j] XOR (xₜ₋₁[j−1] OR xₜ₋₁[j]).

This uniquely determines the entire previous suffix. The remaining
two output bits are consistency checks with the western context.
Repeat for any number of earlier steps with positive suffix width.
An impossible reconstruction can only reduce the count.

Consequently at most

    16 h Σ_{i=0}^m binomial(W+2h−6,i) 2^i

starting suffixes can achieve the required S, with the sum truncated
at W+2h−6. There is **no branching factor for the number of generations
traced back**. In the regime Δ≤cW, h≤W, h growing, m=O_c(W/h), so by
the elementary binomial bound this takes O_c(W log h / h) bits. For
example, majorise the sum by h^m (1+2/h)^(W+2h−6) when h≥1.

For R374, m=266,160. Weight the sum by (1/128)^i to bound it by
128^m (65/64)^(W+2h−6). Since 65^44 < 2·64^44, the whole count is
less than 2^2,337,245. This is an upper bound on the number of candidates,
not a probability for the seed.

A useful distinction follows. Knowing that the origin is a single bit
already gives an even shorter algorithmic description. What the bound
demands specifically is a short description **by departures from this
particular five-phase travelling wave**, on one of the specified rows.

## Integer replay

Run with Python 3.10 or newer and assertions enabled.

```python
q = [2, 0, 1, -2]
def tick(x):
    return (x >> 2) ^ ((x >> 1) | x)

for x in range(8):
    assert 3*(x&1) + 2*(tick(x)&1) + 3*(x==0) + (x==5) + q[x%4] - q[x>>1] == 3

good = {int(('11100'*2)[i:i+5], 2) for i in range(5)}
assert len({x>>1 for x in good}) == 5
def check(mark, e, m, r, g, P, Q):
    assert len(P)==32 and len(Q)==64 and min(P+Q)>=0 and max(Q)<=g
    for w in range(128):
        X, Y = w%32, tick(w)%32
        d = int(X not in good)
        u = d * int((w>>1)%32 in good)
        cost = d if mark=='D' else 20*u
        assert P[X] <= m-r*(2*(X&1)-1)
        assert cost + e*(10*(Y&1)-6) <= P[X]-P[Y]+Q[w>>1]-Q[w%64]
    return 2*(m+r)+g

assert check('D', 2, 8, 3, 18,
    [0,5,11,5,11,3,10,0,4,5,10,2,11,3,11,0,
     8,5,11,5,11,0,10,1,2,5,11,1,11,0,6,0],
    [18,9,6,0,7,10,10,1,10,3,7,0,8,13,13,0,
     18,5,5,0,8,7,10,1,10,4,10,0,11,13,13,4,
     18,9,6,0,7,7,10,1,12,3,8,0,9,13,13,0,
     18,6,5,0,7,10,10,1,13,3,10,0,11,13,13,0]) == 40

assert check('U', 5, 19, 4, 64,
    [0,10,22,15,23,4,23,0,23,15,8,0,19,15,19,0,
     23,3,23,15,23,3,4,0,3,15,2,3,23,0,0,0],
    [59,39,26,19,10,37,48,26,34,5,10,2,32,55,56,17,
     64,8,7,0,10,31,33,30,34,24,22,23,44,43,44,44,
     52,39,7,0,10,22,33,30,40,5,7,8,29,55,56,37,
     64,5,7,19,10,32,34,30,34,24,22,22,44,50,51,21]) == 110

h,W,B,S = 786,20859300,10430468,3274975542
A,s = h*(W+h+1),2*B-W
delta = A-5*S
assert (delta+6*(W+2*h-B))//2 == 41866548
D,U = 2*delta+8*W-3*s+40*h,(5*delta+19*W-4*s+110*h)//20
assert (D,U)==(209202276,25107998)
for L in (5,64,128,256,512):
    total = h*(W+h-L)
    waves = total-D-(L-5)*U
    print(L, total, waves, waves*10000//total)
assert 65**44 < 2*64**44 and 16*h < 2**14
assert 14+7*(D//h)+(W+2*h-6+43)//44 == 2337245

# Test all black-ended words of lengths 1 through 9 and every nonempty suffix.
for width in range(1,10):
    for row in range(1,1<<width,2):
        if row.bit_length()!=width:
            continue
        for W in range(1,width+1):
            x = row
            B = (row & ((1<<W)-1)).bit_count()
            K=A=S=D=U=Q=0
            for h in range(1,13):
                a=W+2*h
                A+=a
                for j in range(a):
                    k=((x<<2)>>(a-1-j))%8
                    K+=3*(k==0)+(k==5)
                    if 4<=j<a-2:
                        d=((x>>(a-3-j))%32) not in good
                        D+=d
                        U+=d and j>=5 and ((x>>(a-2-j))%32) in good
                Q+=q[(x>>(a-2))%4]-2
                x=x^((x<<1)|(x<<2))
                b=(x&((1<<a)-1)).bit_count()
                S+=2*b-a
                assert 2*K==A-5*S+6*(b-B)+2*Q
                assert D<=2*(A-5*S)+8*W-3*(2*B-W)+40*h
                assert 20*U<=5*(A-5*S)+19*W-4*(2*B-W)+110*h
                if width==1:
                    assert K-3*b+5*(1+(S+A)//2)==3*(h+1)**2-1
```
