# Three maps of empty events recover the starting row

R380 follow-up · PROOF-SKETCH with exhaustive local checks · [Cost of a rapid recovery](empty.md)

On an ordinary fixed physical site, record **one** when the site was
white and stays white. Record **zero** for birth, survival and death
alike. Call the resulting horizontal row of marks an *empty mask*.
The masks are aligned in physical space. The first records the
transition from the starting row to its child.

**Three consecutive empty masks determine the starting row of every
finite Rule 30 configuration.** The positions matter. The counts alone
are a different observation. The same three masks determine every
earlier finite ancestor that exists, as well as every future cell.

Even on an arbitrary bi-infinite row, three masks determine **all future
empty masks**. At most five different starting rows can yield the same
three masks. Knowing three neighbouring starting bits anywhere resolves
every ambiguity. In fact the fourth mask is locally predictable from
the three before it. Even the separate costs of `000` and `101` in
the third mask can be recovered using only three earlier marks.

## Two masks can miss a first tie

Start with either 17-site word in a white background. Both begin with one
extra black cell. Inside each of the first two child footprints every
single mark is zero. Outside each footprint every mark is one. The
absolute populations of the first three rows agree too.

| Starting word | Black populations | Accumulated black minus white |
|---|---|---|
| `11100100100100111` | 9, 15, 9, 7 | 1, 12, 9, **0** |
| `10011100111001001` | 9, 15, 9, 12 | 1, 12, 9, **10** |

The fourth height has 17+19+21+23=80 sites. The first history reaches
equality for the first time. The second misses it. Thus two masks do
not even decide this tally, with width, edges, and three population
counts given. Neither history starts at a single black cell.

## A one-site delay in either direction

Let x be the starting row. Write M(i) for the three successive marks
at site i. There are two local decoders.

* Reading from the west, x[j−4…j−1] and M(j−1), M(j), M(j+1)
  determine x[j].
* Reading from the east, x[j+1…j+5] and M(j−1), M(j), M(j+1),
  M(j+2) determine x[j].

For the first assertion the whole input lies in x[j−4…j+4]. Group
the 512 possible words by the four known bits and the nine marks.
Within every group the missing bit is constant. For the second
assertion group the 1,024 words on x[j−4…j+5] by the five known bits
and the twelve marks. The check below tests both statements exactly.
Each reading can be implemented by a fixed lookup table.

A finite nonzero row has a white tail on both sides. The first mask
itself identifies the expanded black endpoints, since the two new edge
cells are births and all sites beyond them remain white. The all-white
row has an all-one mask. Starting with the known white tail and applying
either decoder therefore recovers the row. The argument also shows
uniqueness for any prescribed left tail or prescribed right tail.
It suffices to supply four consecutive starting bits if one wants to
decode only to their east, or five if only to their west.

One site of look-ahead cannot be removed, even if the **whole** known
side of the starting row and all marks up to and including site j are
supplied. Number the displayed bits 0 to 9. Extend both members of a
pair by the same exterior bits on each side.

| Reading | j | First word | Second word | Marks agree on |
|---|---:|---|---|---|
| From west | 6 | `0001010011` | `0001011010` | All i ≤ 6 |
| From east | 3 | `0000100000` | `0011100000` | All i ≥ 3 |

In both cases the bit at j differs. The check covers centres 3 through
6. Elsewhere on the claimed side agreement follows from the radius-three
dependence and equality of all starting bits strictly on that side.

## Without any anchor

For arbitrary infinite rows x and z with equal three-mask records,
one of the following holds.

1. They are equal.
2. They are two different shifts of the repeating word `11100`.
3. Both rows have no adjacent black cells and their children are equal.

In case 2 the child is a shift of the same wave, and every empty
mask vanishes. In case 3 every initial black site survives since its
western neighbour is white. A site therefore has a white child exactly
when the empty mark is one. Both children are the complement of the
first mask. This proves equality of all subsequent masks in every case.

Here is a finite proof of the classification. A state is the pair of
six-bit starting windows at the same position in x and z. Appending
one bit to each makes seven-bit windows. Allow a step, dropping the
two oldest bits, precisely when the three marks at the common central
site agree. Every pair of infinite rows under consideration gives a
path extending indefinitely in both directions. Repeatedly drop sources
and sinks and their incident edges. Such a path survives each deletion.

The check below enumerates all 128² pairs of seven-bit windows. At
stability the surviving 168 edges split into three disjoint classes,
with no edge between classes.

| States | Edges | Description |
|---:|---:|---|
| 64 | 128 | Equal windows |
| 20 | 20 | Distinct phases of `11100`, each edge advances both by one |
| 16 | 20 | Both windows avoid `11` and their black sites are disjoint |

A path must stay in a single class. This gives the three alternatives.
In either unequal class no three consecutive bits agree between the
two rows. Thus any three known consecutive starting bits suffice to
distinguish all candidates. Two cannot suffice universally, since two
phases of `11100` can both begin with `11` and give identical masks
forever.

To count the candidates, notice that two with the same six-bit window
anywhere must agree everywhere. In the wave class there are five
possible phases and all five have the same masks. In the last class
each fixed six-bit window can be paired with at most two distinct
other windows. The only ones with two partners are `001001`, `010010`
and `100100`. Consequently if three distinct candidates occur outside
the wave class, at every position each of their six-bit windows must
be among these three. They are the three shifts of periodic `100`.
All three do give the same masks because each maps to all black.
This also proves sharpness of the bounds five overall and three
outside the wave class.

## Evolution using empty masks alone

Write E₀, E₁, E₂ for the three masks, in time order. Then E₃(i)
depends only on these three masks on the eight consecutive sites
**i−5 through i+2**. This gives a closed evolution rule for the observed
empty events. It applies repeatedly on any legal input, even with no
knowledge of the starting bits.

For a finite proof, group all 16,384 starting words of length 14 on
[i−8,i+5] by their three-mask observations on that interval of eight
sites. These 14 bits suffice for all the observations and for E₃(i).
Exactly 3,466 groups occur, of which 875 give one. Every group has
a unique answer. The table gives two witnesses that neither endpoint
of the interval can be discarded. Number each word from 0 and
continue the two members with identical arbitrary bits on each side.

| Omitted endpoint | i | First word | Second word | Three masks agree on | E₃(i) |
|---|---:|---|---|---|---|
| i−5 | 7 | `001110000010` | `000010000010` | All j ≥ i−4 | 0, 1 |
| i+2 | 5 | `0011011010` | `0011010001` | All j ≤ i+1 | 1, 0 |

As above, the radius-three cones extending past the checked centres
on the side of agreement see identical bits. This proves sharpness
even when the opposite end of the observation interval is unbounded.

The charge of E₂(i) in the [companion identity](empty.md) has a
particularly small rule. A zero mark has charge zero. For a one mark
the parent triple is `000` (charge three) exactly when

    E₁(i−1) = 1   or   both E₀(i−2) = 0 and E₁(i) = 0.

Otherwise it is `101` (charge one). The 512 possible starting words
on [i−5,i+3] verify this directly. Thus the three masks determine the
charge of the third transition and of every later transition locally,
without finding the row of black cells.

## A consequence for the founder's event words

PROOF-SKETCH. In **every seven consecutive physical columns** of the
single-seed evolution, at least one record of empty interruptions is
not eventually periodic. The indicators alone suffice. This does not
identify the centre or claim that seven is sharp.

Suppose the seven indicator streams are eventually periodic. Use their
common period after their common start, numbering the sites 0 through 6.
At each tick keep the six actual bits on sites 1 through 6 and the phase.
The rule gives the next bits on sites 2 through 5. If bit 6 is black
its next value is the complement of bit 5. If white its next value is
the complement of the current empty mark at 6. Thus we have the next
bits on 2 through 6. Use the decoder reading from the east, now at the
next tick with j=1. Its marks on 0 through 3 for the next three transitions
are known from the phase. This recovers the missing next bit at 1.

For a common period p this is a deterministic update on at most
64p states. The six actual columns would eventually repeat together,
contradicting [Jen's theorem in the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/22e8f1f/lean/Ruliology/CellularAutomata/Rule30Jen.lean).
The argument uses the five-bit eastern decoder checked below, separately
from the western decoder in the Lean file.

## A sparse record of any ancestry leading to a rapid tie

Use the coordinates and the charge K of [the companion argument](empty.md).
There are h≥3 transitions of the growing suffix. Each empty mark costs
at least one. Sum over all h−2 consecutive triples of transitions.
Each mark is counted at most three times, so one triple has at most

    m = floor(3K / (h−2))

marks. If K has only an upper bound, use that bound instead. Record the
triple's start t and the locations of its marks among the three
child suffixes. All
unmarked sites inside those suffixes have mark zero.

In physical coordinates, if the starting suffix occupies [a,b],
the three child suffixes occupy [a−1,b+1], [a−2,b+2], [a−3,b+3].
The eastern decoder begins with the white tail beyond b. Of all
required marks on [a−1,b+2], the only one outside the recorded
suffixes is E₀(b+2), which is one in the white exterior. Thus the
decoder recovers the entire suffix from east to west without any
assumption about the unknown western context. From its eastern
endpoint, invert Rule 30 successively as in [section 3](empty.md#3-a-record-that-reconstructs-every-earlier-suffix).
There is no multiplication of the candidate count by the number of
earlier dates. Each earlier suffix, as long as it has positive width,
is uniquely forced if it exists.

The largest available triple spans at most n=3(W+2h−2) sites in total.
Thus an upper bound on candidate starting suffixes is

    (h−2) Σ_{i=0}^{min(m,n)} binomial(n,i).

At the [R374 test height](../watch/ancestry.md), h=786 and W=20,859,300.
The charge bound gives m=160,203 and n=62,582,610. Weight the binomial
sum by powers of 1/512. It is at most 512^m (513/512)^n. Since
513^355 < 2·512^355, the candidate count is **less than 2^1,618,127**.
This strengthens the five-window encoding in the companion argument.
It is a restriction on every permissible history at this rapid-recovery
target. No randomness of the seed, or guarantee that the actual single
founder avoids such a class, follows from sparsity.

## Reproducible checks

Python 3.10 or newer with assertions enabled. Bits are encoded from
west to east, with the last bit in the low place.

```python
def step(x):
    return (x>>2) ^ ((x>>1)|x)

def mark(w):
    # The middle three bits of a seven-, five-, then three-bit word.
    x, y, z = w, step(w), step(step(w))
    return tuple(((v>>k)&7) in (0,5) for v,k in ((x,2),(y,1),(z,0)))

def record(x,n):
    # Centres 3 through n-4 of an n-bit starting word.
    return tuple(mark((x>>i)&127) for i in reversed(range(n-6)))

for n,west in ((9,True),(10,False)):
    seen = {}
    for x in range(1<<n):
        known = x>>(n-4) if west else x&31
        target = (x>>(n-5 if west else 5))&1
        assert seen.setdefault((known,record(x,n)),target)==target

for a,b,j in [('0001010011','0001011010',6),('0000100000','0011100000',3)]:
    assert a[j]!=b[j] and record(int(a,2),10)==record(int(b,2),10)
    assert (a[:j]==b[:j]) if j==6 else (a[j+1:]==b[j+1:])

def fourth(w,i,n):
    return ((step(step(step(w)))>>(n-i-5))&7) in (0,5)

seen = {}
for x in range(1<<14):
    y = fourth(x,8,14)
    assert seen.setdefault(record(x,14),y)==y
assert (len(seen),sum(seen.values()))==(3466,875)

for a,b,i,y in [('001110000010','000010000010',7,0),
                ('0011011010','0011010001',5,1)]:
    n = len(a)
    assert record(int(a,2),n)==record(int(b,2),n)
    assert (a[-6:]==b[-6:]) if i==7 else (a[:6]==b[:6])
    assert fourth(int(a,2),i,n)==y and fourth(int(b,2),i,n)!=y

for x in range(512):
    a,b,c = record(x,9)
    if c[2]:
        assert (step(step(x))&7==0)==(b[1] or not (a[0] or c[1]))

edges = {((x>>1,y>>1),(x&63,y&63)) for x in range(128)
         for y in range(128) if mark(x)==mark(y)}
while True:
    states = {a for a,b in edges} & {b for a,b in edges}
    kept = {(a,b) for a,b in edges if a in states and b in states}
    if edges==kept:
        break
    edges = kept
diag = {(x,x) for x in range(64)}
phases = [int(('11100'*3)[i:i+6],2) for i in range(5)]
wave = {(x,y) for x in phases for y in phases if x!=y}
other = states - diag - wave
classes = [diag,wave,other]
assert states==set.union(*classes)
assert [len(c) for c in classes]==[64,20,16]
assert len(edges)==168
assert [sum(a in c and b in c for a,b in edges) for c in classes]==[128,20,20]
for a,b in edges:
    if a in wave:
        assert b==tuple(phases[(phases.index(x)+1)%5] for x in a)
for x,y in other:
    assert not (x&(x>>1) or y&(y>>1) or x&y)
assert all((x&7)!=(y&7) for x,y in wave|other)
counts = {x:sum(a==x for a,b in other) for x in range(64)}
assert max(counts.values())==2
assert {x for x in counts if counts[x]==2}=={9,18,36}

for pattern,b3,d3 in [('11100100100100111',7,0),('10011100111001001',12,10)]:
    x = int(pattern,2)
    population = 0
    for t in range(4):
        width = len(pattern)+2*t
        y = x ^ ((x<<1)|(x<<2))
        if t<2:
            assert (y|(x<<1))==(1<<(width+2))-1
        assert x.bit_count()==[9,15,9,b3][t]
        population+=x.bit_count()
        assert 2*population-(t+1)*(len(pattern)+t)==[1,12,9,d3][t]
        x = y

h,W,K = 786,20859300,41866548
m,n = 3*K//(h-2), 3*(W+2*h-2)
assert (m,n)==(160203,62582610)
assert 513**355 < 2*512**355 and h-2 < 2**10
assert 10+9*m+(n+354)//355==1618127
```
