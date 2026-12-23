# What would overturn the forecast?

R376–378 · [Result and figure](README.md) · [Original prediction](design.md)

## The moving cut

Fix the first N rows, where N is divisible by 256. In each block of 256 rows
choose one prefix of w wheels already on their final cycles at the beginning
of that block. Allow w=0. For the bounds below only w below two billion is
needed. Its labels all repeat after 32 ticks. Even choosing a different
width for every block, the exact western contribution in that block is
256 M(w), independently of phase. Write Q(N) for the sum of these terms
and R(N) for the actual accumulated margin of all remaining cells.

    D(N) = Q(N) + R(N)

This is exact. We need a settled prefix, so the cut cannot extend past the
actual front. It can lie behind the front. At each block start t take all
nonnegative integer widths satisfying

    |w − floor(75685 t / 100000)| ≤ 128 + k ceil(√t).

The centre speed here is a refinement for the sensitivity check. The two
reported ratios of wheel index to settling time are about 0.756854 and
0.756836. The fixed term accommodates the early edge and block convention.
Square-root growth is a test range, with no asserted asymptotic law.

[Computed for the reported branch](bounds.txt) and [either branch](either.txt).
The duration of the two runs is 6,875,000 and 10,000,000 blocks respectively.
Even allowing an independent choice of branch in each block gives the following
outward bounds, in cells.

| k | Lower bound for Q at 1.76 billion rows | Upper bound for Q at 2.56 billion rows |
|---:|---:|---:|
| 1 | 163,039,183,392 | −364,215,375,152 |
| 2 | 151,419,301,936 | −345,667,129,936 |
| 4 | 134,610,870,896 | −319,195,948,640 |
| 8 | 110,609,314,512 | −281,487,470,512 |

Thus for k=8, black can fail to lead at the first height only if the cut
condition fails or the omitted part favours white by at least 62.846 cells
per row on average. At the second height the analogous requirement on black
is at least 109.956 cells per row (rounded down). Allowing 60 either way gives
the simpler bounds in the report by subtracting 60N from each winning margin.
The remainder hypothesis is on the **cumulative** total at two endpoints,
with no per-row or per-block limit.

In the earlier 65,536 blocks, the actual certified widths use k at most 2.826
and max |R(N)|/N over block ends was 3.4296875. The time of largest required
k was 95,232. At the final block R was +916,266. The actual widths came
from the earlier [32-tick recurrence check](../tally/bands.cpp) independently
of the tube. These are finite observations. They do not bound later errors.

## What was checked

1. [seed.py](seed.py) produces the first 87,868 periodic labels with phase
   zero in the low bit. Bits represent cells 0 through w−1, westernmost
   first. Truncating above that cannot affect them. A return after 32 ticks
   certifies permanent repetition of that prefix. [strip.cpp](strip.cpp)
   repeats all labels to 64 bits. With L a circular one-bit left shift, solve
   c = L(a XOR b) XOR ((NOT L(b)) AND L(c)) by doubling the length of
   the substitution each pass. For b nonzero a full circle kills the unknown.
   Each computed label is checked against the defining recurrence. At white
   wheels check the supplied phases against it too. The scan matches **all**
   early labels and three R371/R374 western counts. It records all changes
   of sign of I ignoring zeros, plus the initial positive sign. The M change
   log in the CSV is deliberately thinned. The first scan uses units of 1/64.
2. [bounds.cpp](bounds.cpp) replays through width two billion with 32-bit
   linear prefix XOR, correcting the initial bits for the wrap around the
   cycle. It checks the recurrence at every wheel, the five sign transitions
   and the extremal I values after width 24 million. Its raw units for M and
   I are 1/32. On the alternate continuation I crosses back at 1,503,101,020
   instead of 1,509,772,168. There is no further phase choice up to two
   billion on either path. At the intermediate frozen white, the two tested
   labels exhaust the possibilities because their first bits are opposite
   and each fixes the rest.
3. For each bin of 4,096 widths the replay stores the smallest and largest
   exact 32 M(w) among **all** widths in the bin, optionally including both
   branches. At each block take extrema over all bins touching its allowed
   interval, including both boundary bins in full. Multiply by eight to
   count 256 rows, then sum. Enlarging the interval this way can only weaken
   the bounds. No independence, monotonicity of the actual frontier or
   distribution of phase is assumed. The bounds apply to every admissible
   sequence of settled cuts.
4. [Comparison](compare.txt) uses the existing R371 bands and the read-only
   R374 census. The latter hash covers only the raw counts through 31,722,496.
   [Time controls](time.py) use disjoint local windows at the same phase.
   The figure connects every 2²⁰th width with the I sign changes added.
   Its purpose is to distinguish a change of leader inside the period from
   one coinciding with the doubling.

## Replay from this directory

Use Python with NumPy, C++20 with assertions, and a little-endian host.
The two final checks alone require the earlier population archives.
For the final C++ source the default invocation is the original calculation
and the optional switch also takes the other branch.

```sh
set -e
out=$(mktemp -d)
python3 seed.py > "$out/early"
c++ -std=c++20 -O3 -Wall -Wextra -Werror strip.cpp -o "$out/strip"
c++ -std=c++20 -O3 -Wall -Wextra -Werror bounds.cpp -o "$out/bounds"
"$out/strip" 2147483648 < "$out/early" > "$out/scan.csv"
"$out/bounds" < "$out/early" > "$out/bounds.txt"
"$out/bounds" --either < "$out/early" > "$out/either.txt"
cmp bounds.txt "$out/bounds.txt"
cmp either.txt "$out/either.txt"
python3 figure.py "$out/scan.csv" > "$out/forecast.svg"
cmp forecast.svg "$out/forecast.svg"
python3 time.py "$BANDS" > "$out/time.txt"
cmp time.txt "$out/time.txt"
python3 compare.py "$out/scan.csv" "$BANDS" "$CENSUS" > "$out/compare.txt"
cmp compare.txt "$out/compare.txt"
```

SHA-256

    72ff4473c899d11c4224244fd1641b7a42108cd0971befaf6117d5139bb355c1  early
    ad83fbf4c5f9f9ef922855fc0bea613a03e9b560cc9db29dadec69d58ac5df7d  scan.csv
    7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d  bands.bin
    d8905b94648b22773c64df6249b7d04db485fb9c0a99b20638ff909d2523f61b  census prefix
