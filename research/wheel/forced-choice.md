# Can the forced choice keep the other 127 cells white?

**R243 at W1, R246–R249. Still open for arbitrary prefixes.** For every prefix through
19 choices the answer is **no**. A black cell is already fixed within the first 21 cells
of the next block, long before the order has any say. For arbitrary lengths we have a
necessary consequence of a white tail. **Switch just one later order. Somewhere in the
switched history an entire black half-line must turn white in one tick.** This gives
a test involving one white per row and a link to [every k](../m29/every-k-chain.md).

The finite census is COMPUTED. The general implications are Lean checked, recorded as
PROOF-SKETCH pending independent review. None assumes a physical east, a particular
earlier history or descent from the single seed. This is one family of proposed
alternating centres, not a decision of period two.

## What is being forced?

Read [the paired wheels](swap-choices.md#a-harder-pair-with-real-eastern-witnesses).
X is the gap word `3555`, Y is X followed by `355555`. Each gap g gives one white
then 2g−1 black ticks at the site immediately west of the centre. Write 0 for XY and
1 for YX. Both take 128 ticks. These are **time** words. We infer a **spatial** row.

Number depths westwards from zero at that site. Write C(j,t) for its analogue at depth j
and tick t. The trace at depth zero is our chosen sequence of words. The alternating-centre
hypothesis lets us use the zero boundary C(−1,t) = 0. Rule 30 solved sideways gives

    C(j+1,t) = C(j,t+1) XOR (C(j,t) OR C(j−1,t)).
    x(j)     = C(j,0).

Bit x(j) depends only on ticks 0 through j. The two choices first differ at offset 78,
then at 82, 88 and 92. Given n previous choices, exactly one next order makes the
**probe** x(128n+78) white. Take XY if it does that, otherwise YX. Repeat forever.
[WheelForced](WheelForced.lean) proves this always works and is unique
(`force_spec`, `forced_unique`). It places no direct condition on the other 127 cells.

Why insist on **every** starting prefix? A finite western row could have its last black
arbitrarily far out. Past it, the schedule would have to follow this unique continuation.
Conversely, any continuation with all other cells white from some block onwards and all
its probes white there gives a finite start. This is `question_iff`. Testing just the path
forced from the empty prefix misses the quantifier that matters.

## What happened in the first twenty blocks?

**COMPUTED.** We tested both next orders after all 1,048,575 prefixes of length 0 through
19. Each row below summarises all prefixes of that length, with offsets starting at zero.

| Prior choices | Prefixes | Latest first black | Least black count after forcing | Smallest last black offset, either order |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 60 | 126 |
| 5 | 32 | 4 | 55 | 122 |
| 11 | 2,048 | 10 | 46 | 119 |
| 16 | 65,536 | 17 | 41 | 113 |
| 18 | 262,144 | 15 | 36 | 113 |
| 19 | 524,288 | 20 | 37 | 109 |

The [full table](data/forced-cuts.csv) counts the new choice in its first column and
reports last offset **plus one** as `min_last_width`. In every block tested there is
a black in 0–20 and another in 109–127 for either order. The forced order has at least
36 black cells. The exact minimum western width for 20 blocks is 19·128+110 = 2,542.
This is a finite bound. Neither the number 21 nor the count 36 is proposed as a
universal constant. The [direct reconstruction](forced_blocks.py) and the
[diagonal scan](forced_cuts.cpp) agree on all twelve overlapping levels.

## A counterexample would have to turn a black half-line white

**Lean checked.** Let a be the forced continuation from block n. Suppose every x(j)
from u = 128n on is white. Choose any k ≥ n with n+k ≥ 6. Make b by switching just
choice k in a, leaving every other choice, including the future, untouched.
There is no requirement to force b. Put T = 128k and d = T+78.

[WheelCollapse](WheelCollapse.lean), `ray_collapse`, gives a tick s satisfying

    64(k−n)+39 ≤ s < 128k
    C_b(j,s)   = black   for every j ≥ u+s+2
    C_b(j,s+1) = white   for every j ≥ u+s+1.

This must happen for **each** such switch. The tick s may depend on k. In particular
k = n ≥ 3 gives 39 ≤ s < 128n. Switching ten blocks later gives s ≥ 679.
The infinite row is the reconstructed alternative b. We never assume that b comes
from a finite western row.

### Why this has to happen

1. In a the white exterior starts at u+t at time t, since information moves at most
   one cell per tick. In b the exterior starts out with a black at d. The switch flips
   that bit, and the earlier bits stay fixed.
2. At time T the two rows coincide at all depths j ≥ 757. To see this, restart the
   trace at T. The switch is now the very first choice. [WheelFirstErase](WheelFirstErase.lean)
   checks all 64 possibilities for the following six choices. The two adjacent
   reconstructed columns at depths 756 and 757 agree through tick 92. Only the
   first 850 ticks are needed for this comparison. At ticks ≥ 93 the traces already
   agree forever, so the sideways rule makes every column agree there too. Two
   equal complete columns propagate equality to all greater depths. This proves
   `first_erased` and the shifted statement `at_boundary`. Since u+T ≥ 757, the
   exterior of b is clear by time T.
3. Take the first tick s+1 when b has a clear exterior. Write v = u+s. To produce
   white at j+1, the previous row must satisfy
   `C_b(j+2,s) = C_b(j+1,s) OR C_b(j,s)` for every j ≥ v. Two starting whites would
   make the previous exterior entirely white. At least one of the first two cells
   must therefore be black. The OR recurrence makes **every** cell from v+2 black.
4. The switch cannot affect any point with j+t < d. Both starting cells would still
   be white if u+2s+1 < d. Since u and d are even, u+2s ≥ d. This is the lower bound.

This is the black-tailed preimage mechanism of [M36](../../archive/ledgers/CHAT-LEDGER.2.md#L429)
with a time window and a location forced by the pair of words. It explains the obstacle
to simply moving an erasure back in time. A whole black exterior really can turn white
under Rule 30. Even the local predecessor exists, since repeating `001` gives all
black and then all white. The open issue is compatibility with these particular traces.

### A finite test

Take any inclusive endpoint N ≥ u+2T+2. For every candidate tick s in the window above,
look in b for **one white anywhere** between depths u+s+2 and N−s inclusive. If each
row has one, then a has a black at some depth u through N outside the probe positions.
Only ticks 0 through N of the trace can enter the test. This is `other_of_whites`.
The proof of `finite_collapse` carries the same argument inside a triangle, with
the far end moving in by one cell per tick.

For example, after 20 arbitrary choices take k = n = 20 and N = 7,682. A hypothetical
all-white interval 2,560–7,682 would require a solid black band in the switched row
at some s from 39 through 2,559. The band starts at 2,562+s and ends at 7,682−s.
This illustrates the test outside the census. No pass at that length is assumed.

### Two further tests

- [One diagonal](WheelForced.lean), `other_of_cut`. At a black cell (j,t), either
  (j+2,t) is black or (j+1,t+1) is black. Both moves increase j+t by two and never
  decrease j−t. From the switched black at d, every diagonal j+t = d+2r therefore
  contains a black with j−t ≥ d. On **one** such finite segment it suffices that
  every b-black is also a-black. Its ancestor in a lies between d and d+2r.
  The probes are white, so this ancestor is a different bit. Here even the
  continuation after k may differ. A white tail requires a b-only black on
  **every** segment (`required_disagreement`).
- [Latest discrepancy](WheelDrop.lean), `drop_hits`. Scan the two adjacent columns
  j−1,j. If their last discrepancy at time t disappears on moving to j,j+1, both
  histories have black at (j,t). Only that colour can mask the old difference.
  Each starting row has a black in [j−t,j+t]. A drop with j−t ≥ u settles the
  question for this prefix. Beyond the reach of a finite row the last discrepancy
  instead persists (`last_forever`).

## How much of the beginning disappears?

**COMPUTED.** A different scan follows diagonals z = t+j. For j ≥ 0 put
D(j,z) = C(j,z−j) where z ≥ j, with the wall identically white. Then

    D(j+1,z) = D(j,z) XOR (D(j,z−1) OR D(j−1,z−2)).

So the last two diagonals at a block boundary, together with the future trace,
determine every later diagonal. Once both agree across a switch, every common
extension works. The number of cells in these diagonals grows with z.

| Choice switched, counted from zero | First completed block count with all pairs joined | Pairs still apart one block earlier |
|---:|---:|---:|
| 0 | 6 | 9 |
| 1 | 14 | 96 |
| 2 | 23 | 92 |

The [20-block scan](data/forced-cuts.csv) left 8,952 pairs for choice 2. The independent
[64-bit implementation](resolve_third.cpp) checks the [same counts](data/third-cut.csv)
from 4 through 20 blocks. It splits only pairs still apart. After 21, 22 and 23 blocks
the counts are 1,112, 92 and 0. At the last step all 184 children join.
The pair `1100111111010010011011` and `1110111111010010011011` reads left to right
in time. Append the same 0 or the same 1. In either case direct reconstruction and
forward replay give the last differing starting bit at depth 2,828, offset 12 in
block 23. The tempting progression 6, 14, 22 fails even for the starting bits alone.

**Consequences of the computation.**

- All eight ways to start the same remaining sequence agree from depth 2,944 on.
  Change the first three choices one at a time. For a prefix of length ≥ 23, the
  later forced choices agree too, by induction on the next probe. This saves a
  factor of eight in prefix searches. The growing diagonals still have to be read.
- A finite witness would give eight finite starts of the same width. Their rows
  agree at tick 349 since their traces agree from then on. The edge of each
  nonempty finite start moves one place per tick, so their initial widths agree.
- In the black-ray argument one may restart **two blocks earlier** at 128(k−2)
  when k ≥ 2 and n+k ≥ 25. The switched choice is now the third, and
  u+128(k−2) ≥ 2,944. This improves the upper bound to s < 128(k−2) on the
  computed evidence. It removes a fixed 256 ticks. It gives no bound that grows
  proportionally to the age.

This is where the [every k](../m29/every-k-chain.md) connection matters.
A theorem closing the last h inverse ticks of a sufficiently old finite image
would forbid a black half-line in those h ticks. At T+93 the two orders give the
same **whole** row, since their future traces then agree. For a fixed h, the
possible interval for the collapse still grows with k. Closing each fixed number
of layers eventually does not by itself control a number of layers proportional
to k. The missing estimate is on that growth or directly on the specified words.

## Which irregular orders can already be excluded?

**Lean checked.** [WheelBlackBand](WheelBlackBand.lean), `match_bound`, applies to any
nonempty finite west beside a white wall. Let w be the zero-based last black depth.
If two trace windows of length L starting at a < b agree, then for every integer d ≥ 0

    b−a ≥ 2·4^d + 5·2^d    implies    L+d ≤ w+b.

Count lanes inwards from the moving western edge. At age b the band from lane d
through lane d+2·2^d contains a black. Otherwise a white band forces a monochrome
band two lanes closer to the edge one tick earlier. Continuing back either hits a
black edge lane or a black band too wide for the aged periodic drivers. The proof uses
the kit's `E_entry`, `uniform_period` and `no_black_strip`. The black is beyond the
earlier row's reach. Equal windows force equal low bits, so the window must stop
before that black.

In [WheelForced](WheelForced.lean), `other_of_match`, suppose the first m choices
agree with the m starting at p. The words give another 78 matching ticks. If

    128p ≥ 2·4^d + 5·2^d    and    128(n+p) ≤ 128m+78+d,

a continuation forced from n has a nonprobe black **before depth 128(p+m)+78**.
Apply the bound to the finite start made from just those ticks. Its top bit is
the witness. In particular take m = p−s with 0 ≤ s ≤ p and d = max(0,128(n+s)−78).
Arbitrarily large initial squares or squares short by any fixed number of choices
suffice. Even growing shortfalls work if the inequalities hold for arbitrarily
large n (`unbounded_other`). The required p can be enormous. Nothing so far
requires a forced order to repeat this closely.

The kit already excludes bounded shortfalls in related generality. The quantitative
witness and the forced-position application are the points here. See
[P151](../../PRIOR-ART.md#p151--2026-12-18--forced-orders-black-tails-and-near-squares)
for attribution and [R245](swap-choices.md) for the earlier excess-overlap test.

## Replay

From this directory, with Python 3 and a C++17 compiler supporting 128-bit integers,
keep assertions enabled. The two enumerations run on one core each.

```sh
OUT=$(mktemp -d)
python3 forced_blocks.py > "$OUT/forced-blocks.json"
c++ -O3 -std=c++17 forced_cuts.cpp -o "$OUT/cuts"
"$OUT/cuts" > "$OUT/forced-cuts.csv"
c++ -O3 -std=c++17 resolve_third.cpp -o "$OUT/third"
"$OUT/third" > "$OUT/third-cut.csv"
for f in forced-blocks.json forced-cuts.csv third-cut.csv
do
  cmp "data/$f" "$OUT/$f"
done
```

For Lean 4.35.0 set KIT_LEAN to the lean directory of kit 0cc30b8 with
`Rule30PeriodTwoSwapBlocks`, `Rule30ResetSwapCore`, `Rule30ZeroWallDiagonals`
and `Rule30WhiteRunLogMargin` built, including their dependencies. From this directory

```sh
OUT=$(mktemp -d)
export LEAN_PATH="$OUT:$(cd "$KIT_LEAN" && lake env printenv LEAN_PATH)"
for name in WheelPair128 WheelPairTrace WheelDrop WheelBlackBand WheelForced WheelFirstErase WheelCollapse
do
  lean -DwarningAsError=true -o "$OUT/$name.olean" "$name.lean"
  leanchecker "$name"
done
```
