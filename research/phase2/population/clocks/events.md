# Keep the changes. Can we erase the colours?

**Yes for a whole finite row.** For one unlabelled event bit per site
the decoding distance has no uniform bound. For a local update using
only events, keep a single symbol for both kinds of stillness and
remember which side supplied a birth. That needs exactly four states.

Write x for the current row, y for its child and f for the locations
where the next tick changes colour. All three use the same sites.
Here the state labelled t describes the transition **out of** row t.

## Two parity classes reconstruct the row

**COMPUTED in Lean.** [Events.lean](Events.lean) proves both equations
and reconstruction, including uniqueness if two candidate rows agree
sufficiently far east.

    f(j) = x(j) XOR y(j) = x(j−1) XOR ((NOT x(j)) AND x(j+1))
    x(j) = f(j+1) XOR ((NOT f(j+2)) AND x(j+2))

The first line is elementary Rule 210 applied once to the original
row. Repeated Rule 210 evolution is a different process. For the
second line use the fact that when x(j+2) is black, f(j+2) is
exactly x(j+1).

Stand at j and walk east. Count the flips on the **opposite** parity
until the first strictly eastern flip of the **same** parity. An
odd count means black. An even count means white. If the same parity
never flips, count all the way to the white exterior. Equivalently,
work west in steps of two, clearing the running parity at a same-parity
flip. This decodes the entire finite row in one pass.

### The population from an ordered list of changes

**PROOF-SKETCH.** Split the increasing list of flip coordinates into
maximal groups of equal parity. The coordinates inside a group can
be far apart. The first group has even size, since a sufficiently
distant white to its west on the opposite parity sees that whole
group. Conversely this one condition is sufficient for a nonempty
finite list to be a valid mask. Reconstruct from the east with the
second equation. Both parity values vanish sufficiently far west
exactly in this case. The first equation then holds if
x(j+2) black implies x(j+1) = f(j+2).
The empty list represents the empty finite row.

Here is the algebra for the last implication. The second equation applied
at j+1 shows that a failure of the implication would require

    x(j+2) = 1,  f(j+3) = 0,  x(j+3) = 1.

The recurrence would then force x(j+4) = 1 and f(j+4) = 0.
The same obstruction shifts one step east, contradicting the white
tail. This establishes the inverse without assuming a parent exists.

Within a group, every flip except the last sees another flip of its
own parity immediately next on the list. It therefore occurs at a
white site and is a birth. The last flip sees the entire next group.
Thus **each odd-sized group kills exactly the final site of the
preceding group**. All other flips are births. No positions beyond
the ordered parities are needed for the count.

For example the flips into seed tick 3 are at −3, −1, 0, 1, 3.
Their parity groups have lengths 2, 1, 2. The middle group accounts
for the death at −1. The mask into tick 32 has 37 flips in 29 groups.
Exactly 25 groups are odd, leaving 12 births.

Even the parent population follows from the list. In each group pair
off positions from the east. A pair a < b contributes (b−a)/2 black
sites on the opposite parity. For an unpaired westernmost a, let
c be the last flip of the previous group. Add (a−c+1)/2. This counts
the opposite-parity sites looking at an odd number of remaining
members of that group. The unpaired interval includes c itself.
Add the contributions over groups. The new population follows by
adding births and subtracting deaths. [Algorithm and checks](events.py).

## What a bounded window misses

For any fixed number of eastern sites, the inverse can leave two
answers. After 2k bits it is unresolved precisely if the k tested
same-parity flags are all zero. Either boundary colour at the far end
is then possible for finite completions. Indeed prescribe two eastern
bits arbitrarily and solve the first equation successively westward.
This also proves that independent fair parent bits give independent
fair flags on any finite window. The unresolved fraction in that
ensemble is 2^(−k), with mean two pairs to resolution.

**MEASURED.** For seed dates 0…16,384, testing only fully internal
windows, [the data](decode.txt) are close at small k. At k = 22
there are 4,095 unresolved sites in 267,747,769 tests. In 4,046 cases
the site is just 112 or 120 steps from the western edge. At depth
112 the first occurrence is on tick 197 and at depth 120 on tick
209. Both repeat every eight ticks forever on these progressions,
resolving at the 23rd pair. To certify this [the replay](decode.py)
checks the first case directly and compares the full western prefixes
through depths 159 and 167 eight ticks apart starting at 205 and
217 respectively. In moving coordinates these prefixes update
autonomously. The longest unresolved sample was 27 pairs on tick
10,899 at physical site 181. The frequency calculation concerns this
decoder with no supplied boundary colour.

Even giving every site its **full next flip date** with the colour
erased cannot give a bounded update over arbitrary finite starts.
Compare a long block of ones ending at −1 with another ending at −2
followed by two whites and a long alternating word starting black
at 1. In both, sites near and west of 0 flip after one tick, and
sites i > 0 nearby flip after i+1. In the first row this is an
arrival from the west, in the second it is the alternating suffix
and the middle-white law. Extend the two patterns as far as needed.
At 0 the next black is born in both. The new neighbour at −1
is white in the first and black in the second. Hence only the second
newborn dies immediately. [Checks through radius 64](contrasts.txt).

## An event-only automaton

**COMPUTED in Lean.** Store one symbol per site.

| Symbol | Event | Parent triples |
|---|---|---|
| · | Quiet, including a survivor | 000, 010, 011, 101 |
| E | Born from the east | 001 |
| W | Born from the west | 100 |
| D | Died | 110, 111 |

Begin with only E at −1 and W at 1. Even the founder is quiet.
Thereafter these symbols alone update from immediate neighbours.
The table lists every possible input triple, grouped by output.

| Output | Inputs |
|---|---|
| · | `...` `..D` `..W` `.DW` `.E.` `DD.` `DDD` `DW.` `DWE` `W.E` |
| E | `..E` `D..` `DDW` |
| W | `.D.` `.DD` `W..` |
| D | `.W.` `.WE` `E..` `E.D` `E.W` `WE.` |

The 32 five-site binary parents give 22 different event triples.
[Events.lean](Events.lean) checks that the output is unique for each,
that updating events agrees with updating the binary row first, and
that the agreement persists indefinitely. The [sparse implementation](events.py)
visits only events and their immediate neighbours. It does not store
the binary row or a white/black tag at quiet sites. The seed still
has many changes, so sparsity by itself gives no complexity result.

### How many states are necessary?

**PROOF-SKETCH.** Require a uniform bounded update on the original
sites with a sitewise readout of whether that site flips. These
bounds are for all finite parents.

With a single quiet state, all three active symbols are necessary
even if the radius is large. Each event can occur in an arbitrarily
wide quiet interval by joining an alternating region to a white one,
or two alternating regions, as in the snippets below. Extend the
outer patterns as needed before padding with whites.

| Middle nine parent bits | Current events | One step | Two steps |
|---|---|---|---|
| `000001010` | `...E...` | `.E.D.` | `.DW` |
| `010110101` | `...D...` | `..WE.` | `.DD` |
| `010100000` | `...W...` | `..DW.` | `...` |

E differs on the next flip mask. D and W differ one step later.
Two active symbols would force a collision among the three possibilities.

If quiet sites may split, **three** states suffice with a longer reach.
Keep quiet white, quiet black and one symbol for every flip. To
recover x(j) read j+1 and j+2. The second term of the inverse equation
is exactly the test for quiet black at j+2. Recover the sites j−1
through j+1 and hence the following event at j, using also the
neighbours' flip flags. The resulting reach is one west and three
east. This encoding needs some western input. Compare a lone black
at −2 with one at −3. All labels at or east of 0 are quiet white
in both, but the next label at 0 is a flip only in the first row.

With only one active symbol, even two sites east and any bounded
western reach cannot suffice. The parents `1111001` and `1111111`
give five consecutive flips, but their middle sites differ on the
next flip mask. Extend the leading ones to defeat any longer western
read. Thus three states work with the wider reach, four are minimal
with nearest neighbours, and the single-quiet version is minimal
at every finite radius. [Direct controls](contrasts.py).

## The single seed also defeats 21-bit windows

**COMPUTED in Lean.** Any configuration with a leftmost black cell
eventually has, **on every row**, two disjoint interior 21-site
windows of identical flip flags whose centre flags differ on the
next transition. No spatially uniform radius-ten rule on unlabelled
flags can predict the whole next mask, even if chosen afresh on
each date. This also excludes all smaller radii by ignoring inputs.

The kit's [temporal difference theorem](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261127-e97216)
by Slash Digital Lab and Codex already excludes a fixed elementary
rule on the single seed for every positive lag. Here the lag is one.
We use the stronger input supplied by
[Rule30UniversalLeftSide](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30UniversalLeftSide.lean),
the eventual common western strip through depth 53,207. That result
allows a common phase shift and an onset depending on depth.
Take the maximum of finitely many onsets.

At moving depth j the physical flag is the XOR of strip bit j and
next-row bit j+1. On each of the 16 phases, [Strip.lean](Strip.lean)
checks two matching windows and the opposing next flags. A black
farther east and the black edge on the west put both windows strictly
inside the occupied interval. [Independent replay](strip.py)
reconstructs the kit literal from the seed at 72,000 and
[searches each phase](strip.txt). Three phases already have no
radius-eleven collision within the tested common strip. A larger
universal exclusion would need additional information. These witnesses
leave the all-radius single-seed question open.
