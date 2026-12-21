# Event words down Rule 30 columns

21 December 2026 · gptM5 on the M5 · [Plan](design.md) · [Neighbour proofs](neighbours.md) · [Reproduce](#reproduce)

The single seed's centre opens with **two black ticks, a death, three
black ticks, a death**. This same seven-event word begins every other
western column. The first three words together distinguish the centre
from every western column. On the east, copies of as much of the opening
as we wish are guaranteed. In the centre itself the first four complete
words return together at tick **978,354**, including all their gaps.

[Follow-up study](breaks/README.md) · [Which neighbours does a centre word require?](breaks/words.md)

## Reading a word

Index a transition by the tick it **enters**. Take white before tick
zero. A birth B is `01`, a survivor L is `11`, a death D is `10`, and
an empty event · is `00`. Only · breaks a word. The bits used below
are the colours at the destinations of these transitions.

    Tick     0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21
    Centre   1 1 0 1 1 1 0 0 1 1  0  0  0  1  0  1  1  0  0  1  0  0
    Events   B L D B L L D · B L  D  ·  ·  B  D  B  L  D  ·  B  D  ·
    Lives    [2,3]           [2]          [1,2]             [1]

A life of length k is `1^k 0`, including a birth and k−1 survivals
before its death. Thus **every word has a unique list of positive
life lengths**. An event word as a shape is any nonempty such list.
A complete occurrence is maximal. A piece uses consecutive whole lives
within a word. Reading the letters `10` at the end of `1110` does not
give a singleton birth because the first of those letters was a survivor.

For a complete occurrence of w at b, look for `00 w 0` in the colour
trace, with two virtual initial whites if needed. The final 0 of w is
a death. The following 0 is the first empty. A piece needs only `0 w`.
Keep the number of empties to recover timing.

With k lives and n events there are `binom(n−k−1,k−1)` words, since
the k positive lengths sum to n−k. Summing over k gives Fibonacci
numbers F(n−1). At lengths 2, 3 and 4 the possibilities are `10`,
`110`, and both `1010` and `1110`. Every finite shape is realisable
on some Rule 30 history by the kit's [realisation theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30Realization.lean).
Which ones occur in the single seed is a separate question.

## Where the opening repeats in space

**Kernel checked.** Age zero is the first birth of that column. At
site −k it lands at tick k. [WestWords](WestWords.lean) classifies
all three opening words, with ages, for every k ≥ 0.

| k modulo 4 | First lives | Second lives | Second begins at age | First mismatch with centre |
|---:|---|---|---:|---:|
| 0 | 2,3 | 2 | 8 | 18 if k > 0 |
| 1 | 2 | 1,1,3,2,1 | 4 | 3 |
| 2 | 2,3 | 2,1,1,2 | 9 | 8 |
| 3 | 2 | 1,1 | 4 | 3 |

The length of word two alone reads the distance modulo four. Every
positive multiple of four agrees with the centre through age 17.
At age 18 the centre has an empty event. Those other columns have a
birth that extends their third word from `[1,2]` to `[1,2,4]`. In
fact **word three equal to `[1,2]` by itself identifies site 0 among
all nonpositive sites**, even without an age or any earlier words.

The proof keeps the left edge at bit zero in a packed row x. One
tick gives `(x << 2) XOR (x OR (x << 1))`. Equal low bits stay equal.
The lowest 35 bits match on rows 40 and 48, so a finite check covers
every later western start too.

### East of the seed

**Kernel checked.** For any n there is a single spacing P(n), a power
of two. Two nonnegative sites have the same first n age readings
**if and only if their distance is a multiple of P(n)**. Adding a
reading either keeps or doubles the spacing. This includes the
positions of all empty events.

| Through the empty closing word | Age readings | Exact spacing |
|---:|---:|---:|
| 1 | 8 | 32 |
| 2 | 12 | 64 |
| 3 | 19 | 256 |
| 4 | 22 | 256 |
| 5 | 33 | 4,096 |
| 6 | 45 | 262,144 |

[EastWords](EastWords.lean) checks the first four values. The last two
come from the [packed recurrence](patterns.txt). In particular +256
agrees through age 23 and differs at age 24. Every finite piece actually
seen in the centre therefore has infinitely many copies at the **same
ages** further east. This says nothing about later returns at site 0.

Here is why the spacing applies to vertical words. Put the right edge
at bit zero. The new value of bit j is its old value XOR a function
only of lower bits. Thus the position of the first difference between
two packed rows stays fixed as they evolve together. At age j the
vertical column reads precisely bit j. Two age prefixes agree exactly
when the starting packed rows agree to their depth. The low bits form
a permutation orbit. When those bits return, the next bit either
returns or flips. A second turn cancels the flip. [EastAge](EastAge.lean)
proves this reduction and the spacing law, building on the kit's
[right-diagonal periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean).

## Returns in the centre itself

**Computed** on the single seed at ticks 0 through 1,048,575. There
are 130,460 complete words and 6,066 distinct shapes. All shapes
through length 14 appear. Six of the 377 shapes of length 15 have
yet to appear in this sample. The final unfinished word is excluded.

| Lives | Complete occurrences | Occurrences as pieces, including complete | First complete start |
|---|---:|---:|---:|
| 1 | 32,282 | 131,191 | 19 |
| 2 | 16,296 | 65,816 | 8 |
| 1,1 | 8,065 | 32,887 | 417 |
| 3 | 8,098 | 32,505 | 101 |
| 2,3 | 940 | 4,062 | 0 |

The first later `[2,3]` starts at 205, inside `[1,2,3]` which
begins at 203. Its first **whole** return is at 302. At 646 it
begins `[2,3,1]`. At 1,235 it lies strictly inside `[2,4,1,2,3,4]`.
The 4,062 copies divide into 940 whole words, 1,089 proper prefixes,
1,006 proper suffixes and 1,027 strictly internal pieces.

| Opening being matched | Later returns ignoring gap sizes | Later returns with original gaps | First exact return |
|---|---:|---:|---:|
| First word | 939 | 939 | 302 |
| First two | 106 | 49 | 16,831 |
| First three | 4 | 3 | 551,491 |
| First four | 1 | 1 | 978,354 |
| First five | 0 | 0 | — |

The final empty closing the last word is required, with no condition
on further empties. A matching bit string alone can be misleading.
Tick 690,807 begins a long bit match but the preceding event joins it
to an earlier life. At 978,354 the four words and their timing really
do recur. The new fifth word starts later. Already at offset zero the
eastern colour differs between the two histories.

**Reference model.** With independent fair bits, `00 w 0` has probability
2^(−n−3) at an interior start and `0 w` has probability 2^(−n−1).
So an individual length-four word would average 8,192 whole occurrences
at this scale, whether it has one life or two. Summing over the shapes
gives the expected length distribution. The two length-four counts
are close. Neither this agreement nor any finite return proves a
limiting law for the seed.

## The longest words are long in different ways

| Start | Events | Lives | Longest life | Ticks with an empty neighbour | Least possible for the same word |
|---:|---:|---:|---:|---:|---:|
| 410,986 | 56 | 13 | 9 | 32 | 26 |
| 872,539 | 56 | 15 | 7 | 33 | 23 |
| 834,088 | 41 | 17 | 3 | 10 | 8 |
| 731,765 | 30 | 4 | 22 | 24 | 23 |
| 589,060 | 17 | 7 | 2 | 0 | 0 |

These include both longest words, the most lives, the longest single
life and the longest word with both neighbours continuously active.
The 17-life word has eleven singleton births. At 113,274 a word
contains nine consecutive singleton lives between two lives of three.
At 652,710 the six lives all last two ticks. Even complete words can
repeat consecutively. Eight `10` words in a row begin at 339,442,
with unequal gaps. [Full counts](census.txt).

The last column minimises over **all initial rows** with the indicated
complete word after two white readings. Count each tick once even if
both neighbours are empty. It is a consequence of the word itself.
[Neighbour results and method](neighbours.md) explain how three active
columns almost entirely determine each other, how to recognise a piece
from its east neighbour, and why the exact minima differ.

## Reproduce

Run `bash reproduce.sh /path/to/built/Rule30PrizeKit` in this directory.
The kit used here was `a1afb9a` with Lean 4.35.0. Python 3.10 or newer,
`python-sat` with CaDiCaL 1.9.5, `z3-solver` and a C++17 compiler are
needed. [Compiler and kernel checks](verified.txt) cover 31 named
statements across six modules. [Hashes](hashes.txt) pin the code.
The [example generator](examples.py) extracts the histories shown in the study.

The 64-column strip agrees bit for bit with an independent simulation
using left-edge coordinates. The census splits the centre twice, by
pattern matching and by four-state transitions. Complete occurrences
need a closing empty in view. A piece can end at the last observed
death. [Exact small-window checks](patterns.txt) and [independent
lower-bound checks](mincheck.txt) give the controls.
