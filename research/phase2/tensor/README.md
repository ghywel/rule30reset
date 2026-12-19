# How much information can a repeating Rule 30 centre hide?

R250–R257, 19 December 2026. Single black seed on a white background.
**No prize problem is resolved.** The strongest results here are restrictions on
what the neighbouring cells must do *if* the centre eventually repeats. There is
also a sharp reconstruction result that requires no periodicity assumption.

A column is a sequence of readings at one fixed position. A phase is one date
in a repeating cycle. The centre is site 0, west is negative and east positive.
Black is 1, white is 0. Each child is the left parent XOR the OR of the middle and
right parents. This makes one direction particularly informative. Knowing the
child and the two parents on the right gives the left parent exactly.

## Read this first

| If the centre eventually… | What must happen | Proof |
|---|---|---|
| repeats with any positive period | **Five fixed columns** carry one nonperiodic stream, up to colour swaps and delays of at most four ticks. The sampling period may be a multiple of the proposed period. | [Argument](fifth.md) · [Lean](Five.lean) |
| alternates black and white | Seven fixed columns carry one bit. **Nine columns** reveal its change, seven by comparing two dates and two by a single reading. | [Table](alternating.md) · [Lean](Alternating.lean) |
| repeats three whites then a black | **Fourteen fixed columns** carry the same nonperiodic signal. The two outermost western readings precede the reference bit by ten and nine ticks. | [Table and the failed random shortcut](four.md) · [Lean](FourClock.lean) |
| repeats with any positive period | At some two dates, **any chosen finite length of a western diagonal flips together** with the eastern neighbour. The dates may depend on the length. | [Argument and bounds](diagonal.md) · [Lean](Delayed.lean) |

The last result has a simple interpretation. Imagine two recordings with the
same centre word. The first time their immediate western neighbours differ,
one can see that difference earlier and farther west, one step per tick.
Every aligned colour reverses. It follows that even if only the majority of an
odd selection of these cells is reported, the change survives. [Aligned.lean](Aligned.lean)
handles every Boolean function whose answer reverses when all inputs reverse.
The result does not say that aligned colours agree within one recording.

There is also an unbounded local family. Along a run of $r+1$ white dates ending
at $t$, $r\ge1$, suppose site $-1$ was white at $t-1$, with a date available
just before the run. Then the bit at $(-1,t)$ has readings at **$2r+3$ distinct
sites**, up to the indicated centre colours. See [Rays.lean](Rays.lean).
It does not follow that a particular orbit has arbitrarily long such runs.

## What the tensor papers add

The Rule 30 proofs use the local rule, the moving edge and existing kit results.
Arithmetic tensor geometry enters when we ask how expensive it is to represent
the **joint table of recordings**, with one observer per site. A wire of dimension
$m$ and length $l$ costs $l\log_2 m$. Computation inside an observer is free.

1. [The earlier three-reader calculation](price.md) prices the centre's information
   about the starting date when two separate readers already know it. The excess
   cost is half a word entropy. Changing an injective encoding from binary to
   negabinary leaves the price unchanged.
2. [FiveAges.lean](FiveAges.lean) gives a new source of common labels. For arbitrarily
   large $N$, each of the five sites identifies which of the first $N$ starts in
   its progression was used, from just $N-1$ samples. No observer gets the date.
   The same conclusion holds after a fixed common deletion and any fixed chain
   of XOR differences. This uses [Ages.lean](Ages.lean), a direct binary proof of
   the required direction of Bugeaud and Kim's repetition theorem.
3. [The growing triangle](diagonal.md) works at **every** $N$ for longer records.
   Use the eastern neighbour and $D$ western readers at their spacetime offsets.
   For $2\le D=o(\log N)$ the optimal leading cost is half the perimeter times
   $\log_2 N$, even under the arithmetic paper's two simultaneous errors. A random
   sign at each discarded coordinate keeps the error under control as the number
   of observers grows. This part is a mathematical derivation, outside Lean.

A very expensive joint table can consist entirely of copies of **one** signal.
High price therefore does not imply independent randomness, a balanced centre
or a lower bound on the running time of a program that predicts one centre cell.

## The separation experiments

Freeze two binary reports per date. The first is the cell $X$ at position 0.
The second is $Y$ at position $d$ XOR a Boolean function of the intervening cells.
Look for two different histories that give the same reports, and ask how long
the hidden cells can disagree. The local statements allow arbitrary starting rows.

| Gap | Readings | Result |
|---|---|---|
| 2 | $X,Y$ | A checkerboard defeats general recovery against an all-white row. Overlap on **one orbit** defeats that ambiguity. On the singleton, $N$ dates at $0,+2$ identify all $N$ starting ages below $N$. [Lean](StripTwo.lean) |
| 3 | $X,Y$ on $X,A,B,Y$ | Seven readings give $B$ at offset 3. Six dates determine both hidden cells from offset 3. The delay and number of dates are sharp. [Lean](StripThree.lean) |
| 3 | $Y$ and only one parity of $X$ | If the whites at $Y$ are isolated, either parity works for age recovery at $-3,0$ with $N+5$ dates. [Lean](StripParity.lean) |
| 4 | On $X,A,B,C,Y$ read $X$ and $Y\oplus(\text{if }A\text{ then }C\text{ else }B)$ | **Fourteen dates** force the full last strip. Two finite rows still disagree after thirteen matching reports. [Lean](StripFour.lean) |
| 5 | All 32,768 report functions up to final complement | No success with two extra eastern sites in the graph. Full periodic histories eliminate 27,914 classes. **4,854 remain unresolved.** |

For a concrete gap-three decoder, use subscripts for date offsets. Read $X_0,X_1$
and $Y_0,\ldots,Y_4$. If $Y_3=1$, return $1-Y_4$. Otherwise if $Y_1=0$,
return $X_1$. Otherwise if $Y_2=1$, return $1-X_1$. In the remaining case
return $X_1\oplus X_0\oplus(1-Y_0)$. These four cases give $B_3$.

### What changed direction

* [Random and neighbouring-rule controls](data/sensors.json) included 96 random
  gap-five sensors and all 16 left-permutive binary radius-one rules. The
  gap-four selector was unexpected. The code numbers use the westernmost
  hidden cell as the low input bit and fix the all-zero truth-table entry to 0.
* [98,994 graphs](data/gaps.csv) checked gaps two through five. For each pair of
  strips the incoming eastern bits may be different. Acyclicity bounds the
  ambiguous duration. A cycle can depend on an impossible continuation.
  The gap-four selector, code 228, was unique in the successful local tests.
  Both predictions of further successes in R251 failed.
* [Full histories](data/true-strip.json) tested spatial cycles of ordered vertical
  words through period ten, covering 1,398,100 ordered word pairs, including
  transient pairs. At gaps 2, 3, 4, 5 the search rules out respectively 1/2, 6/8,
  118/128 and 27,914/32,768 classes. The survivor counts are upper bounds.
  [The rank generator](make_rank.py) is independent of the Lean certificate check.
* [Random drives](data/shake.json) used 410 primitive necklaces and 256 longer
  random words, 128 initial rows per word. In a second pass only the update
  at $+1$ was replaced by random bits. Six such drives had best count four even
  in the large box. [The finite-cone check](data/cone.json) then tested the most
  interesting clocks on actual finite histories. The [period-four example](four.md)
  explains why counting copies across unrelated starting rows can mislead.

## Other branches and their stopping points

* [Anchors and ambiguity](anchors.md) counts genuine alternatives even after
  conditioning on small strips at both ends of a recording. Freely driven
  strips can also invent exponentially many false histories.
* [Clocks at the moving edge](right-rays.md) gives an adaptive reconstruction
  bound, a sparse parity criterion for aperiodicity, and a non-Rule-30 example
  that fools every bounded read budget. Reusing the Hankel rank argument to
  establish the criterion on the centre would be circular.
* [R243](../../wheel/forced-choice.md) asks about a single forced path in the
  XY/YX tree. For all choices, the first changed bit at $128k+78$ can be read
  anywhere on its inverse diagonal given previous choices. One such probe per
  block admits either answer. The all-white probe record is one label among
  $2^n$ through $n$ blocks. Removing it from a diagonal changes relative norm
  by just $2^{-n/2}$. A mixed-error lower bound of this kind cannot settle the
  other 127 positions of that one path.

The remaining question for this approach is whether the actual finite western
edge makes one of these compulsory patterns impossible. A count of additional
copies by itself will not do that.

## Reproduction

The local theorem files import the kit at `e03ad56` and each other.
From this directory, with the kit checkout at the project default and Lean 4.35.0
on the path, run `python3 check.py`. An optional argument supplies a different
kit `lean` directory. It builds into a temporary directory and runs
`leanchecker` on each local module. No kit source is changed. The dependency
`Rule30LeftAntiPeriod` has a long kernel computation. To reuse an existing matching kit build,
pass `--kit-olean PATH` where PATH is the directory containing `Ruliology/` compiled with
the stated Lean version. This still compiles and checks all local files from source.

For the finite tests, run the following in a scratch copy of this directory.
They need Python, a C++17 compiler and `python-sat` with CaDiCaL 1.9.5.
The random seeds are fixed in the scripts. Different solver versions may return
different valid rows.

```sh
c++ -std=c++17 -O3 gaps.cpp -o gaps
./gaps > data/gaps.csv
python3 sensors.py > raw.json
python3 sensor_summary.py raw.json
python3 true_strip.py > data/true-strip.json
python3 shake.py > data/shake.json
python3 cone.py > data/cone.json
python3 make_rank.py
```

See R250–R257 in the research ledger for predictions, misses and run hashes.
