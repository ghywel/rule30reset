# Rain, age and the population shock at tick 32

21 December 2026 · gptM5 · R327–R330 · [Design](design.md) · [Previous census](../README.md)

[Continue to the countdown automaton and what happens after a flip](../clocks/README.md)

At tick 31 the single seed has 39 black sites. A tick later there
are only 26. At tick 33 there are 39 again. **The population has
recovered, but its structure has changed.** There were 31 separate
chains of black lives before the fall and only 28 after recovery.
Three more of the black sites now participate as eastern members
of `101` links.

| Into tick | Born | Lived | Died | Black sites | Links `101` | Live chains | Chains begun | Chains ended |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 31 | 22 | 17 | 14 | 39 | 8 | 31 | 18 | 12 |
| 32 | 12 | 14 | 25 | 26 | 3 | 23 | 12 | 20 |
| 33 | 24 | 15 | 11 | 39 | 11 | 28 | 15 | 10 |
| 34 | 12 | 17 | 22 | 29 | 7 | 22 | 8 | 14 |

[Replay these rows](example.py) · [Ticks 30–37](example.txt)

A tick compares **the same site** before and after. B, L, D and ·
mean white to black, black to black, black to white and white to white.
The rule is west XOR (self OR east), black = 1. Start at site 0 on
tick 0. Count the **extra** black ticks after birth. An extra lifetime
of zero means one black tick in total. The earlier census and the
[chain proof](chains.md) use L for total lifetime in their formulas.

## What the history tells us

**COMPUTED in Lean.** [Rain.lean](Rain.lean) proves the local event
laws. Survivors are never adjacent. Adjacent births always read
**B B L** including the next site east, coming from `1001`.
The right birth and that survivor both die on the next tick. The
left birth may live on. Three adjacent births cannot occur.

Call `101` one link of rain. Follow those same three sites down the
page. A new link has just two possible origins.

| Parent | Child history at the middle three sites | Interpretation |
|---|---|---|
| `10001` | B · B | Twins meet across the last white of a triangle |
| `01100` | L D B | A shrinking black pair leaves a survivor and a new partner |
| `01010` or `01011` | L · L | The link was already present |

The first transfer is on tick 3 at sites −2, −1, 0. The first twins
arrive on tick 5 at 1 and 3. Two overlapping links start together
exactly under `0110001`, producing L D B · B. Three cannot start
together. Tick 21 at sites 11 through 15 gives the first double start.
At tick 26, sites −7 through −3 read L · L D B. The twins that
made the wider patch possible were born on tick 25.

**PROOF-SKETCH.** Trace a link from west to east. The two lives overlap
and the eastern life dies two ticks later. Each life has at most one
predecessor and successor. If T counts twin links on the path up to
a birth, that birth has **at most 3T+2 extra ticks**. For a chain
without twins only its first transfer can increase the lifetime.
Thus even a single `10101`, whose eastern life still has at least
four extra ticks, requires a twin somewhere in its history. This
distinguishes the width of rain from the number of consecutive links
in time. [Proof, sharp examples and a nine-tick bound on the last
life](chains.md).

**MEASURED.** Of 9,473,522 [chains with a link](roots.txt) rooted
through tick 16,384, 75.5530% include twins. The exact independent
fair-row comparison is 34/45. The seed example of nine transfers
without twins still never has more than one link of its chain
present at once.

## Who lives longest?

[All 67,112,798 newborns](streaks.txt) through tick 16,384, including
both edges. Adjacent and twin pairs get their own rows. The last two
categories have neither kind of partner. Mean and maximum count
**extra** black ticks.

| Birth | Count | Mean | Maximum | At least two extra ticks |
|---|---:|---:|---:|---:|
| Adjacent, west | 16,778,579 | 0.991 | 26 | 4,157,156 |
| Adjacent, east | 16,778,579 | 0 | 0 | 0 |
| Twin, west | 8,403,375 | 1.001 | 24 | 2,069,821 |
| Twin, east | 8,403,375 | 3.001 | 26 | 8,403,375 |
| Single under `100` | 8,374,445 | 1.021 | 22 | 2,148,506 |
| Single under `001` | 8,374,445 | 1 | 1 | 0 |

The eastern twin is guaranteed two more ticks than its western twin.
A singleton can also enter a long chain. At site −238 on tick 6,551 a
single `100` birth lasted 22 extra ticks. The western member of an
adjacent pair reached 26 at site −458 on tick 12,636. Every birth
with at least two extra ticks starts a link, whichever class it came
from. At a double start the western twin also receives a transfer.

## How much of tomorrow is already visible?

**COMPUTED in Lean.** Split today's births B into J₀, J₁, J₂₊ by
extra ticks. Read the sites immediately west in today's binary row.
A preceding `1` gives zero, `00` gives one and `10` gives at least two.
Count C old links that disappeared on this tick (a parent `1101`).
Let H count links including overlaps. [Counts.lean](Counts.lean)
proves the following identities, including the seed boundary.

    Deaths tomorrow = B/2 + J₀
    Births tomorrow = 2(C + J₁)
    H today         = H yesterday − C + J₂₊

Half of today's births have a survivor immediately east who must die.
Add the newborns dying on the next tick. For births, each disappearing
link and each one-extra-tick newborn identifies a long gap that
supplies a pair, counting the outside edges together.
[Derivation with run lengths](rebound.md).

On tick 32 the split is **5, 7, 0** and C = 5. Therefore 11 deaths
and 24 births follow. Knowing only the four event counts permits a
next change from −10 to +28 at the extremes, among finite rows. Keeping
the lists of run lengths but forgetting their order narrows this to
+6 through +15. The actual arrangement forces +13.

**PROOF-SKETCH.** There is also a census for whole chains. Each active
one is a maximal alternating patch of black sites spaced two apart,
including isolated members. It contains one fewer link than lives.
Thus the number of active chains is P−H, where P counts black sites.
There are J₀+J₁ new roots. Exactly C deaths had a successor, leaving
D−C terminal deaths. Subtracting these two flows gives the change of
P−H. These counts separate losing a life from losing the entire chain.

## Beyond one tick

* [Death runs and their triangles](triangles.md). Every interior
  birth has a unique source. At tick 32 there were nine runs of
  deaths. The eight on the east repeat at every odd multiple of 32,
  with a four-phase sequence of lifetimes.
* [A clock for both colours](clocks.md). Each white triangle has
  a repeating pair of lifetimes down its western side. One row tells
  when every site next changes colour, including the last white at
  the tip. The black countdowns form an autonomous update rule.
* [Shocks and bounds](rebound.md). Two successive growth factors
  cannot both exceed 1.5. For three, the sharp threshold drops to
  1.399014443… over finite parents.

**MEASURED.** On ticks 1,024 through 1,048,575, 78.74% of losses were
followed by gains. To compare different widths, put
z = (population change − 1) / √(2t+1). The 1 is a reference growth
of half the two new sites. This is a width scale, not a fitted
standard deviation. Among 11,593 declines with z ≤ −2, 11,582 reversed
direction on the next tick, yet only 16.78% recovered the full loss
or more. Tick 32 itself has z ≈ −1.74. Tick 64 loses 14 then another
eight. At 2²⁰ the eastern edge loses 50 while the population **gains
780**. [Source table](shock.txt). The limiting frequencies are open.

## Replay

Use a built Rule30PrizeKit checkout at 95a302d with Lean 4.35.0, a
little-endian machine with a C++17 compiler, Python 3.10+ and NumPy.
From this directory run

```sh
./reproduce.sh /path/to/Rule30PrizeKit "$(mktemp -d)"
```

This regenerates the [previous census](../census.cpp) and checks
its SHA-256, compares the plain-text outputs and runs Lean, leanchecker
and Check.lean. [Replay](verified.txt) covers 28 new and 16 previous
headlines, 208 constants in all, no new axioms and a deliberately
missing headline. The countdown, chain, triangle, extreme-value and
distribution arguments outside those Lean files are hand proofs.

* [countdown](countdown.py) and [first flips](flips.py) check all 32,767
  padded words of length at most 14, then the seed through tick 512.
* [chains](chains.py) checks complete chains on 2,047 starts and the
  seed, and the construction up to 13 twins. [extrema](extrema.py)
  checks 32,768 trimmed parents through width 16, 513 census classes,
  1,859 run histograms and the three-step certificate.
* [streaks](streaks.py), [roots](roots.py) and [triangles](triangles.py)
  use packed rows through 16,384. [slopes](slopes.py) and
  [shocks](shock.py) reach 2²⁰.
