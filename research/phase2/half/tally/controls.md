# The first tie can be placed at any even height if the starting word is free

R372 · PROOF-SKETCH · A control for the [accumulated single-seed question](README.md). The construction below uses **different, generally very wide starting rows**. Every one starts with exactly one more black cell than white. The single black founder has that same lead, but its entire starting word is prescribed. Whether its own accumulated tally can tie remains open.

Use Rule 30, `left XOR (middle OR right)`, on an infinite white line. Begin with a finite word of width W whose first and last cells are black. At tick t the interval between the outer black cells has width W+2t, including both endpoints. Let B(t) count the black cells, and let D(k) count black minus white in the first k full rows, including the initial word.

    D(k) = 2 Σ_{0≤t<k} B(t) − k(W+k−1).

If D(1)=1 then W is odd. Consequently even k is necessary for D(k)=0.

## Theorem

For **each even N ≥ 2** there are three starting words of the same width with the following properties.

* All start at D(1)=1. The row populations B(t) are identical across all three up to and including tick N−2.
* Every earlier cumulative margin D(k), 1 ≤ k < N, is strictly positive.
* At N rows the three margins are **−2, 0 and +2**. One crosses without a tie, one first ties, and one stays ahead.
* The three words have identical counts of every contiguous pattern of length at most 2N−3, counting overlaps. The two ends can have identical histories on arbitrarily wide fixed strips through tick N−1. One can also prescribe the same finite central patch of any valid Rule 30 evolution, including the entire singleton cone through any fixed depth.

Each finite prescription is made before choosing W. The central patch and the two ends can be separated by as much space as necessary. The width and all populations before the final row are shared within the triple. They need not equal those of the singleton.

For a small example of the first three conclusions, take N=2. All three words start with seven black cells out of thirteen.

| Starting word | Child | Child black | D(2) |
|---|---|---:|---:|
| `1000000111111` | `111000011000001` | 6 | −2 |
| `1000001011111` | `111000110100001` | 7 | 0 |
| `1000010101111` | `111001101010001` | 8 | +2 |

## 1. Make the last row different

Put d=N−1. Reserve two disjoint intervals of the same fixed length, each containing just two black cells with at least 2d white cells between the pair and either end of its interval. Use one of the separations below, measured from black site to black site. Move only the second site, keeping the interval length fixed.

| Separation | What happens at tick d | Black cells lost relative to two disjoint singletons |
|---:|---|---:|
| 2d−1 | The two parent edges are adjacent at tick d−1 | 3 |
| 2d | There is one white site between the parent edges | 2 |
| 2d+1 | The two cones remain disjoint through tick d | 0 |

Through tick d−1 the two singleton copies have disjoint footprints for all three separations. At separation 2d, the last update replaces two edge births by the single output `101 → 0`. At separation 2d−1, the two common child positions are those of the adjacent black parents. At the left position the middle parent is black, so changing its right neighbour has no effect. This loses only the other copy's edge birth. At the right position the old left neighbour changes from white to black, extinguishing a survivor as well as losing the other copy's edge birth. This accounts for 1+2=3 losses. Every other site sees at most one copy. The argument includes d=1.

Start both intervals at separation 2d−1. Switching one to 2d adds one black cell at tick d and changes no earlier population. Switching zero, one or both adds 0, 2 or 4 to D(N). The initial word counts through length 2d−1 agree. No such window can contain both black sites of a pair. Each isolated black site contributes the same list of words with one black cell, and the number of all-white windows follows by subtraction.

## 2. Put the middle branch at its first tie

Apply the [finite row-margin theorem](programmability.md) **once**, with one pair of each separation 2d−1 and 2d in the specified initial intervals. Prescribe the individual signed row populations

    +1, +1, …, +1, −(N−1).

These are N odd integers, as required by that theorem. Thus D(k)=k for 1 ≤ k < N and D(N)=0. Now change just one pair, keeping every other site outside its interval fixed. Changing the longer separation to the shorter gives −2. Changing the shorter to the longer gives +2. The first-contact calculation preserves every earlier row population, so this proves the claim with the stronger conclusion D(k)=k throughout the common past.

The same theorem allows fixed ends, a fixed central interval and fixed guards between the specified pieces. To match the singleton's entire triangle through tick h around the midpoint, prescribe a black cell there with at least 2h whites on each side. More generally copy the finite initial interval supplying the chosen observations. A black endpoint followed inwards by a sufficiently long white stretch reproduces the corresponding edge of an isolated singleton through any prescribed finite time. Leave all the changed sites outside the backward neighbourhoods of these observations.

There is a stronger comparison to the founder. Replace the first N−1 requested margins
by **the actual single-seed row margins** and choose the last one to cancel their sum.
The first N−1 are odd and there are an odd number of them, so the last is odd as well.
The same switches now reproduce the entire observed history of *signed leads* up to
N−1, then give −2, 0 and +2. In this variant earlier leads can have either sign and
may already have tied. The absolute counts and widths differ from the founder's.

The edges and a central cone can therefore agree with the singleton in **local observations**, while large extra interior regions contribute to the tally. Matching these observations does not enforce the singleton's initial condition.

## 3. Exactly how much local counting suffices?

Fix an even N and suppose one may inspect W and the histogram of every initial word up to length L, with overlapping occurrences inside the starting footprint. Among arbitrary black-ended starting words with D(1)=1, the **smallest L that always decides a cumulative tie is 2N−1**.

* **Necessity.** Use the last two separations in the table, 2d and 2d+1. No window of length 2d sees both sites. Prescribe the same row margins as in section 2, with one pair of each new separation. Each switch now changes the final margin by four units, giving −4, 0, +4 with the same strictly positive past. Thus even the histograms through 2d fail to distinguish a first tie. The earlier row populations agree as well. In fact the histograms through length 2(d−t) still agree at every earlier tick t, since each such window depends on at most 2d initial sites and the ends are common.
* **Sufficiency.** A site at tick t is determined by an initial window of length 2t+1. Pad the initial word by 2t zeros on each side and slide this window across it. The outputs count exactly B(t). The interior histogram is supplied, and the shorter histograms recover the boundary words required for padding. For any word u, its count minus the counts of `0u` and `1u` is one precisely when u is the prefix, and zero otherwise. The analogous subtraction on the right identifies the suffix. If W is shorter than the requested window the whole starting word is available. Summing B(t) through t=d gives the tally.

For the **accumulated black count modulo any fixed m ≥ 3**, the sharp length is also 2N−1. The second triple changes the accumulated black count by two per switch at the same width. Two is nonzero modulo every such m. The same upper bound computes the exact count.

For **parity of the accumulated black count**, the sharp length is one smaller, 2N−2. The first triple proves necessity because its black counts differ by one per switch. For sufficiency, the tick-t output for t ≥ 1 has the form

    x[0] XOR G_t(x[1], …, x[2t]).

Indeed the leftmost input propagates through the left argument of Rule 30 at every step and occurs in neither of the other arguments. Modulo two the sum separates into a sum of single bits and a sum over words of length 2t. For the padded windows the latter are the length-2t windows of the padded word with the first one omitted. That omitted window consists entirely of zeros. Boundary words are again determined by the shorter counts. The initial tick only needs the single-bit counts.

These thresholds concern histograms over a **class of starting words**. They put no lower bound on a method specific to the one black founder.
