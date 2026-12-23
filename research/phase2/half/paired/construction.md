# Putting a message behind a white diagonal

R402 · [Readout](README.md) · [Paired graph](proof.md)

**Two different questions.** A forward calculation asks what an existing row will do. An inverse calculation asks which rows can be made to do something we specify. The latter establishes sharp limits on the information needed by the former. It gives no probabilities for the single seed.

## An arbitrary finite pattern under a reset certificate

Take a periodic western strip through position f, with position f white at every phase and position 0 the black edge. Take one phase of that prefix as the target row at time H. For each previous time 0,…,H−1 prescribe the pair of bits at f−1 and f. Undo a tick by reading the target y from east to west. From the already chosen bits x[j−1], x[j] of the earlier row, compute

    x[j−2] = y[j] XOR (x[j−1] OR x[j]).

The prescription leaves **exactly one** candidate earlier prefix. The only possible failure is at the two western boundary equations. It suffices to force x[0], x[1] to match the reference, since y already matches there. All positions east of f are free in the initial row.

Suppose y is known to match the reference through position m. Start at j=m with the set of all four possible pairs. Update the set by the displayed formula down to some j≥2. When the set is a singleton, it contains the reference pair at j−2,j−1, since that trajectory was included. All positions west of it are then forced by the same known output. The new row matches through j−1. Continue at j−1 **one tick earlier**. A chain of H such successes works for every prescribed history. This is the inverse reset mechanism in the kit's Rule30EveryKCascade, here used at one selected position and clock.

Consequently exactly 4^H western prefixes through f lead to this target in H steps when all pairs are allowed. Distinct prescriptions are distinguished by forward determinism. Set f black only at time zero and its western neighbour at zero to a fixed value. Set f white thereafter and choose the history at f−1 freely at ticks 1,…,H−1. This gives 2^(H−1) possible prefixes. The next cell starts identically after the reset. Against any fixed member, precisely half finish on each sign, by flipping the final free bit. This is a count within a designed ensemble with a fixed target.

In particular, a word containing one difference only at the last free tick reverses the child then. During the silent interval a pulse forced k ticks ahead requires the nearest present mismatch at distance 2k+1, by [first arrival](proof.md).

## Three reproducible capacities

[capacity.cpp](capacity.cpp) reconstructs the periodic strip westwards from the pair (B,0) using the wheel identity A = rotate-right(C,1) XOR (B OR C) for consecutive A,B,C. Tick 0 is the low bit. It checks intermediate anchors and both black edge wheels. Selecting bits on the fly permits a constant-memory scan. The period-32 label and index are from the earlier Part III review and [Cappallo's period-64 report](https://hexagonmath.org/pdf/2612.00525v2#page=3). We verify a legal periodic strip, without rerunning the single seed's late transient.

| f | Preceding wheel B | Terminal phase | One-layer schedule H |
|---:|---|---|---:|
| 53,207 | 28c3 | all 16, minimum | 4,831 |
| 58,286 | 6f74 | all 16, minimum | 5,309 |
| 1,420,878,968 | dae372fa | 5 mod 32 only | 129,177,134 |

[blocks.cpp](blocks.cpp) improves the first guarantee to **6,005 layers at every terminal phase**, thus 6,004 free ticks after a shared reset. To certify h layers jointly, start with all 4^h tuples of pairs. The update for the first layer uses the target bit at j. Every later layer uses the preceding layer's **old** bit at j. When the tuple set is a singleton after reading j, the entire stack matches through j−1. Retain the greatest index reached for each total depth, trying every block length 1 through 10. A longer known prefix can always be restricted to any shorter one. Only the unrestricted runs are used in the guarantee. A check with the gate fixed white in the first block is also tabulated.

These are sufficient capacities. The much longer specialised width-22 examples use particular words that need less uniform control. None of these computations proves unbounded reset capacity or optimality.

## The indefinitely repeatable paths

Each column below is a temporal word in earliest-first order. Choose one exit row. Prepend the repeat row any number of times, then append the **same** infinite continuation starting with 01 to each member.

| Piece | First neighbour in A | First neighbour in B |
|---|---|---|
| Repeat | 0010011110 | 1111000100 |
| Even exit | 0010011110010100100 | 1111000100101010011 |
| Odd exit | 001001111000100101010011 | 111100010011110010100100 |

The two members of each exit agree from its end and differ on its last tick. The repeat contributes six paired differences. [threshold.cpp](threshold.cpp) tests the two required western boundary histories at distances 23 and 24, for both exits with zero and one repeat, and all 512 choices of the other nine bits of the first common eleven-bit block. Prepending another repeat returns the identical initial block pair, so induction works for every repeat count. The inverse recurrence then builds an unrestricted western half for every such example. The agreement tests do not impose any periodicity on the common continuation.

The even and odd worlds share their first 10n+11 input ticks, member by member, for n repeats. In each world only the nearest 22 western cells can differ. Across the worlds each member agrees with its counterpart through distance 20n+22. Initial child and more eastern bits can be identical. No fixed radius distinguishes the two outcomes over unrestricted western backgrounds.

### Realising the examples with a finite black edge

[founders.py](founders.py) uses 720 repeats. It extends the two exits by the known wheel 28c3 at phases 5 and 10 respectively, both beginning with 01. The different exit lengths make the **initial** phases agree. To include an actual final reset, drop the first two differences and insert an initial black gate with a shared zero immediately west. The program checks this variant separately. It reconstructs each temporal trace farther west until two consecutive traces agree completely with the strip. The untouched prefix can then be spliced on. Every tick is subsequently recomputed from each finite starting row through a full 16-tick return.

With the initial pulse, the next cells start equal at tick 1. One pair is fixed in agreement by tick 7,218 and the other in opposition by tick 7,223. Within each experiment only distances 5,7,10,13,18,22 differ at tick 0. Across experiments the corresponding members agree at all sites at the fork and eastward and through 14,420 western positions, before any optional padding. After padding, the common local radius remains 14,420. In the versions beginning white, the common western radius is 14,422.

### A much larger lower bound from the certificate

At f = 1,420,878,968 take H = 129,177,134. Initialise the common last pulse at tick 0. Starting at tick 1 use n = 12,917,710 repeats and either exit. The longer choice has 129,177,124 input ticks, leaving nine free ticks before the common target, enough to append 01 and identical padding. After the exit the two members within a world coincide on the input forever. The boundary test needs the first eleven common bits. Where padding stops, the terminal wheel supplies the rest. The argument above accepts **all** continuations beginning with 01.

At the first permanently white tick, each pair differs within 22 western positions. Across the two experiments its corresponding members agree through **258,354,222 western positions** (twice 10n+11). The child is equal in both because of the reset. One experiment ultimately restores agreement and the other reverses it. This is an existence deduction from the checked capacity and the exit test. The four billion-scale starting rows were not materialised. The test uses designed founders with the stated periodic western strip, not alternative predictions for the actual singleton.
