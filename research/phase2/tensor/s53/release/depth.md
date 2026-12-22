# An exact finite description for any extinction tick

Normalize the first changed site d to zero. Fix T≥1. For a periodic background whose first all-white row is at tick T, take any edited row differing first at d. Let e be its leftmost black site at that tick. Count one record for the pair consisting of the background with its phase at d, and the input bits from d through c=e+T inclusive. This is the end of the dependence cone of the edge. A shorter input might already force the edge, so these need not be shortest forcing words.

**Counting law.** Across all exact-T backgrounds and phases the number of records is exactly 3·4^(T−1). At T=0 the only record is the white background and edited bit 1. At T=1 the all-black background gives three records, namely 00 at e=0 and 010,011 at e=1.

## Reverse scan

Let A_i be the T-bit diagonal whose bit t is the cell at site i−t and time t, 0≤t<T. Given a pair (A_i,A_{i+1})=(a,b) and the bit j at site i+1−T and time T, Rule 30 uniquely determines the pair one step west by

    F_j(a,b) = ((b >> 1) XOR (a OR b) XOR (j << (T−1)), a).

This follows by solving for each left parent. All bit operations are on nonnegative integers. Every such scan is physically realized on its specified half-line. The scan equations enforce Rule 30 at every site having its three input cells in the corresponding earlier diagonal range. Once the initial row through the last diagonal is read off, the rest of the initial east is arbitrary by locality.

For a record, start at s=(A_{c−1},A_c). Its first westward shift uses F₁. Every further shift uses F₀. If the top bits of s are u,v, the first shift gives (¬(u OR v), u). Thereafter the top pair evolves as (a,b) ↦ (a OR b,a), reaching 11 precisely when the original pair was not 01. First extinction of the background at T is equivalent to this 11 limit. In fact the sufficiently distant west agrees with the periodic background, whose penultimate row must be all black since its pairs are cyclic and not all white.

Conversely take any pair s with top bits other than 01. Starting at c=0 for the moment, shift once via F₁, then forever via F₀. The finite state eventually enters a cycle. Continue this periodic cycle in both directions as the background. Its top bits are 11 and its outputs at tick T are white, so it first dies at T. The edited initial west reconstructed by the scan has the black output at −T and white outputs to the west of it. It cannot agree with the background through site 0, by locality. It agrees on the far west by construction, so a first edit d exists. Translate to d=0. The periodic continuation is unique because two periodic rows agreeing sufficiently far west agree everywhere. This construction and the original reading are inverse to each other. With three allowed top pairs and 2T−2 unrestricted bits, the counting law follows.

## Exact locations

Write m for the number of F₀ shifts needed for F₁(s) to first reach its cycle, allowing m=0. That cycle contact is the pair at d−2,d−1. To see this, any pair strictly west of d agrees with the corresponding periodic background by locality. From this pair the next diagonal has a changed initial bit. If that next pair were cyclic under F₀, its entire periodic background would agree with the old one in the far west, contradicting the edit. For T≥1 the first changed diagonal always has a white output because its two penultimate western parents are both black. Thus d<c and the pair containing the first edit enters the argument above. Counting shifts gives

    e − d = m − T.

Thus the exact spectrum for a phase consists of all values m−T for pairs s whose first cycle contact is the phase's pair at d−2,d−1. The largest diameter or largest cardinality at a fixed T is obtained by taking the maximum of the corresponding quantity over these finite groups. This computes each finite case. Asymptotic growth remains open.

Equivalently start at that cycle pair, choose the unique changed bit, and thereafter try both choices at every step. If the new diagonal has white output, continue. Otherwise count a leaf. After the edit the white nodes are noncyclic, and every west shift is deterministic, so the paths terminate. The number of leaves at a cycle root is one plus the number of noncyclic states whose first cycle contact is that root. This follows from the full binary tree count, with the first changed bit fixed. If c_e counts its leaves at offset e, then Σ c_e·2^(−T−e)=1 by partitioning the arbitrary bits after the edit. In particular a forced location implies a power-of-two leaf count. The converse fails at T=4 for 100010 with 32 leaves and offsets −1 through 5.

## Replay

The self-contained [depth.cpp](depth.cpp) computes cycles by lifting each pair one bit at a time. Dropping both low bits commutes with the white scan. Each shorter orbit of length p has only four states over each phase, so a cyclic lift returns in at most 4p steps. For each phase the checker verifies the extinction date by direct forward ring iteration, then computes all edge offsets. Through T=12 it checks injectivity of the final pair over all leaves as well as the total count and the scan equations. [The table](checks/depth.txt) records every phase and offset through T=12.

A second computation, [positions.cpp](positions.cpp), uses ordinary windows of 2T initial bits. A white output at time T fixes the unknown bit immediately west of each such window. This follows by applying the XOR recovery T times along the left boundary of its cone. Thus each window has a unique predecessor in the graph of white outputs. Peeling away noncyclic states leaves all periodic phases that are white by T. A black penultimate output selects those that first turn white at T. For each of those phases the program flips the next bit and searches forward for every first black output. [The second table](checks/positions.txt) uses the same phase convention.

Run `python3 -I compare.py --rebuild` here to compare both calculations, the six-bit rings in the assembly code and the independent [one-step test](advance/jump.md). Through T=12 the two tables agree on all 122 phases including the white row at T=0. The largest eastward offset decreases from 30 at T=7 to 29 at T=8. A monotonically increasing formula for the exact maximum would already fail there.
