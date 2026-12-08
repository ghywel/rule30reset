# Independent physical pair counts for K135 and I438

For the K135 carrying read, the unmodified K83.B counter gave N(24)=1,599,907,964. Its 423,737 nonempty mass bins at length 24 match our separate fourfold-normalized counter byte for byte. We checked all complete physical cones up to length ten with the original counter. The new method also reproduces the complete K135 word counts through length 27, H(25)−H(24)−1 in [0.114698610039, 0.114698610040], and H(27)−H(26)−1 in [0.110577555706, 0.110577555707]. All logarithmic endpoints in the receipt use outward integer rounding. [Receipt and hashes](physical-counts.tsv) · [K83.B physical counter](../../../rule4/k83b/count-pairs.cpp)

## Physical recurrence

At length n each integer word is read least-significant-bit first in time. Write (w,e) for the two neighbouring words, western first, and m for the number of preimages among the 4^n equally likely assignments to the initial cone of their observation. K83.B groups all e under a fixed w and solves the local rule for the next column west. The final bit of w is free. For n≥2 there is a second equal-mass symmetry: toggling the penultimate western bit and the final eastern bit together preserves m. Indeed, the last sample of the eastern trace is the xor of its penultimate western neighbour with its other two parents' OR. The fresh western input at that penultimate time is never read by those other two parents or by the earlier traces; the final western sample is separately free. Kernel theorem `canonical_count_fibre` proves that, holding every other initial bit fixed, all four choices of the two final western samples occur once, with exactly the stated eastern-bit change. [Physical pivot proof](ChannelPivots.lean)

Our independent normal form stores only w's first n−2 bits, setting its two final bits to zero, and all n bits of e under that choice. Each stored record represents four equal-mass physical words. At n=2 the three records have eastern words 00, 01 and 11 in time order, with masses 1, 1 and 2. To advance from n to n+1:

1. Restore the final two bits of the current n-tick right word g in all four ways from a stored western prefix. When its penultimate bit toggles, toggle the last bit of each eastern partner h.
2. Group the h by the masked word msk=g OR h and sum their integer multiplicities. Set the low n−1 bits of the next canonical western word to ((g >> 1) XOR msk) mod 2^(n−1).
3. The final bit of the new eastern word is the top bit of msk. This is exactly the choice making the penultimate bit of the new western word zero. The terminal western bit is free as before. Thus the new record's eastern word is g followed by that top bit, with the sum of the grouped masses.

In particular for each fixed g, distinct masked words give distinct *pairs* of canonical words. There is no global deduplication step. The new physical implementation groups incoming canonical records by exact west prefix within each disk shard. The K135 program instead represents a driven column and masked readings, removes trailing driver ones and generates children of earlier levels. Our physical counter and the two mass checks do not call that program.

For each mass m the output count f is the number of physical pair words having m preimages. Each level checks Σ f m = 4^n. Then H(n)=2n−Σf m log₂(m)/4^n. The checker normalizes each m by a power of two, bounds its logarithm at a 12-bit mantissa grid using K83.B's rational log intervals, and bounds the residual log(1+x) by its fourth and fifth Taylor sums (0≤x<2⁻¹²). Every multiplication, division, interval and final decimal rounding in this checker is in integer arithmetic. The adjacent full-pair collision numerator Σ f m² also gives exactly S(n−1)=Σ f m² / 2^(3n−1) for the common-driver agreement probability from K135. This second check does not involve logarithms. Finite Shannon increments give upper bounds on the infinite fair entropy rate by stationarity. They do not imply it is strictly above one.

## Replay

Use a local filesystem with space for the preceding input levels and the current output. The Intel run used the Ubuntu filesystem housed on drive D, eight OpenMP threads, and standard g++. The final level streams directly into its multiplicity histogram.

~~~sh
g++ -O3 -march=native -fopenmp -std=c++17 physical_pairs.cpp -o physical_pairs
OMP_NUM_THREADS=8 ./physical_pairs 29 SCRATCH
python3 physical_entropy.py SCRATCH/masses{23..29}.tsv
~~~

Here the histograms are in SCRATCH; the output result table uses SHA-256 of the sorted tab-separated data rows with LF endings, excluding the header. The old physical replay used the unchanged K83.B counter, compiled as C++17 with optimization and run as `count-pairs 24 degrees.tsv masses.tsv`. The first fresh computation used maximum 27. After I438 froze the wider range, we resumed the physical counter at its fully written length-26 checkpoint with maximum 29. The two runs used identical source. [Frozen physical counter](physical_pairs.cpp) · [Integer interval checker](physical_entropy.py)

The complete length-28 restart level contains 256 shards totaling 116,062,035,840 bytes (108.091 GiB). It is sufficient to regenerate the streamed length-29 histogram. On this host the WSL filesystem containing the level resides on drive D. The separately retained length-25 checkpoint uses 10,670,976,036 bytes (9.938 GiB).
