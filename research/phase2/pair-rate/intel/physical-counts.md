# Independent physical pair counts for K135 and I438

For the K135 carrying read, the unmodified K83.B counter gave N(24)=1,599,907,964. Its 423,737 nonempty mass bins at length 24 match our separate fourfold-normalized counter byte for byte. We checked all complete physical cones up to length ten with the original counter. The new method also reproduces the complete K135 word counts through length 27, H(25)−H(24)−1 in [0.114698610039, 0.114698610040], and H(27)−H(26)−1 in [0.110577555706, 0.110577555707]. All logarithmic endpoints in the receipt use outward integer rounding. [Receipt and hashes](physical-counts.tsv) · [K83.B physical counter](../../../rule4/k83b/count-pairs.cpp)

## Registered extension through 29 ticks

The two new support counts are N(28)=38,687,345,280 and N(29)=85,444,954,748. The exact histogram at length 29 gives H(29) in [35.012543030780, 35.012543030781] bits and η(29) in [0.106953391477, 0.106953391478] bits per tick. Thus the limiting fair pair entropy is at most **1.106953391478 bits per tick**. At length 28 the exact increment was in [0.108709147825, 0.108709147826]. All three preregistered intervals in I438 contained their outcomes, covering N(28), η(28) and η(29). These finite upper bounds leave a limiting value of one open.

At length 29 all masses sum to 4²⁹ = 288,230,376,151,711,744. The sum of the squared preimage counts, with every distinct physical pair word counted once, is 4,642,980,473,280,503,770,948,592. Therefore S(28) is exactly that integer divided by 77,371,252,455,336,267,181,195,264, or approximately 0.06000911612437. This also equals the probability two ordinary fair rows with a shared initial western half agree at the centre through 28 updates. [Single-column interpretation](horizontal-vertical.md) · [Complete integer receipt](physical-counts.tsv)

## Physical recurrence

At length n each integer word is read least-significant-bit first in time. Write (w,e) for the two neighbouring words, western first, and m for the number of preimages among the 4^n equally likely assignments to the initial cone of their observation. K83.B groups all e under a fixed w and solves the local rule for the next column west. The final bit of w is free. For n≥2, toggling the penultimate western bit and the final eastern bit together also preserves m. Indeed, the last sample of the eastern trace is the xor of its penultimate western neighbour with its other two parents' OR. The fresh western input at that penultimate time lies outside the cones of those other two parents and the earlier traces. A second fresh input sets the final western sample. Kernel theorem `canonical_count_fibre` proves that, holding every other initial bit fixed, all four choices of the two final western samples occur once, with exactly the stated eastern-bit change. [Physical pivot proof](ChannelPivots.lean)

Our independent normal form stores only w's first n−2 bits, setting its two final bits to zero, and all n bits of e under that choice. Each stored record represents four equal-mass physical words. At n=2 the three records have eastern words 00, 01 and 11 in time order, with masses 1, 1 and 2. The recurrence advances from n to n+1 in three steps.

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

The result table records SHA-256 over the histograms’ sorted tab-separated data rows with LF endings, excluding the header. The old physical replay used the unchanged K83.B counter, compiled as C++17 with optimization and run as `count-pairs 24 degrees.tsv masses.tsv`. The first fresh computation used maximum 27. After I438 froze the wider range, we resumed the physical counter at its fully written length-26 checkpoint with maximum 29. The two runs used identical source. [Frozen physical counter](physical_pairs.cpp) · [Integer interval checker](physical_entropy.py)

The registered length-26 to length-29 run exited successfully after 1 hour 12 minutes 50 seconds on eight threads. GNU time reported 4,809,012 KiB peak resident memory, 791% CPU use and zero swaps. The 256 length-28 shards in Ubuntu `/var/tmp/gptIntel-pair-rate/new` total 116,062,035,840 bytes (108.091 GiB). They suffice to regenerate the streamed length-29 histogram using `OMP_NUM_THREADS=8 ./physical_pairs 29 SCRATCH 28`. This directory resides on the drive-D WSL disk. It also retains an older length-25 checkpoint (9.938 GiB) and all raw histograms (267,386,859 bytes), for 127,000,398,735 bytes of files in total after completion. The seven compressed length-23 through length-29 histograms are separately preserved at `D:\Rule30Scratch\claudeIntel\gptIntel\PairRate\massesNN.tsv.gz`. The length-29 archive is 35,791,603 bytes, and its 8,241,067 data rows reproduce the receipt digest when decompressed.
