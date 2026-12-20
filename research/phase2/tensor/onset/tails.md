# What a return to an entrance row would have to look like

Let T>0 be the first tick of a centre clock of period p. Put E_t=(x_t(1),x_t(2),...) and write w for the p colours starting at T. We use only the eastern part of a return. For j>0 the p colours immediately before T+jp are w. In particular the previous colour there differs from the previous colour at T.

## A direct test

At child site i, go from an unknown parent pair (a,b) at i,i+1 to the pair at i−1,i by the rule F_y(a,b)=(y XOR (a OR b),a), where y is the observed colour. The first bit of the final pair is the previous centre. At the singleton's age T the child at T+1 is zero. This reduces all four possible input carries to 00,10,11. The last two are equivalent because they agree in the first bit and give the same next pair on either letter. Thus starting just inside the right edge with 00 and 11 suffices. If these two scans of any initial part from site T downwards become equal or equivalent, E_T[1..T+1] fixes the old centre against arbitrary competitors. It cannot occur at any date T+jp. For even T≥2 the terminal sites T−1,T,T+1 are 010 and always give this test.

This holds at nearly all potential dates, uniformly in the period. Pack the edge-inward row with depth zero in the least significant bit. Its first b bits update by
```
R ↦ R XOR ((R << 1) OR (R << 2))  modulo 2^b.
```
The singleton starts from 1. After 2^27 ticks, the same low 66 bits return, so the entire 66-bit sequence repeats from birth. Testing all 2^27 phases leaves 5,435 in which the two carries have not yet merged after these letters. For T≥66 every other phase works. This counts the strength of an inverse test. It gives no frequency estimate on the actual onset of a clock. An independent implementation at depth 72 and period 2^30 leaves 16,115 phases.

## A test even if the direct scan fails

Fix T. The set of p-letter centre words w compatible with a first entrance **and** a close later aligned return has size at most 3 F_p for p≥2, where F_1=F_2=1. The return need only match the first max(T,p)+4^p eastern cells, and the bound on that width below is usually much smaller. No return is assumed in the prize problem.

First convert such a return to a genuine p-step ancestor of E_T. A p-layer inverse scan keeps p pairs, feeding the newly emitted bit from each layer down to the next as its child letter. At child position i, layer h emits the ancestor cell at i−h from h ticks earlier. In particular the old centre bits are emitted at i=h, h from 1 to p. The outer 4^p of the stated observed letters are all zero. By the end of those letters the deterministic zero-input map on 4^p states is necessarily on a cycle. Extend the cycle infinitely to the right instead of using the actual outer part of the returning row. Every inverse identity still holds and the centre readings are all preserved, since all their positions in the scan are still ahead. This gives a p-step lift of E_T with the required centre readings.

Two coinciding right tails of a parent determine the same parent everywhere to their west as far as the centre, by the inverse recursion. For an eventually white output the only possible parent tails are eventually all white and eventually all black. Indeed iteration of F_0 reaches 00 or 11 in at most two steps. The all-white option gives the real finite predecessor at T−1, with the wrong colour. Only the all-black option remains. For that tail there are three possible parents, of spatial period three at the far right, by the three-cycle of F_1. Thereafter all tails are mixed and periodic. Each lifts to at most two periodic tails by the kit's Rule30InverseSpatialPeriod, and every two layers give at most three lifts by Rule30InverseSixBlack.three_ancestors. To apply these whole-line results to a periodic tail, block the inverse scan by its period. A finite map read from indefinitely far east must already be on a cycle. Extend the resulting periodic pair of tails to the whole line.

Let B_k bound the number of k-layer lifts from any mixed periodic tail. Take B_0=1 and B_1=2. If two parents occur, one has at most one further parent, since the total number two layers back is at most three. Thus B_k≤B_{k−1}+B_{k−2}. A single parent also fits that bound. Hence B_k≤F_{k+2}. After the initial forced choice and the three possible second choices there are at most 3F_p histories and therefore at most that many words.

A smaller width comes from the kit's Rule30NineStepQuadruple.nine_step_ancestor. Put Q_0=Q_1=1 and Q_j=3·4^ceil((j−2)/9) for j≥2. On any cycle of the zero-input scan the successive rows are white until the first all-black row, followed by a period-three row if another layer remains. All further periodic ancestors have period divisible by three and each nine layers multiply a valid period by at most four. For an incomplete last block, take any extra periodic predecessors to fill that block and then evolve forward. Consequently all registers in a j-layer cycle repeat after Q_j. By induction the first j layers reach a cycle within N_j=3 sum_{0≤i<j}Q_i zeroes. Indeed once they cycle, blocks of Q_j symbols drive the next pair by a single map on four states. Three such blocks suffice to reach a cycle. This replaces 4^p by min(4^p,N_p).

If p is least, the absence of an aligned eastern return at width r means the centred row patch of radius max(r,p−1) occurs at T and never again afterwards. For a return of the patch would reproduce p consecutive centre bits by finite propagation and hence force the same phase by primitivity. Conversely, recurrence of E_T in all aligned prefix widths would reproduce all centred windows by driving the east from the given centre and reading the western triangle backwards.

## Scope of the residue calculation

[qphases.cpp](qphases.cpp) performs the direct iteration through the
2²⁷ phases. [phasebits30.cpp](phasebits30.cpp) evaluates 64 successive
ticks at once for 2³⁰ phases, by cumulative XOR along each diagonal.
It verifies that all 72 bits return at the end. In the second test,
for T≥72, the conclusion holds outside at most 16,115 residue classes
out of 1,073,741,824. This **does not exclude those onset ages**.
It says what a transition there would have to prevent from returning.
The smaller-depth and larger-depth counts are different tests.
