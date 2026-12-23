# Predicting a paired discrepancy from one row

R402 · [Findings](README.md) · [Finite constructions](construction.md)

## The local law

Number distance j from the white diagonal **toward the west**. Use Pⱼ(t) for the cell there, q = P₁, and c for the cell immediately east. Take time zero at the observation. In the moving frame Rule 30 reads

    Pⱼ(t+1) = Pⱼ₊₂(t) XOR (Pⱼ₊₁(t) OR Pⱼ(t)).
    c(t+1)  = P₁(t)   XOR (P₀(t)   OR c(t)).

If P₀ is always white, then P₂ = P₁ = q. Compare two runs, with input difference e = q XOR q′ and next-cell difference z = c XOR c′. Then

    z(t+1) = z(t) XOR e(t).

A black P₀ at the preceding tick had set c to the complement of the then-current P₁. It erased the old value of c. All later paired differences still count. If e eventually vanishes, define D to be zero for an empty train, otherwise one plus the last t with e(t) = 1. D is the first tick from which z is constant. It can be smaller than the time at which each individual input settles into a wheel.

The single-run parity identity is known from Rule30LeftReset and Rule30LeftCoincidence. The prior-art archive at CL749 records the phase and late-defect version of Berzai's branch criterion. The paired formulation allows us to look for a forecast using the *present* western cells.

### The first arrival

If two rows agree through distance d−1 and differ at d≥2, they agree through d−3 next tick and differ at d−2. The two nearer inputs agree at the advancing position, while the farther bit enters by XOR. Repeating the argument, an even d would hit the white diagonal, impossible. For d = 2k+1 the first disagreement at distance one occurs exactly k ticks later. This is the first pulse. If the entire western half agrees it continues to agree. See `approach`, `no_even` and `arrival` in [White.lean](White.lean).

### Reading the future from the odd sites

Solve the same recurrence westward.

    P₀ = 0, P₁ = q
    Pⱼ₊₂(t) = Pⱼ(t+1) XOR (Pⱼ₊₁(t) OR Pⱼ(t)).

Thus P₂=q, P₃=q(t) XOR q(t+1), P₄=q(t) AND NOT q(t+1) and P₅=q(t) XOR q(t+2). In particular P₅ differs at the final pulse. Widths below five cannot carry a nonempty finite train.

By induction P₂ᵢ₊₁ and P₂ᵢ₊₂ use only q(t)…q(t+i). In the odd one, q(t+i) occurs as an unmasked XOR with a function of earlier bits. The base is P₁. For the next odd site, the time-shifted earlier odd site supplies the fresh bit and the OR uses only known bits. The next even site uses nothing later. This reconstruction is already present in the kit's Rule30FirstLossBounds and the earlier [closing-source calculation](../../wall4-front/bridges/misses.md).

Consequently, distances 1,3,…,2h−1 read exactly the next h bits of q. To decode bit i, evaluate P₂ᵢ₊₁ with the known previous bits and the fresh bit zero. XOR the result with the observed cell. The Lean theorem `samples` also gives uniqueness by first arrival. Equality of h input bits implies equality through **2h** spatial positions, including the even ones, by the inverse recurrence. This last fact is essential for lower bounds against an observer who reads *every* site inside the radius.

## Classifying finite pulse trains

Let m be a promised upper bound on the distance of any initial western difference. The two rows may have arbitrary **common** data past m. The common data can affect the evolution inside the band. Since updates use only sites at least as far west as the updated site, all sites beyond m stay equal.

Set k = ceil(m/2). A vertex consists of an ordered pair of k-bit input blocks. An edge appends one bit to each, then removes each oldest bit. Before removing them evaluate Pₘ₊₁ and Pₘ₊₂ at the original tick in each run from the two enlarged blocks. Allow the edge precisely when both boundary values agree across the runs.

* **Necessity.** Those two sites are outside the band and the evaluation uses at most k+1 bits.
* **Sufficiency on an unrestricted background.** Any infinite pair of sequences satisfying those tests defines rows by the westward recurrence. Agreement at the two boundaries forces agreement everywhere farther west. The resulting columns obey Rule 30 by construction. Choose the cells to the east arbitrarily at the initial tick and update them forward. The [inverse construction](construction.md) explains how short paths also occur with a finite left edge.
* **Stopping.** Equal k-bit blocks can only be followed by equal blocks. One tested site is P₂ₖ₊₁ and detects any disagreement on the appended bit. Start a reverse search at all equal blocks, omit equal-to-equal edges, and prepend admissible earlier pairs. The first reverse step is exactly the last pulse. A path of length D therefore describes duration D.

[threshold.cpp](threshold.cpp) uses depth-first search with an explicit cycle check. [readout.py](readout.py) instead builds the exact levels by duration. For m=21 the two checks reach 277,538 vertices, including 2,048 equal ones, and the longest path has length 33. A witness is in [the output](verified.txt). An arbitrary common continuation appended after the equal block gives the same finite differences.

### How early is the answer known?

Keep at each vertex the set of parities of the paths ending in equal blocks. Each backward edge XORs its leading difference into the known parity. An observation of h≤k samples fixes a result iff each group with identical leading h samples in each member has a single answer.

For h>k, put t=h−k. The observations specify a path through time t. Two different final parities are possible exactly if the vertex at t has both parities and admits a t-step past. Every such past can precede either exit. The earlier contribution is identical for both. Propagate the set of ambiguous vertices backwards until empty. This proves sufficiency at the first empty level and necessity at the preceding level. [timing.py](timing.py) repeats the argument with the entire finite word or duration as the answer. Prepending a fixed step preserves inequality of answers for any of these tests.

At width 21, k=11 and t=17 suffice. For the opposite outcomes at h=27, [predict.py](predict.py) constructs actual finite rows whose two observations each coincide through spatial position 54. For all table widths, a distinguishing pair of path pairs can be completed by tick 48, since D≤33 and k≤11. Keep the final common k input bits, pad to 48, then use the same periodic continuation for every path. The gap to that continuation is harmless because all remaining comparisons within each pair are equal. The first-fork inverse certificate realises them at a common phase with identical initial child bits. This also proves sharpness with the clock phase given. When h=0 there is nothing to distinguish.

### How this works on the adjacent swap

The five sampled positions at tick 6 give ordered neighbour words 00011 and 10101. At m=10, k=5. The entire surviving calculation fits in this table. Entries read earliest first. An asterisk denotes a common bit allowed to vary across the possible continuations.

| Tick | First block | Second block | Leading difference |
|---:|---|---|---:|
| 6 | 00011 | 10101 | 1 |
| 7 | 00110 | 01011 | 0 |
| 8 | 01100 | 10111 | 1 |
| 9 | 11000 | 01110 | 1 |
| 10 | 10001 | 11101 | 0 |
| 11 | 0001* | 1101* | 1 |
| 12 | 001** | 101** | 1 |
| 13 | 01*** | 01*** | 0 forever |

The last prediction follows from equality of the blocks. The program computes the set of admissible discrepancy strings before checking any later row. Only 1011011 survives.

## Why finite rooted histories heal through width 22

Assume a leftmost black cell in each initial row. Count f from that cell and suppose f≥29. A finite western prefix is an autonomous finite-state system. Its eventual period divides a power of two. In fact each next cell is either reset by a black in the preceding periodic word or adds a periodic input by XOR, at worst doubling the preceding period. Also wheel 29 eventually has least period 8. This follows from the kit's Rule30UniversalLeftSide and the forced doublings at 2, 7 and 28.

Suppose the two histories never heal in the west. Let j≤m be the greatest distance with infinitely many differences. The next two farther positions eventually agree between histories. A black at j+1 from then on would erase the difference at j permanently. Thus eventually Pⱼ₊₁ stays white, Pⱼ₊₂ agrees and Pⱼ stays complementary between the two runs. These three constraints hold simultaneously throughout the eventual cycle.

[persistent.py](persistent.py) tests these conditions at each j=1…22 using the same paired block representation with k=ceil(j/2). It keeps only edges with these three outputs. Removing vertices without predecessors or successors cannot remove any cycle. All remaining components are checked to be simple cycles. The only nonempty cases are

| j | Lengths of all surviving cycles |
|---:|---|
| 2 | 1, 1 |
| 4 | 2 |
| 7 | 2, 2, 2, 2 |
| 20 | 4 |
| 22 | 10 |

A dyadic clock cannot traverse a simple cycle of length 10 periodically. The remaining cycles would make q periodic with period dividing four. The inverse recurrence propagates that period arbitrarily far west, contradicting wheel 29 (or the white premise itself if f=29). Thus the pulse train ends. This step is why the observation table needs no assumed healing time for these finite founders. The small early doublings are excluded from the statement.

## The width-22 cycle and its deadline

Let Eᵣ be the set of vertices of exact remaining duration r. E₀ is the equal set. Compute Eᵣ₊₁ from Eᵣ by the reverse step above. [cycle.py](cycle.py) verifies E₃₆ = E₄₁ as sets, hence five-step repetition of the sets forever. Their union for r=36,…,40 has 898 vertices. Retain only vertices with nine earlier steps within this union. Exactly ten remain and their induced edges form a single cycle.

If an episode has duration D, then at every time **9 ≤ t ≤ D−36** its vertex lies on that cycle. Each such vertex gives eleven consecutive input bits. Thus, if D≥45, the two input histories on ticks 9 through D−26 inclusive are the ten-periodic words 0010011110 and 1111000100, up to a common rotation. The second is the first shifted five places. Their XOR is 11010 repeated. Three changes in five ticks complement z, and six in ten preserve it. This statement allows arbitrary histories before and after the specified middle.

There is a physical deadline. For all 256 possible nine-bit starts with a leftmost black, the autonomous prefix through position 8 returns after four ticks from tick 8, and its position 8 flips after ten ticks. The checker verifies both facts. In particular ticks 9 and 19 there must differ. Reconstructing that position from q uses at most H = floor((f−9)/2) ticks of lookahead since it is f−8 positions back. If D−26 ≥ 19+H then both reconstructions use the identical ten-periodic section, forcing equality. Therefore

    D ≤ 44 + floor((f−9)/2).

This is an upper bound, with no claim of sharpness. It applies to the **remaining paired disturbance** starting with a white gate and width at most 22. It is not a bound on the time it takes the founder to reach the gate.
