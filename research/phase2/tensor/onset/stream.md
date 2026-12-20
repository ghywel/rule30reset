# How much of a current eastern word can belong to a clock?

Take the cells at sites 1 through n of the current row. Suppose the previous n centre readings were prescribed. Among all possible Rule 30 histories, at most

    5.448 · (136/73)^n

different n-bit observations fit. The exponent in base two is less than 0.898. Thus a centre clock of period p from tick T onward implies that the *total number* of distinct n-bit eastern observations on the seed, counting even the transient, is at most

    T + n + 5.448 p · (136/73)^n.

There is no statistical assumption about the seed. Proving faster growth infinitely often would exclude every clock. We have no such lower bound.

The same decoder gives a second result for the shortest eastern prefix N_k that forces all past k centre bits against arbitrary histories. For fair independent bits in the observed row,

    E N_k ≤ (41/5) k + 22.548.

This closes the gap between linear and O(k log k) for the order of its mean in [I376–I378](../../../rule4/s28/strengthening.md). The finite calculations are computer-assisted.

## Reading one symbol or emitting one centre

At all times there is a still unread eastern word on sites 1 through m of some row. Its bits are independent fair bits when we count uniformly across initial observations. Each operation decreases m by one.

* **Read.** Inspect the rightmost colour, at site m. Drop it and update a set of possible inverse states.
* **Emit.** If the inverse states agree on the pair at parent sites m and m+1 up to replacing 10 by 11 or conversely, invert all m letters by the recurrence
  x(i−1) = y(i) XOR (x(i) OR x(i+1)).
  This outputs the old centre x(0) and leaves the parent word x(1)..x(m−1). The operation is a bijection on m bits because it starts with a known carry and each new output flips or preserves the current input. Thus the emitted bit is fair and the residual word is again independent fair bits. No residual letter is inspected in deciding to emit.

Unlike restarting with unrestricted unknowns, keep what the read operation has already told us about three further inverse steps. This lets us repeat emissions before starting a new scan. The state transition at emission is independent of the emitted bit.

## The four layers

Here is the exact finite state check in River.cpp. Bit zero of a packed row is its westernmost site. Write F for the triangular operation x XOR ((x >> 1) OR (x >> 2)). Thus the k-step physical output at j equals the low bit of F^k applied to the 2k+1 old letters from j−k to j+k. In particular it equals its oldest western input XOR a function of the remaining 2k cells.

At width m a k-layer terminal register r is the word of length 2k in the row k ticks earlier at sites m−k+1 through m+k. Reading y(m) recovers the bit at m−k by XOR with the low bit of F^k(2r). Prepend the recovered bit and drop the easternmost bit to obtain the new register for width m−1. Two registers are grouped if the XOR choice agrees, then refined until their grouping respects both transitions. For k=4 this gives 35 classes. At k=1 the three classes are 00, 01 and the joint class of 10 and 11, in spatial order.

Keep a set of possible four-layer classes. Initially take all. A read replaces the set by its exact image under the observed letter. On emission each register r at depth four gives the following two shorter registers.

* The parent pair at m,m+1 is the low two bits of F³(r).
* After moving back a tick, the three-layer register at width m−1 is the low six bits of r, namely sites m−3 through m+2.

The code checks on all 256 registers that the corresponding classes depend only on the four-layer class. Emit if and only if the parent class is common. The new four-layer class set is obtained by taking **every** register s whose low six bits of F(s) are in any of the retained three-layer classes. Indeed its sites are m−4 through m+3, so one forward update gives exactly sites m−3 through m+2. These transitions never discard a possible history. Earlier rows can always be added if needed, since a full Rule 30 row has a predecessor by scanning any finite output interval right to left with free terminal pair and passing to a limit. Every finite driven eastern history likewise extends westwards by solving for the west neighbour, then the next one, and so on.

## Certificates

Generate all reachable sets, with no nonempty-set truncation. There are 15,202. Let M_n count the emits among the first n operations. An operation either takes two equiprobable outgoing edges (read) or one fixed edge (emit). The code constructs and checks the following two potentials using only integer inequalities. Write E_s for conditional expectation of the next state s' and e(s) for the emit indicator.

    V(s) ≥ 1,  V(root) ≤ 5.448
    V(s) ≥ (73/68) · 2^(−e(s)) · E_s V(s')

    A(s) ≥ 0,  A(root) ≤ 22.548
    A(s) ≥ 1 − (41/5) e(s) + E_s A(s').

The rounded iterations only find candidate potentials. The final pass verifies both inequalities at every state. Each stored numerator is at most 10^15 and all products fit unsigned 64-bit integers.

The first inequality iterated n times gives E[2^(−M_n)] ≤ 5.448 · (68/73)^n. The read decisions and hence M_n are independent of all previously emitted bits. Compatibility with a fixed n-letter past requires every emit to match its corresponding colour. Its probability under uniform word counting is therefore at most E[2^(−M_n)], giving the stated count after multiplication by 2^n.

For the second inequality, run a virtual state process with unlimited fair bits and let H be the number of operations needed to emit k bits. Sum the potential inequality up to min(H,n), observing that at most k emissions have occurred. This gives E min(H,n) ≤ (41/5)k + 22.548 for every n. The first n operations have the same law as the actual finite decoder on n fresh bits. So Pr[N_k>n] ≤ Pr[H>n] for each n. Summing proves the result. The finite decoder starts at a different outer edge for different n, so this argument uses a separate comparison at each n.

## The first entrance

If the first clock starts at T>0, consider the row at T+a. As soon as the decoder emits a+1 bits, the first a agree with the clock run backwards and the next one disagrees. Hence this particular eastern word can never be seen again at a later date in that phase. For an exact period p, a centred patch large enough also to include radius p−1 cannot reappear at any later date because its first p future centre colours pin the phase. The number of ambiguous n-bit words that fail to expose this many past bits is at most 5.448 · 2^a · (136/73)^n, by applying the first potential on the event M_n≤a. This is an absolute count across all words. It gives no assertion that the singleton avoids the exceptional set.

If a≥p the exclusion holds at **every** later date, whatever its phase.
The decoded word itself contains a lag-p failure between T−1 and
T+p−1. At every later date the same offsets fall wholly in the periodic
part. In particular, examine the word at T+p. Either the decoder fails
to reach p+1, or this word has its **last** occurrence at that date.
It could have occurred earlier.

## A test without naming any period

There are fewer than 2^(1+floor(n/10)) words of length n generated by
all repeating patterns with period at most n/10, including all possible
phases. Multiply the one-past bound by this count and divide by 2ⁿ.
The fraction of eastern n-words compatible with **any** such previous
n ticks is at most

    10.896 · (2^(1/10) · 68/73)^n.

The base is strictly below one since 2·68¹⁰ < 73¹⁰. No choice of period
appears in this test. One sufficient route to Problem 1 would be actual
singleton observations outside these sets for unbounded n at dates
t with t−n also unbounded. A fixed p and T would eventually be covered.
The small fraction by itself does not force even one of these observations.

## Birth and the white input history

The strict eastern half at birth is empty. It stays empty under a white
input. Thus the eastern computation can be given an arbitrarily long
prior sequence of zeros. This convention does not manufacture a finite
parent for the whole singleton. If the actual centre repeats from birth
with period p, its periodic extension to negative dates has a final
black date −r with 1≤r≤p, because C(0)=1. The zero input before birth
has its last mismatch with that extension at −r. Whenever the decoder
recovers a+r bits at date a, the eastern prefix cannot recur at a later
date a+jp. At the matching offset in the later row the actual centre
would be black at jp−r≥0. This argument only uses the driven eastern
half. Near birth a very long eastern observation can still fail to
recover even the first required bit.
