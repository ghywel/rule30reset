# Which part of the damage does the observer actually learn?

Let Z be the length-(L+1) word at sites −1 and 0. It determines all L+2 western input bits of its cone. For example, with the words at −1 and 0 known, the update at −1 gives the value at −2 one tick earlier. Repeating from east to west recovers the whole shrinking triangle. This is the left reconstruction described by Wolfram. Let E=(E₁,…,E_L) be the remaining eastern seed bits, numbered from the observer outwards. Before watching the columns they are independent fair bits. [Western reconstruction](WesternFibre.lean) · [Wolfram 1986, §§3 and 7](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf)

There is also an exact interpretation using **one column**. Write B for the centre word alone. The adjacent word is equivalent to B together with the initial cells −L−1 through −1: recover them by left inversion, or run this western triangle forward with boundary B. The furthest bit is independent of B and of the nearer L western bits. Since B itself is a uniform word of L+1 bits, the chain rule gives

$$H(X_{-L}(0),\ldots,X_{-1}(0)\mid B)=G(L)=I(E;Z).$$

Thus the amount the *pair* learns about its eastern seed equals the uncertainty the *single column* leaves about its western seed. For a positive entropy excess, that unrecovered western information would also have to grow linearly. [Fixed-gap derivation](physical-channel.md)

**An exact accounting for each source site.** Define gⱼ=I(Eⱼ;Z | E₁,…,Eⱼ₋₁). Given the east, drawing the L+2 western bits gives exactly 2^(L+2) distinct, equiprobable pair words. Thus H(Z|E)=L+2, and the chain rule gives Σgⱼ=G(L). Call rⱼ the probability that a flip of the origin has reached depth j by L. Then

$$
r_j-g_j=I(E_j;E_{j+1},\ldots,E_L\mid Z,E_1,\ldots,E_{j-1}).
$$

To prove this, first reveal every seed bit except Eⱼ. The two possible answers for Z coincide or differ. Observing Z reveals exactly one bit in the second case. Its probability is rⱼ by the physical first-hit identity. Revealing all the western inputs alongside E except Eⱼ has the same effect on this *information calculation* as revealing just E except Eⱼ: the west is independent of E before the observation and determined by Z afterwards. Thus rⱼ=I(Eⱼ;Z | E except Eⱼ). Apply the mutual information chain rule twice and use initial independence. This explains precisely how a difference can propagate from a particular depth while that bit remains undecidable to the observer.

**The whole record.** Summing over j shows that E R(L)−G(L) is the conditional *dual total correlation* of the eastern inputs given the word. In particular it is nonnegative. On a fibre of m possible seeds, H(E|Z=z)=log₂ m. Once all other coordinates are revealed, coordinate j has one bit of uncertainty exactly on assignments for which the flipped seed remains in the fibre. Counting both directions, let e(z) be the number of these internal cube edges. The mean of log₂ m−e(z)/m over actual pair words is precisely the difference E R(L)−G(L). This equality is checked directly on physical fibre counts. The information-theoretic interpretation and the per-depth identity follow above by the chain rule. [Finite identity in Lean](EastDependence.lean) · [Austin on Han's dual total correlation](https://www.kybernetika.cz/content/2020/3/459/paper.pdf)

Equality in G(L)≤E R(L) holds exactly when every attainable word leaves its eastern seed bits independent. Since each fibre has uniform probability on its members, this means each is a coordinate subcube: some eastern bits are fixed and the rest range freely. One way to see the equality case is to apply the per-source identity from j=1 onwards. Vanishing of the first conditional mutual information makes E₁ independent of its whole suffix at each word, then vanishing of the second does the same for E₂, and so on.

**Every L≥2 has a strict gap.** Take the last two bits a,b and condition on the other seed bits. If site L−2 starts black and the cells at L−1−s at ticks 1≤s<L are white, only the final centre reading distinguishes the two possible answers to a OR b. Three of the four completions produce the same word. The event depends only on the other bits and has probability 2⁻ᴸ, by its distinct left pivots. The per-depth identity includes the term I(a;b | Z,nearer east). The west is determined by Z and may also be conditioned on, so this term is the average over fixed other bits of I(a;b | Z,others). On the event it is 1−h₂(1/4)=(3 log₂ 3−4)/4 bits. Elsewhere it is nonnegative. This proves the quantitative strict gap (1−h₂(1/4))·2⁻ᴸ, sharp at L=2. Equivalently, under splitting every other cube coordinate, the edge-isoperimetric deficit can only increase over the sum of the section deficits. Each favourably split square contributes the factor 27/16 in the integer product. [Physical OR gate](EastCorner.lean) · [Exact gate mass](CornerGates.lean) · [Core inequality](CornerDeficit.lean) · [All four fillings through L=10](corner.tsv)

**A lower bound worth pursuing.** After observing Z, reveal the true eastern bits in order. Count a site when the observation and the disclosed nearer bits leave just one value at that site. On such a history the next bit has lost its full bit of uncertainty. On the other histories its conditional entropy is at most one. Hence the expected number forced is at most G(L). The exact counting experiment gives a strict inequality already at L=2.

| Ticks L | Mean bits forced | Information G(L), bits | Mean record, cells | Conditional dependence, bits |
|---:|---:|---:|---:|---:|
| 1 | 0.500000 | 0.500000 | 0.500000 | 0.000000 |
| 4 | 1.328125 | 1.395147 | 1.601563 | 0.206416 |
| 8 | 2.139374 | 2.297776 | 2.882782 | 0.585006 |
| 9 | 2.301003 | 2.486812 | 3.184525 | 0.697713 |

At nine ticks site 1 contributes 0.784966 bits after observing the columns. Site 9, read after the nearer eight are disclosed, contributes exactly 1/512 bit. The simulation verifies western recovery, the information chain rule, every coordinate's full-conditioning entropy, and the final edge identity on all 1,048,576 fair cones at L=9. All three predictions in I440 held. A linear lower bound on the expected forced-site count along any unbounded sequence of horizons would suffice for h>1. This leaves a local, directly countable target even when rare histories dominate the collision average. [Exhaustive program](east_bits.py) · [Per-depth results](east-bits.tsv) · [Typical compatible-seed criterion](typical-east.md)
