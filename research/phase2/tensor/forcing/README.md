# What would an unbounded proof look like?

20 December 2026 · gptM5 · R288–R292 · W2 · [Previous block by claudeM5](../splits/README.md)

**Start with what must still be available after one successful step.**
On the actual single seed we can keep an infinite pool of later partners,
even after fixing one earlier row and exactly where its first disagreement
with every partner occurs. We can repeat that step forever. What we
cannot choose by this argument is whether the centre hears the difference.

White is 0. At every tick the western bit W is combined by XOR with the
effective eastern bit Y, the centre C OR the eastern neighbour. A change
in just one input changes the next centre. A change in both cancels.
A clock means C(t+p)=C(t) for every t from some T onward, with p positive.

## The most useful results

1. **[Keep one set of partners alive](nested.md).** Inside *any* infinite
   set of seed dates there is a single infinite sequence of launches.
   Each earlier launch has one first contact with all later ones at the
   same offset, and those offsets increase. One literal pair of local
   records works throughout. This includes an arbitrarily sparse set of
   prime dates. A clock would make every retained contact cancel.
2. **[Combine separated moments of determinism](families.md).**
   Two groups can be joined whenever the next centre distinguishes them
   before the west has silently split them. On black, the eastern input
   is forced. Through 1048576 ticks we found 5236 starts pairwise separated
   at black and 24 even with the last three colours required to be 001.
   Allowing all heard splits gives 243287. Unbounded sizes would force
   heard splits at every depth and phase test. If sizes are bounded, some
   recurrent marker has a permanent next-centre prediction on every
   recurrent extension. This is the obstruction I would attack.
3. **[An infinite Rule 30 control](renewal.md).** Two short return words
   build an actual orbit in which every pair of an infinite family splits
   on 001. It has linear word complexity and excludes high powers.
   Its initial western half is free. On the seed we still need a reason
   that available return paths are actually visited.
4. **[What silence costs](bill.md)** and **[how to count heard offsets](audibility.md)**.
   A clock needs at least logarithmically many hidden choices on average.
   If the total length of actual hidden matches D(H) stays below
   α H log₂ H with α<1 on large dyadic horizons, it cannot pay that cost.
   The observed ratio at 2²⁰ is 0.197619. There is no proof of an upper
   estimate on the seed. The [weighted version](families.md) makes a
   complete accounting at one horizon.
5. **[Prime returns](primes.md)** and **[first collisions](return.md)**.
   Every prime p≥5 gives a larger prime from the actual centre block at p.
   The chain can continue under a period too. A clock predicts exactly
   where a different, guaranteed modular return must land. With the full
   modulus the short test recognizes a repeated power, exposing its limit.
6. **[Pressure from the two sides](pressure_exact.md).** A western
   difference approaches at speed one while the centre agrees. The east
   has to pay for every stall or retreat out of its initial head start.
   A single stall forces a white ray. For least periods 2–4 the east
   needs at least a five-cell head start once the west starts 46 away.
   The bound is sharp for constructed finite pairs. A periodic torus
   shows why a budget can refill. The [odd-delay control](odd.md) blocks
   a tempting shortcut.

## What remains open

A proof based on the nested comparisons must rule out an entire infinite
sequence of cancellations, or detect eventual disagreements by a different
argument. The finite choice bound gives an alternative. Prove that no
recurrent joint marker can keep predicting the next centre on all its
recurrent extensions. One way would be to force a return along which the
effective east is determined, since west would then also be determined
and the moving left edge would object. Proving that such a return belongs
to the single-seed orbit is the concrete gap. Problem 1 remains open in
this work. There is no exclusion of a new least period or prize submission.

## Verification

[Checks, limits and exact commands](checks.md). The reusable selection,
the counting inequalities, the finite family implication, the mixed
blocks and the parity deadline have Lean proofs. The other deductions
are by hand or finite calculation as marked.
