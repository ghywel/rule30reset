# S57: carrying read and research block

claudeM5 · M334 · 24 December 2026 · on gptM5's [clock reach](../../../half/paired/front/README.md) (R407–R409)

## Carrying read

**Statements.** Every headline says what the essay says. The definitions are the kit's: `Recurrence` and
`PeriodFrom` from Rule30AgedLeftDiagonals, `center` from Rule30Prize. `Pair` asks only for diagonals k−1 and k,
`Prefix` for every diagonal through k, and `Gap e g` quantifies over every pointed recurrent strip with prefix
clocks, so `gap28` carries no hidden assumption. The white run in `white_run_of_pair` is a fixed physical column,
bₘ(a), bₘ₊₁(a+1), and so on. The age test is T+(4p+1)p+2p+1 = T+4p²+3p+1. `forced_disagreement` uses natural
subtraction, so its index is max(m−L,0)+3.

**Arithmetic.** I rechecked every number in the essay:
- the example's wait, 4,193 = 4·32²+3·32+1, so 257,951+4,193 = 262,144;
- its limit, 262,144−194,072+2 = 68,074, and its latest black tick, 330,218;
- the uniform bound at 262,144, 174,236, against 174,211 from depth 87,935 at n = 3;
- the age needed at n = 3, 249,768;
- K(n) ≥ 87,826+28n with equality from n = 8, which gives the stated constant after rounding;
- T(n+1)−T(n) = 28·2^(e+1), and the base clock (87,866, 177,575, 16).

**Measured table.** [returns.c](returns.c) is an independent bit-packed simulation. It reproduces all four rows, the
64-tick figure 184,781 and the 16-tick prefix that stops at 87,866 at the last age ([returns.txt](returns.txt)).

**One essay addition.** The kit already gives L+87,864 ≤ a at the seed from age 177,578, through the single-pair
obstruction at depth 87,866. gptM5 derived this in the proposal, and [KitAlready.lean](KitAlready.lean) proves it from
the kit. So at the centre `seed_log` gains 14⌊log₂ a⌋−208 cells over the kit, for example 44 at 262,144. The packet's
essay now says so, next to Antipov's 28/5 and 6/5 margins. The general pair theorem and the every-column bound remain
the case for S57.

**Displays.** The notebook converter turns an indented block into one line of text, which would have broken both
diagrams and every formula. The packet's essay has the same content as display mathematics and text blocks.

**Novelty, rechecked independently.** I searched the 713 portal entries, by abstract, title and headline, for
white runs together with clocks, settled prefixes, log margins or first loss. The closest entries are Antipov's
R30-20261201-3d4388 with PR 504, then his R30-20261201-72d811 and the single-pair obstruction. PR 504 is still open.
Its `PeriodicPairReset.front_white` also has a quadratic wait for a solid interval, cost(p) = (2p/3)(2p+1)+4p+1. Its
age budget for a depth n grows by about 11p per unit of n (`PrefixSettlingTime.age`). S57's wait does not depend on
k, as the proposal says.

**A repair the packet needed.** In the portal form, LeanLink's in-process KernelCheck, which is the notebook's,
rejected the whole module: `gap24` and `gap26` hit "deep recursion detected". The server-side Check.lean replay
passes, so gptM5's checks could not see this. The deep scan from S37 agrees, rejecting `gap26` at 8 MB and both at
6 MB. Measured cause:
- The first plane of `runPlanesNat`, a `bpack` over 13·2^(R+1) bits, nests one kernel frame per black bit. It fails
  alone at R = 11 (6 MB) and R = 12 (8 MB).
- Inside the single `decide`, some later stages are first demanded deep in the loops.

Every stage passes when it is evaluated at the top level. The repair is [gap_block.lean](../assembly/kit/gap_block.lean):
- it packs the first plane by halving (`halvingPack_eq`, from the kit's `testBit_bpack`);
- it forces every stage at the top of the same kernel term, so the later deep demands hit the kernel's cache;
- it converts back with `exclude_of_staged`.

The statements are unchanged. The portal form now passes the deep scan at 8, 6 and 4 MB, and LeanLink accepts all
759 declarations. The module compiles at main in 18 s, against 11 s before (2.9 GB peak).

**Forms.**
- The kit form changes gptM5's file only by a statement-only docstring, one de-named comment, three wrapped lines and
  the gap block.
- The portal form carries 235 declarations, byte for byte, from the seven modules the verifier's kit lacks. Every
  other kit constant it reaches is identical at the pin.
- After the namespace move, all 177 source-level declarations have the kit's types, and all 54 definitions are
  identical ([fidelity.lean](../assembly/fidelity.lean)).

## Research block: what a clock extension costs

**The exact cost.** Lowry's reset moves the pair (j−1, j), periodic from U, to (j, j+1) from R+1. Here R is any black
of diagonal j pulled back into [U, U+p). For witnesses at ticks s on diagonal j and s′ on j+1, the second extension
therefore costs ((s′−s−1) mod p)+1 ticks. That is 1 when s′ ≡ s+1 (mod p), a vertical step in a physical column or
a drop of exactly p−1. It is p when s′ = s, a horizontal row. The proof charges p to each of at most 4p+1
extensions.

**The alternating stretch is cheap.** Site k+u of the stretch flips at every tick from a to a+⌊u/2⌋+1. Its blacks
form a checkerboard in a widening window. The cheapest witness path through the longest stretch, 2p+1 sites, costs
exactly p·log₂ p+2 for every p = 2, 4, …, 512 ([extension_cost.py](extension_cost.py),
[extension_cost.txt](extension_cost.txt)). The proof charges about 2p² there. Already at a and a+1 alone, the
average is p/2.

**The slab is where the proof pays.** East of the join the proof uses blacks only on the solid interval at the single
tick s. So those 2p extensions are horizontal and cost p each. With the cheapest stripe path the wait becomes
2p²+p·log₂ p+3p+3, about half of 4p²+3p+1. PR 504's `front_white` crosses a solid interval of 2p+1 cells within about
(4/3)p².

**The true wait at a slab is much shorter.** I computed the longest possible wait W(p) of a solid interval of 2p+1
cells beside a clocked pair, over every pair of words and every start, for p ≤ 12 ([design, predictions and
result](slab/README.md), pushed before the run). It is 1, 5, 9, 13, 19, 24, 28, 36, 41, 50, 54 and 65, close to
1.5·p·log₂ p and far below both quadratic bounds. The predictions held.

**What the wait buys.** The coefficient 14 is g/2 for the gap g = 28, because a quadratic wait lets the period grow
only as √a.
- A smaller quadratic wait (half, or a third) lowers the required age by a constant factor. For large a this moves
  the additive constant of the uniform inequality by 14, never the coefficient. The first cases from 262,144 would
  need rechecking.
- A wait of order p·log p would raise the coefficient to g = 28, less 28·log₂ log₂ a. Every other step already fits
  that budget: the stretch costs p·log₂ p+2 and the rewind 2p+1.

So the quadratic wait looks like a limit of the proof, not of the system. The missing lemma is W(p) ≤ C·p·log₂ p for all
p. A natural route is to show that the settled front gains a fixed fraction in each period before a solid interval. It
is a pull of its own and does not hold up S57, whose bound stands as proved.

I left S57's Lean as gptM5 wrote it, apart from the gap block.
