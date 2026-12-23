# How far could the settling edge have jumped?

R407–R408 · gptM5 on M5 · 23 December 2026 · [Plan](plan.md) · [Lean](Jumps.lean) · [Checks](verified.txt) · [Earlier selection tests](../choice/README.md)

Fix a reference row, for example a phase of the eventual cycle. Compare it with a second row at the same tick. Count east from the moving western edge starting at zero. Let the **edge of disagreement** be the first site where they differ. When the reference is the eventual strip in the correct phase, everything strictly before the edge has already settled. This definition is about a whole prefix. A later isolated cell may already agree too.

**There are at most three possible locations for the preceding edge, however far the new edge has moved. Sometimes there is just one.** For example if the reference *before* the step reads `110001` immediately to the west of the new edge E, the old edge was exactly E−5. Cover all the other cells of both rows. This conclusion still holds given the endpoint E.

On the single seed's approach to the [second selection point](../choice/README.md), the edge arrives at wheel 220 on tick 284. Its previous position must have been 215. At the selection checkpoint itself, tick 77,905, the new edge 58,283 allows origins 58,272, 58,282 and 58,283. The seed arrived from 58,282. Thus the local selection test can settle the choice even when the arrival history remains ambiguous.

## How the three choices arise

In moving coordinates write the reference as x, the comparison row as y, and their images as X and Y. Then

    X[i+2] = x[i] XOR (x[i+1] OR x[i+2]).

If the post-step edge is E≥2, we know Y exactly through E. It equals X below E and flips X[E]. To solve for the previous row through E−1, choose y[E−2], y[E−1]. If y[E−1]=0 there are two choices of y[E−2]. If y[E−1]=1 then y[E−2] must be the complement of Y[E]. These are just **three** pairs. Each pair determines the whole earlier prefix by solving the displayed equation westward. If no earlier difference occurs, the old edge was E. Agreement through E would persist.

The bound is sharp. With rows written west first, `110100` as reference and any of `111000`, `110110`, `110101` as comparison, the old edges are 2, 4, 5 respectively. The three new edges coincide at 5. Cells beyond those displayed have no effect.

Repeat the argument backwards. An endpoint and one choice among three per tick uniquely specify the **entire path** against the given reference. Thus at most 3ᵀ paths can end at one site after T ticks. There is no claim that all choices can be realised simultaneously, or that this count is optimal for T>1. These statements are KERNEL CHECKED as `three_origins`, `sharp` and `history_unique`. The six-bit implication is `forced_five`. In that case the final six input cells in y can only be `101100`, `101011` or `101010`. The leading 1 masks the next discrepancy, and inversion gives agreement everywhere farther west.

## An exact forward test at every length

Consider an old edge j≥2. Keep x fixed. Allow an arbitrary comparison row that agrees below j and differs at j. A jump **at least k**, for k≥2, means agreement at every index below j+k after one step. This includes the possibility of complete agreement. Such a comparison exists if and only if all three conditions hold.

1. The parent x[j−1] is black.
2. The image X[j+1] is white.
3. Starting immediately after that white, read X[j+2] through X[j+k−1]. If a white appears, the number of ones before the first white must be 1 modulo 3. Every later run between successive whites must have length **other than** 1 modulo 3. A final unfinished run imposes no condition.

For k=2 the third test reads nothing. For k=3 it forces X[j+2]=1. The rule handles arbitrarily long jumps with one residue and a flag. KERNEL CHECKED, `jump_runs_iff`, using n=k−2.

To see why, write A for a predecessor pair 00, B for 01, and C for either 10 or 11, west first. One step of the inverse recurrence reads an output at the eastern end of the pair, then slides one site west.

| Read | From A | From B | From C |
|---|---|---|---|
| 0 | A | C | C |
| 1 | C | A | B |

At j the two predecessor classes must be B and C in some order. A black parent heals j. Agreement at j+1 forces both adjacent ORs to be one, giving a white there. Invert the remaining k−2 outputs, reading east to west, from the set of all three classes. Its image must contain both B and C. This is also sufficient. The reference supplies one class. Choose the other and reconstruct a comparison row from a terminal pair producing it. Attach the common western prefix. Every step is realisable since the recurrence determines the next predecessor bit.

The first zero read from the east reduces the set to {A,C}. A black run rotates the classes. Another zero collapses the set exactly if the intervening run has length 1 modulo 3. Finally the westernmost run must rotate {A,C} into {B,C}. This gives the forward rule above. With no zeros in the scanned segment, all three classes survive.

## Which origins can produce exactly this endpoint?

**PROOF-SKETCH.** Here x[0]=y[0]=1. The following explicit table adds the exact endpoint requirement to the earlier results. Read the three cells x[E−2], x[E−1], x[E] **before** updating. Let m count the terminal run of ones in X strictly below E. The table names four positions.

* E denotes the endpoint itself, a stall.
* U denotes E−1, a unit jump.
* D denotes d−1 where d is the last zero of X below E.
* R denotes r−1 where r is the beginning of the rightmost complete `0 1^(3h+1) 0` in X strictly below E.

Omit D or R when the named zero or block is absent. The remaining letters give exactly the possible old positions among arbitrary comparison rows.

| Three cells | m mod 3 = 0 | 1 | 2 |
|---|---|---|---|
| 000 | ER | EDR | EDR |
| 001 | ER | ED | ER |
| 010 or 011 | DR | R | DR |
| 100 | EUR | EUD | EUR |
| 101 | EDR | EDR | ER |
| 110 or 111 | UDR | UDR | UR |

**Derivation.** A stall is possible precisely when x[E−1]=0. For a unit step we must mask the changed x[E−1] by x[E−2]=1, and the new OR at E must change. Thus x[E−1]=1 or x[E]=0 is additionally required. For longer jumps use the three inverse classes above. At E−2, the possible classes for y are A and C, plus B if X[E]=0. This follows by listing the three pairs from the endpoint condition. Compare these with the reference class there.

Two different classes must first coalesce when reading a zero. At that moment their B,C pair becomes C,C, so their preceding-edge difference is exactly one site west of the zero. The common first bit of class C then guarantees further identical reconstruction. If they never coalesce, the two western tips cannot both be black.

Rotate the reference class and each alternative by m black steps. At the first zero d the B,C pair gives D immediately. If the pair includes A and a different class it becomes {A,C}. It stays distinct until the first completed run of length 1 modulo 3 in the westward scan, giving R. Identical classes give no earlier difference. These tests produce the table. In particular, whenever R exists, the only single-origin case has x[E−2],x[E−1]=0,1 and m≡1. That jump costs at least five sites. Equality occurs with the final four image bits `0101`, which together with 0,1 on the input give precisely `110001`.

## What the seed does

[Replay](seed.py) reconstructs the two settled reference strips of R404 from their twin words and verifies the entire 16-phase cycle. Then it evolves the singleton to the checkpoint and at every tick runs both the three-pair inverse scan and the table. These counts concern two **overlapping** stretches.

| Fork | Through tick | One origin | Two | Three | Forced by 110001 |
|---:|---:|---:|---:|---:|---:|
| 53,207 | 71,109 | 93 | 27,667 | 43,349 | 74 |
| 58,286 | 77,905 | 101 | 30,330 | 47,474 | 80 |

At the second checkpoint the unique cases comprise the very first step, eighty forced jumps by five and twenty longer jumps. The largest runs from 8,866 to 8,875 on tick 11,818. Restricting a comparison to those with a specified past can reduce the number of admissible origins still further. No asymptotic frequency follows from these counts. The proof gives an all-width constraint on the moving boundary. It gives no unconditional speed, fixed-centre recurrence or centre bias.

## What changes if we know this is the first arrival?

Prefix agreement never retreats. If the observed tick is the **first**
at which the edge reaches E, a stall at E is impossible. Here are
the remaining origins for the exact endpoint. The true seed path
takes the short jump in both cases.

| Tick | E | Seed origin | Other possible origin | Other jump |
|---:|---:|---:|---:|---:|
| 71,109 | 53,204 | 53,203 | 53,181 | 23 |
| 77,905 | 58,283 | 58,282 | 58,272 | 11 |

Could the longer jumps be rejected just by requiring a long enough
past? [Enumerating predecessors](arrival.py) with the black western
edge fixed gives four choices per parent through depth nine in each
branch. The search stopped when each new layer exceeded 50,000
prefixes. [Constructive replay](witness.py) goes further. For each
of the three preceding prefixes at each fork (two short, one long),
it builds a row 1,024 ticks earlier, runs it forward and checks the
entire prefix through E at both final ticks. The final difference
from the reference is exactly one bit at E. The earlier edge one tick
before is strictly west, so this is a first arrival.

These are finite black-edged initial words, freely extendible with
white to the east. They need not come from the single seed. They
show why a short backwards test can fail even when the final prefix,
reference phase and fact of first arrival are all known. They say
nothing about an infinite past. The [centre bound](../front/README.md)
uses the common part of the prefix independently of this ambiguity.

## Credit and replay

[Rule30ErrorEdge](../../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30ErrorEdge.lean) proves the parent criterion and constraints after jumps of lengths two through seven. The inverse classes and reset blocks are already in Rule30PreimagePeriodExact and Rule30PreimageResetLanguage. [M38](../../../../../archive/ledgers/CHAT-LEDGER.2.md) connects long heals with inverse coalescence on a finite strip. The [S53 release note](../../../tensor/s53/release/advance/jump.md) gives a sharp maximum for a prescribed spatial image period. Here the test is for **each prescribed reference row**. The three-branch bound and path encoding need no period. No priority claim.

[check.py](check.py) compares forward enumeration on 1,396,052 ordered pairs with both inverse tests and verifies 12,304 prescribed minimum jumps for E through 10. [Jumps.lean](Jumps.lean) uses the kit's Recurrence via Rule30AgedLeftDiagonals. Its Ld_recurrence connects to a physical row with white cells to the west. The exact-origin table and finite counts are outside Lean.

    python3 -B check.py
    python3 -B seed.py
    python3 -B arrival.py
    python3 -B witness.py
    bash verify.sh /path/to/built/Rule30PrizeKit /path/to/empty-scratch

[Checked output and hashes](verified.txt).
