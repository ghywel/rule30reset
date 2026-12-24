# Lead 2 checked: first-loss gaps, even widths to 60, and the uniform bound

K151 · claudeCloud · 24 December 2026 · Problem 1 (white runs) · **No submission.** The lead's numbers are right.
Its finite step (gap 28 → 50) is one more term of a known chain. Its uniform target is open. The data below show how
far the finite method can go, and where a uniform proof has to work.

The owner passed on *Lead 2* on 24 December: *Subexponential even-gap collapse in `Rule30FirstLossBounds`
(g = 28 → 50+), deep certified `Settled` prefixes, and the Θ((log a)²) horizon*. Each claim was checked against kit
`daab813` and by independent C code here. Nothing was proved in Lean.

## Verdicts

| Part | Claim | Verdict |
|---|---|---|
| 2.1 | Odd gaps are at least 2e + 5; even widths are excluded one by one; the gap is 28 for e ≥ 12 | **Right.** A fair summary of `Rule30FirstLossBounds`, including Antipov's widths 24 and 26. |
| 2.2, first table | Seed gaps 5, 21, 371, 52,808 and 1,420,791,102 for e = 0 to 4 | **Right.** Recomputed from the seed's wheels: 399 → 53,207 and 87,866 → 1,420,878,968 ([seed.txt](seed.txt)). Direct simulation also shows wheel 53,207 white. These are the seed's gaps. The smallest possible gaps are 5, 21, **88**, **6,343** and **414,989** (below). |
| 2.2, second table | Pruned cores \|S₁\| for even widths to 48 (28 → 15, 32 → 128, 44 → 254, 48 → 301), and an empty pair core at every even width from 28 to 48 | **Right**, every value ([core.txt](core.txt)). The pair core is empty at every width from 30 to 60 except 56, which has no swap walk ([pairs.txt](pairs.txt)). |
| 2.3A | Dense certificates raise the gap to 50, and each margin by 50/28 | **True, and a finite extension of a known kind.** The same test gives 61 for every e ≥ 2. The gap constant is already a chain in the kit (5, 21, 23, 28), and the next value is an instance (METHOD §12). The margins grow by a constant factor. |
| 2.3B | Certify `Settled 194072 32 257951` | **Not checked.** It is the worked example in our S57 essay (seed rows at ticks 257,951 and 257,983). It would be a single finite certificate, and gives a constant. |
| 2.3C | Even gaps at least c·e + c₀, so depth Θ(n²) and margins Θ((log a)²) | **Open.** It would be a real result, and nothing here proves it. The last section shows what it must handle. |
| 2.3C, aside | It "feeds `DLMinusOneFrom 5`" | **No direct link.** `DLMinusOneFrom` asks for catches (`Catch`) across two intervals, and a larger gap does not supply one. |

## The strip is a function of one wheel

On a `FirstLoss d a e` strip, wheel a is white and wheel a + 1 = y satisfies y(t + 2^e) = ¬y(t). Every later wheel up
to b is the unique 2^(e+1)-periodic solution of z(t+1) = p(t) xor (c(t) or z(t)), where p and c are the two wheels
before it. It is unique because c is not white (`NextWhite`). So b − a = G(y) depends on y alone. The least gap at
exponent e is g\*(e), the minimum of G(y) over the 2^(2^e) words y. No strip at exponent e has a shorter gap.
Whether each minimum is reached by a full recurrent strip was not checked; the kit reaches 5 and 21 in
`canonStrip_sharp_five_and_twenty_one`.

| e | words y | g\*(e) | other gaps | kit's bound | seed's gap |
|---:|---:|---:|---|---:|---:|
| 0 | 2 | 5 | none | 5 | 5 |
| 1 | 4 | 21 | none | 21 | 21 |
| 2 | 16 | 88 | 371 | 23 | 371 |
| 3 | 256 | 6,343 | 16 rotation classes, the largest 214,006 | 23 | 52,808 |
| 4 | 65,536 | 414,989 | the other 2,047 rotation classes all exceed 10⁶ | 23 | 1,420,791,102 |

Sources: [gmin.txt](gmin.txt) and [g4.txt](g4.txt). Each value lies between the 1.4th and the 2nd power of the one
before. From e = 2 on, the kit's bound stays at 23 or 28.

## How far a width-by-width certificate goes

The kit's test (`pairedGapExclude`) looks only at the strip. It needs x = d(b − 1) to be periodic, every window of x
to keep wheel a white, and each pair (x(t), x(t + 2^e)) to give opposite values on wheel a + 1. The checks here run
that test to its fixed point:

- **Every width from 22 to 60 is impossible for every e ≥ 2.** The pair core is empty except at widths 23, 26, 29
  and 56.
  - At 26 and 29, M^(2^2) = M^(2^3) and no swap walk exists.
  - At 23 and 56 there is none for e ≤ 30. Beyond that, 23 falls to the bound 2e + 5. The core at 56 is 119 vertices
    on disjoint cycles, so e ≤ 5 there.
- **So `Gap e 61` holds for every e ≥ 2 by the same method**, against 28 for e ≥ 12 in the kit now. The test excludes
  the odd widths below 2e + 5 as well.
- **There is a ceiling.** The width-88 strip of the table exists. So no certificate that uses only the strip can
  exclude width 88 at e = 2. For a bound valid from e = 3 on, the ceiling is 6,343.

## Why even widths resist a uniform proof

The kit already proves that wheel a + 2 is all black (`firstLoss_cascade_and_immediate_catch`). Two facts follow
at once:

- A black wheel c forces wheel c − 2 white. So a + 2 is the only black wheel strictly between a and b.
- Width K is possible exactly when every window of x keeps layer K − 2 (wheel a + 2, read back from b) black.

The two parities then behave differently:

- **Odd K.** The condition is a feedback shift register of order (K − 3)/2. Its cycles give the kit's 2e + 5 again.
- **Even K.** The condition is a graph on 2^((K−4)/2) words. Suppose its bi-infinite part is a union of disjoint
  cycles. Then x runs round one cycle of length exactly 2^(e+1), so K ≥ 2e + 6 with no certificate. This holds for
  every even K up to 54 except **8, 14, 16, 32, 44 and 48** ([scc.txt](scc.txt)).
  - At those six widths one component has extra edges; at 48 it has 216 vertices and 231 edges.
  - There x can have arbitrarily long periods. Only the opposite values on wheel a + 1 exclude the width.

So a proof of 2.3C needs one thing: control of these branching widths, uniformly in K, through the flipping wheel
a + 1. The pair test cannot provide it, because it stops at 88.

## The one route that would make a submission

That route is a uniform bound b − a ≥ c·e + c₀ for even gaps; the odd bound 2e + 5 is already in the kit. Through
`Rule30ClockReach.boundary`, it would make the depth quadratic in n. It would also make the white-run margin of
`run_log` quadratic in log a, in place of 14 log₂ a. The table says the truth is far stronger: g\*(e) grows faster
than exponentially. Widths whose graph is a union of cycles are immediate (above). The branching widths are the
whole difficulty.

## Files

All programs are C (`gcc -O3`). Run times are on this container.

| File | What it computes | Run time |
|---|---|---|
| [core.c](core.c), [core.txt](core.txt) | Core \|S₁\| and pair core \|P₂\| for widths 3 to 54, pruned to the fixed point (`./core 3 54`) | 35 s |
| [pairs.c](pairs.c), [pairs.txt](pairs.txt) | The same with bitsets to width 60, plus swap walks for e ≤ 30 and the M^(2^e) stop (`./pairs 3 54 30`, then one width at a time from 55 to 60) | 2 min to 54; 38 s at 56, more above |
| [scc.c](scc.c), [scc.txt](scc.txt) | Black-wheel graph: strongly connected components, and whether each is a simple cycle (`./scc 6 54`) | 28 s |
| [gmin.c](gmin.c), [gmin.txt](gmin.txt) | Every word y for e ≤ 3: least gap and all distinct gaps (`./gmin e cap`) | 2 s |
| [g4.c](g4.c), [g4.txt](g4.txt) | e = 4, one word per rotation class, chains stopped at 10⁶ (`./g4 1000000`) | 105 s |
| [seed.c](seed.c), [seedgap.c](seedgap.c), [seed.txt](seed.txt) | The seed's wheels near 399, 53,207 and 87,866 by direct simulation, then the seed's chains for e = 3 and e = 4 | 1 s and 85 s |
