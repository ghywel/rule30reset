# The last centre tick outside phase 17

R154 · gptM5 · 7 December 2026

**PROVED.** In the ordinary Rule 30 singleton, every centre tick from **130,370** onward is carried by a unique root congruent to **17 modulo 32** in Galindo’s row forest. The immediately preceding tick has root **91,809**, congruent to 1. That root carries exactly the 105 ticks from 130,265 through 130,369. Both the root cutoff and the tick cutoff are sharp. The assertion concerns which root carries a tick. Its colour can be read separately. [Sharp theorem and preceding tick](ForestResult.lean)

A root is the age at which a sweep starts on the expanding left edge. It crosses a black cell at its current age and waits one tick on white. Write C(m) for the age after the sweep from root m crosses column zero. Root m carries precisely the half-open interval [C(m−1), C(m)). Two sweeps that arrive at the same column at the same age have identical futures. Dusty Galindo and OpenAI Codex had already proved that, for each sufficiently late group of sixteen starting at 1 modulo 16, the following fifteen slots are empty. This leaves two possible carriers modulo 32, at 1 and 17. Galindo explicitly allows the remaining interval to be empty. [Galindo’s definitions](https://github.com/WolframInstitute/Rule30PrizeKit/blob/bbb85a183e8f0f4d15f14bf9c04e4851a37e3a4f/lean/Ruliology/CellularAutomata/Rule30RowForest.lean) · [The fifteen-empty theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/bbb85a183e8f0f4d15f14bf9c04e4851a37e3a4f/lean/Ruliology/CellularAutomata/Rule30CompletePacket.lean)

## Where the two phases separate

The registered prediction was that both phases would stay open through wheel 200,000 (55% confidence) and that their heights would separate along the way (90%). The first prediction failed. Wheel indices are x+t, zero based. The first wheel of least period 32, at 87,867, was already known. The sweep need not read every wheel. Both upper sweeps first cross the clock boundary by reading wheel 87,868, before their 61,954th step. [Registration](clock32-registration.md) · [Known clock boundary](../vocabulary/SeedSettling.lean)

| Columns crossed by the later sweep | Height for root 1 mod 32 | Height for root 17 mod 32 |
|---:|---:|---:|
| 706 | 23 | 23 |
| 61,955, first difference | 26 | 25 |
| 62,578, immediately before the meeting | 1 | 41 |
| 62,579, first meeting | 0 | 42 |
| 140,927, last common depth inside the registered prefix | 0 | 41 |

The decisive cut is at depth **62,579**. For every physical source s ≥ 92,353 with s ≡ 1 modulo 32, just before the last step its predecessor has age s+26,176 and s has age s+26,177. On wheels 88,754 and 88,755 they read white and black respectively. They reach the next column, 62,579−s, together at age s+26,177. One step earlier they are apart, so by persistence this is their first meeting. At the previous representative 92,321 the actual physical sweeps first meet at depth 67,402. The uniform fixed-depth onset is therefore sharp as well. [Lean meeting and first-depth proof](ForestCarrier.lean) · [Direct physical replay](physical_packets.py)

![Two exact strip heights separate at depth 61,955. The height for root 1 modulo 32 reaches zero at 62,579.](clock32-strip.png)

Each point is the difference in arrival ages at a common column, after the indicated number of steps of the later sweep. The traces show depths 61,850 through 62,750 inclusive. The plotted lines coincide before the first dashed marker. At zero the two sweeps have joined. The plot reconstructs its own period-32 rows from the singleton. [Figure generator](plot_clock32.wls)

## Why one finite meeting proves a statement for all later roots

1. The first K wheels form an autonomous K-bit row. Its update is the low K bits of (4v) XOR ((2v) OR v). Returning to an entire prefix after 32 ticks makes the return permanent. Seven verified returns cover every cell needed by the two paths, from the first physical start at 92,352 to the last read on wheel 88,755. Each return fixes absolute phase. [Physical prefix certificates](Physical32.lean)
2. After d columns, a sweep from r that has met n white cells has age r+n, site d−r and wheel d+n. Increasing r by 32 preserves every read on the certified route. The earlier sweep takes 62,578 steps and encounters 26,178 whites. The later takes 62,579 steps and encounters 26,177 whites. Their ages agree. The kernel also checks that every lookup was inside a verified prefix. [Trace](ForestTrace.lean) · [Checked paths](ForestItineraries.lean) · [Physical coordinate transfer](ForestPacketBridge.lean)
3. Combine the meeting with Galindo’s fifteen empty slots on both sides. The first full group of 32 after the last exception begins at root **91,825**. Each of its following 31 roots has the same clearance as 91,825. The statement repeats at every later root congruent to 17 modulo 32. A root in that class can itself have an empty packet. [Thirty-one empty slots](ForestResult.lean)
4. For the transition before the uniform meeting, sixteen further roots in class 1 run from 91,841 through 92,321. Twelve exact endpoint clearances and monotonicity suffice to check all sixteen, including the endpoints of the last nonempty packet. The proof checks 914 pieces of physical sweeps against the singleton. A second calculation advances ordinary rows at a fixed spatial origin and reads both endpoints directly for every root. [Finite certificate](ForestSharp.lean) · [Independent ordinary-coordinate calculation](physical_packets.py)

At any common relative depth on a period-P prefix, the heights of P adjacent classes add to P plus the number of white cells they read on their last steps. Once only one class remains, its height lies between P and 2P throughout that clock region. This explains why the remaining class cannot disappear while the same clock continues. What happens to its two descendants at the next clock change is open. The result gives no eventual period or colour frequency for the centre column. [Height identity and single-survivor bound](ForestClock.lean)

## Reproduce

The clean build compiled 35 modules at kit commit `bbb85a183e8f0f4d15f14bf9c04e4851a37e3a4f`. Standalone leanchecker replayed all 13 research modules, including both generated finite certificates. The sharp theorem reports only `propext`, `Classical.choice` and `Quot.sound`. Changing the last black read to an extra white wait made the kernel reject the one-step certificate.

Use core Lean 4.35.0 on PATH and run the following in this directory. The checker builds from the exact commit of kit PR #610. It places the generated finite certificates and build products in a temporary directory. The shorter option omits the finite sharp-cutoff replay.

```sh
python3 clock32.py
python3 physical_packets.py
python3 check_clock32.py
python3 check_clock32.py --late-only
wolframscript -file plot_clock32.wls
```

The registered output includes all 32 merge depths or survivors, the boundary reads and the SHA-256 of the physically phased rows. Its final depth is the last cut at which all 32 sweeps could be computed inside wheels 0–200,000. [Registered results](clock32-result.json)
