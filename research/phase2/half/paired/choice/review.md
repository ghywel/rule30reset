# Reading Gemini Part V

R404 · [Forecasts](README.md) · [Proof](proof.md) · [Reproduction record](verified.txt)

## What carries over

The supplied report is *Coincidence in Recursively Generated Integer Sequences*, Part V, with the digest in [the plan](plan.md). The report contains local links to programs on another system. We used our own implementations. No raw period-32 sample was supplied.

**Theorems 16 and 17.** The correction is right. Start with the fork white. It stays white precisely while its two western inputs agree at each update. A discrepancy relative to their common wheel toggles the next cell once, even though both western inputs differ from their targets. At a last black tick s, with δ the mismatch at the immediate western input and Π its subsequent mismatch parity, the chosen bit is 1 XOR δ(s) XOR Π at phase s. If there was never a black tick, start from the actual child at tick zero and apply all toggles. This is the earlier last-reset law recorded in [P202](../../../../../PRIOR-ART.md#p202--2026-12-23--paired-differences-behind-a-permanently-white-diagonal). The adjacent swap and five late differences match [R402](../README.md). Part V gives welcome independent confirmation.

**One material error in §4.** For entry 0x03ff, thirteen of sixteen starts need a later toggle. **Zero of sixteen choose the lighter wheel.** Removing the launch rotation gives 0xf7b0 in all sixteen, of weight ten. For thirteen starts the aligned last phase is 0 and (δ,Π)=(0,1). For three it is 3 and (δ,Π)=(1,0). Both effects must be accounted for at their own clock phases. [Direct histories](examples.py) verify the entire western prefix returns. At the first white tick after each of the thirteen late cases the actual and settled words at distances 1 through 5 are 11110 and 00001. This is precisely the smallest one-pulse example in R402. At the following tick the whole west agrees.

An actual 13/16 light example is 0x1775, with choices 0x111c and 0xeee3. Entry 0x1abb has the converse behaviour to 0x03ff. All aligned last phases are 13, yet eleven starts select 0xcf4c and five select 0x30b3. Across the original 202 orbits, 14 vary the aligned last phase while keeping the branch, six change branch at a fixed last phase, and 21 vary both. None of the 27 changes of branch in this window requires a late toggle. A common final choice alone cannot establish that transients merged.

## Counting without a probability assumption

[drives.cpp](drives.cpp) backs up from each nonzero exit B next to a white wheel until it reaches the preceding white. For a pair (b,c) of wheel labels the previous label is rotR(c,1) XOR (b OR c), where clock bit zero is the low bit. This fills a bijective period-16 table. Keep even B and different outgoing return lengths. Pin the earlier white and following entry at positions 0 and 1, set the remaining initial cells white and evolve. L counts steps from the entry to the next white, at f=L+1. Each return is checked on the whole simulated strip, including the child. [report.py](report.py) groups by rotation and measures the endpoints attained by choosing one phase per orbit.

| Experiment | Shorter next return | Lighter child among unequal weights |
|---|---:|---:|
| L=500…8,000, all phases | 1,695 / 3,232 | 1,578 / 2,576 |
| L=200…24,000, all phases | 4,642 / 9,064 | 4,487 / 7,176 |
| Wider window, smallest numeric entry in each orbit | 292 / 569 | 283 / 451 |
| Wider window, range over every choice of representatives | 265…316 / 569 | **264…302 / 451** |

The larger window contains 564 classes of size sixteen and five of size eight. In 264 of the 451 classes the lighter branch wins on **every** phase. In 149 it never wins. The remaining 38 vary. Thus the lower bound is 58.54%, even allowing an adversarial choice of one representative per class. The shorter-route interval contains one half. The exact results neither prove a global rate of 50% nor supply a probability distribution on single-seed forks. Distinct classes alone do not justify independent fair-coin tests.

**Why counting all zeros at the last pulse misses the mechanism.** In the smaller window all 1,871 cases where δ(s)=1 occur on a 01 transition of B. In the wider window the count is 5,217 of 5,317. In the smaller window the changed input therefore samples a subset of the support of B, where the candidate wheel has exactly as many ones as zeros over the full support. The “unpinned” phase explanation in Part IV does not account for that selection. A different checkpoint, the first match T through f−2, gives an exact test ([proof](proof.md)).

| Drives | J=3 lighter / unequal | J=3 net lighter minus heavier | Total net |
|---|---:|---:|---:|
| Original window, all phases | 805 / 1,088 | +522 | +580 |
| Wider window, all phases | 1,960 / 2,898 | +1,022 | +1,798 |
| Wider window, smallest entries | 125 / 186 | +64 | +115 |
| Fresh period-32 sample at distance 1,500 | 127 / 190 | +64 | +84 |

J=3 means the farthest remaining western error one tick before T is at distance three. This is an accounting identity by subgroup. It does not measure how often the single seed must produce that event. At J=3, if B has k consecutive white phases from T then C starts a run of k+1 whites. In the wider canonical sample the lighter counts for k=1, 2, and ≥3 are 49/86, 35/54 and 41/46. The strength varies by sample. In particular the 90% share of the original net excess drops to 56% with the larger canonical set.

**A useful near coincidence.** Suppose each canonical fork chose a uniform phase and took the candidate with a zero there. The expected lighter counts would be 279.94 and 297.41 in the two canonical samples. At the actual first match T, always choosing zero instead gives 297 and 319. The four-cell law corrects those to 283 and 298. The closeness of the first and last numbers hides two effects of opposite sign.

## Independent period-32 check

Use the C++ mt19937 sequence with seed 403. Take 512 nonzero even B with unequal child weights, skipping cyclic duplicates and any earlier white in the 1,500-step inverse segment. There were zero earlier-white exclusions. At each listed distance, pin the two recovered boundary words and try a white and a black initial interior on the **same** exits.

| Inverse steps | Light with white interior | Light with black interior | Different outcomes on paired starts |
|---:|---:|---:|---:|
| 8 | 321 | 310 | 169 |
| 32 | 303 | 301 | 118 |
| 128 | 278 | 278 | 124 |
| 512 | 303 | 291 | 72 |
| 1,500 | 298 | 299 | 63 |

The white run at 1,500 gives 58.20%. Gemini reports 306/512 for its sample. We cannot check the exact 306. In our run four launches have late differences and two of them reverse the initial assignment. This is compatible in scale with the reported effect. The distance-128 example shows why equal aggregate rates are a weak test of identical behaviour. The stronger test is what forces agreement for an individual fork.

## Paired edits at a common last black tick

In R402 the forecast begins on the first white tick. To move it back a tick, require P₀=1, the same P₁ in both starts, a white fork from the next tick onwards and eventual agreement west of the fork. Let m be the farthest distance where the two starting rows differ. Keep all other cells equal. The reset writes the same child bit. To choose oppositely the remaining paired pulse word must have odd parity.

| Restriction | Least possible m | Distances of the changes in a witness |
|---|---:|---|
| Any edits | 8 | 3, 4, 6, 7, 8 |
| Same population | 10 | 3, 4, 5, 6, 9, 10 |
| One flip | 11 | 11 |
| Swap | 12 | 9, 12 |
| Adjacent swap | 18 | 17, 18 |

[reset.py](reset.py) checks all reachable odd-parity vertices of the [R402 graph](../proof.md) at m=1…18. A vertex holds the first ceil(m/2) immediate-neighbour samples after the reset. Invert at the reset using Pⱼ₊₂(s)=Pⱼ(s+1) XOR (Pⱼ(s) OR Pⱼ₊₁(s)). Since P₀(s)=P₂(s)=1, P₁(s) has no effect on the other reconstructed sites and may be fixed to zero. The samples suffice through Pₘ₊₂(s), since the largest post-reset index needed is m. Agreement at m+1 and m+2 propagates farther west by the inverse recurrence. Thus every admissible start is tested. Explicit finite founders and full forward checks at f=53,207 prove attainment. The original swap was five ticks before the common last pulse, so its distances address a different question.
