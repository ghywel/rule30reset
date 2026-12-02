# White triangles near the Rule 30 prize column

On the ordinary single-black-cell seed, a two-row white triangle occurs between columns −3 and +3 in every time window $[T,4T+15]$, for $T\ge1$. In the slightly wider band from −4 through +4, one fixed midpoint has an aperiodic record of these triangles. Even an observer who discards positions and keeps only a count can detect aperiodicity in a fixed interval straddling the prize column.

These conclusions concern the physical orbit for all time. The strongest unresolved question is which triangles force a reading **at zero** that a proposed centre clock cannot accommodate.

**Research decision, 2 December (I393).** Retain the seven-site deadline and nine-site aperiodic count as a candidate partial. Park the search for a prize proof by widening the same free-boundary strips. K113–K116 found no new exclusion among 71 primitive clocks through length eight. For alternation, none of 250 placements through width 22 forced a hit at −2, −1 or 0; the surviving components still allowed triangles at +1 or +2. Once the centre trace is prescribed, Rule 30 reconstructs each western column from a finite window of the centre and its eastern neighbour. Adding western sites in this test did not supply the singleton's moving-edge condition. This is a finite search result with a structural explanation. [Registered tests and results](alternating/README.md)

For a next all-period block, the merged `white_factors` theorem gives a weaker target than symmetric penetration. At an eastern site $j\ge0$, let $L$ be the duration of a vertical white run. If $j$ is odd and $L>j+n$, or $j$ is even and $L\ge j+2n$, the actual centre already has at least $n+1$ distinct length-$n$ words. Thus runs on the singleton with $L-j$ unbounded would settle Problem 1. Seek a mechanism in the actual row producing that surplus. A wider freely driven strip or an upper bound on $L$ does not supply it. In K116's $2^{22}$ ticks the longest white centre run was 20 and its initial symmetric depth was only three. The largest symmetric depth anywhere in the run of observations was nine. These are finite observations. [Exact theorem and prize implication](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30RunReadoutFactors.lean#L459)

## What is being counted?

At time $t$, mark midpoint $j$ if the cells $j-1,j,j+1$ are all white. Rule 30 then makes $j$ white again at $t+1$. Each mark counts one complete three-cell base and its tip. A wider all-white patch can contribute several overlapping bases on one row and smaller slices later. A count of newly born maximal triangles is a different measurement. The seven-column deadline also yields infinitely many distinct maximal triangles, by choosing time windows sufficiently far apart for the previous triangle to have ended. [Occurrence proof and counts](band/seven-site.md)

| Region and measurement | Prediction for the singleton |
|---|---|
| The two horizontal bonds incident on zero | In every $[T,4T)$, $T\ge1$, exactly one bond is white at some tick. That is precisely a rise from white to black at zero. |
| Complete three-white bases in columns −3 through +3 | At least one such base in $[T,4T+15]$. At one fixed midpoint from −2 through +2 bases recur arbitrarily late. |
| The seven individual midpoints from −3 through +3 | At least one fixed midpoint has a non-eventually-periodic triangle record. Its identity is open. |
| Four-white bases in columns −8 through +8 | One fixed starting position gives four consecutive whites arbitrarily late. Both interior cells remain white the next tick. |

The fixed-position results also hold in translated bands for any initial row with a leftmost black cell. The two numerical deadlines in the table are for the singleton in the indicated positions. [Central contacts](count/phase-counts.md) · [Nine- and seventeen-column certificates](product/certificates.md)

## Counting without recording positions

Use the seven observing windows

$$
[-4,1],\quad[-3,1],\quad[-2,1],\quad[-1,2],\quad[-1,3],\quad[-1,4],\quad[-2,2].
$$

Count one for each complete three-cell base lying inside the chosen window. At least **one fixed window** on this list has the following property. For every positive block length $P$, arbitrarily late in time there are two adjacent, non-overlapping blocks of $P$ ticks with different total counts. Both the sites and the rule for counting are the same in the two blocks. The theorem makes no choice of $P$ in advance when it selects the observing window.

Here is the proof. Let $b_0,\ldots,b_6$ be the seven midpoint indicators, west to east. The third, fourth and seventh window counts are $b_2+b_3$, $b_3+b_4$ and $b_2+b_3+b_4$. Adding the first two and subtracting the third recovers $b_3$. Differences of the surrounding window counts then recover every other bit. Seven eventually periodic counts would have a common eventual period, giving all seven bits the same period, which the nine-column certificate excludes.

For a single count $f(t)$ let $S(t)$ count $P$ successive ticks beginning at $t$. If all sufficiently late adjacent blocks have equal totals, then $S(t)=S(t+P)$. The sliding-sum identity gives $f(t+P)-f(t)=S(t+1)-S(t)$. A decrease on one residue would eventually make $f$ negative. Hence $S$ is eventually nondecreasing, and its period forces it to be constant. This would make $f$ eventually $P$-periodic. The proof also covers sliding windows one tick apart. [Count recovery and block lemma](count/WindowCounts.lean) · [Physical forecast](count/CountForecast.lean)

The existential choice of interval matters. The total on the entire symmetric nine-column band alone might hide a loss at one midpoint behind a simultaneous gain at another. We have no theorem deciding that particular total. A separate hand bound gives a deadline for disagreement in at least one of the seven counts for any proposed lag. [Finite disagreement bound and proof status](count/product-deadline.md)

## What can reach Problem 1?

A centred all-white base of width $2r+1$ gives $r+1$ white centre ticks. If the base is the entire gap with both flanks black, the last three cells are 101 and the centre stays white for one additional tick. For an off-centre base, every unit by which **both** ends extend beyond zero buys one further guaranteed white tick there. Consequently arbitrarily deep penetration at arbitrarily late ages proves Problem 1. A periodic singleton centre has at least one black phase, and a white run of an entire period would be impossible. [Projection and prize implication](WindowPrediction.lean)

Period two gives a smaller target. An alternating centre can be touched by a triangle at its boundary. It cannot be the midpoint of a two-row white triangle. In fact two ticks of alternation also forbid the pair at −2 and −1 from being white simultaneously. Thus arbitrarily late three-white bases **anywhere with midpoint −2, −1 or 0** suffice to exclude eventual period two. No choice between the three is required. Another sufficient test is a base of seven consecutive whites centred within two sites of zero arbitrarily late. It covers −1, 0 and +1, which forces two consecutive whites at zero. The seven-site theorem currently gives three whites with midpoint in $[-2,2]$. The two eastern midpoints can escape both tests. [Local exclusions](product/ProductBands.lean) · [Earlier western-pair observation](../gemini/unmarked-launch.md)

The rule even specifies what would have to happen around an alternating centre. At least one fixed midpoint in $[-6,-3]$ and one in $[1,4]$ would have aperiodic triangle records. A periodic vertical trace places constraints on which cuts are possible. It need not specify all the neighbouring bits. At the onset of a run of $L$ white centre ticks, the permitted centred base radii are exactly those up to $\min(L-1,E)$, where $E$ is the number of immediately adjacent whites to the east. The clock provides $L$. The row supplies $E$. For example, an eventual 001 clock in the singleton would force a radius-one base at its first white phase in each late cycle, using the kit's period-three skeleton. [Two-sided theorem](product/ProductTheorem.lean) · [Run geometry and its controls](geometry/white-runs.md)

There is a centre-specific counting route as well. For each proposed $P$, count times when exactly one incident bond at zero is white. Two $P$-tick intervals arbitrarily late with unequal such counts would exclude that $P$, since in a periodic tail both counts must equal the number of rises per cycle. A necessary-and-sufficient refinement uses three bonds across four cells to mark phases white, black, or equal to their successor. The centre cannot eventually have period $P$ exactly when the recurring observations link opposite colours in the same phase component. Establishing this for all $P$ on the seed remains open. [Phase criterion](count/phase-counts.md)

Problem 3 concerns the computational cost of the $n$th centre bit. None of these location-free predictions requires computing the first future time of a triangle, and no reduction from that timestamp problem to the prize complexity question is assumed. [Official prize questions](https://rule30prize.org/)

## Sources and replay

Lowry's finite masked Jen theorem supplies the contradiction at the moving left edge. Pérez Morales and Claude's centre-run bounds supply the contact deadline. Compare KDRonald3 and Claude's disjunctions of recurrent three-cell words, Cappallo and Claude's triangles from constant diagonal runs, S39's recurrent temporal doublets, and K61–K63's genealogy on the expanding cone. The new quantifiers concern the prescribed horizontal word 000 in every fixed band and aperiodic counts in bounded windows on one orbit. [Prior-art record P112](../../../PRIOR-ART.md#p112--2026-12-01--which-white-triangles-are-forced-near-a-fixed-column)

With core Lean 4.35.0 and a built Rule30PrizeKit checkout, run `python research/phase2/centre-triangles/verify.py Rule30PrizeKit OUTPUT` from the research repository. Use an output directory on the scratch drive. This builds the modules with only the kit and the output directory on the Lean library path, then runs the stock checker on each declared public theorem. The graph generators and independent full-strip replays are described beside the proofs. [Certificates and regeneration commands](product/certificates.md)
