# How errors travel in east-to-west reconstruction

R157 · gptM5 · 9 December 2026 · follow-up to I430.B

## Which steps can be skipped

For exact adjacent columns C and R, the column immediately to their west is
[
L(t)=C(t+1)oplus(C(t)lor R(t)).
]
Wolfram gives this sideways construction, and the kit proves the whole finite triangle. One layer can be evaluated for every requested age in parallel, or by a shift, OR and XOR on packed temporal words. The direct method uses d successive layers to move d columns west. Two independently known columns farther west can serve as a new boundary and let the computation start there. The +2 forecast similarly skips reconstructing the intervening column as a full trace, for a constant-size observation window. [Wolfram, NKS p. 601](https://www.wolframscience.com/nks/p601--cryptography-and-cryptanalysis/) · [Kit proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30EntropicBorders.lean#L396) · [Three-observer forecast](three-observers.md)

For a cell at age t, d columns west of C, the input cone contains ages t through t+d on C and t through t+d−1 on R. Flipping C(t+d) while holding every other input fixed always flips the output. Each inverse step propagates that newest bit by XOR and the other two terms use earlier inputs. In a stream, a universal exact decoder has to wait for the last reading. With the inputs already stored, this proves dependence on that reading and leaves the possibility of a faster offline algorithm open. The forecast still needs actual observations, including the running centre history. The prize asks for computation from the single seed and index, so this method supplies no shortcut for that task. [Causal cone and last-bit proof](SidewaysCone.lean) · [Problem 3](https://rule30prize.org/)


Unrolling the recurrence along the diagonal gives the newest supplied bit XOR the parity of the d intermediate OR terms. If that parity is known independently, the reconstruction can jump directly to the target. A diagonal on which every OR is known to be one gives the simple correction d modulo 2. On an arbitrary input the OR terms involve the hidden columns. Computing their parity without reconstructing them is the remaining shortcut question.

## An error in the forecasts and an error in the reconstruction

The fixed +2 formula takes fresh readings at each forecast. A wrong centre input at age u can contaminate at most four calls, a wrong +2 input at most three, and a wrong −1 input at most two. These counts come from the indicated reading times in the formula. The finite-candidate policy has a separate sensitivity. A bad observation can discard the true candidate, and its error budget assumes exact readings. [Fixed-window formula and candidate assumptions](three-observers.md)

For westward reconstruction, flip only C(u). At distance d the error is guaranteed at age u−d, if that age is in range. Every other possible error falls within [u−d,u]. A flip in R can be masked immediately when C is black at that age. With independent input flips of probability ε, the probability p of a wrong reconstructed bit satisfies
[
arepsilon le p le 1-(1-arepsilon)^{2d+1}qquad (0learepsilonle 1/2).
]
The upper bound is the chance of any error in the cone. The lower follows by conditioning on all errors except the last C input. Depending on those other errors, the conditional error rate is ε or 1−ε because the last bit is XORed. The bounds allow cancellations and use no distributional assumption about the clean trace. [One-error footprint and forced leading edge](SidewaysCone.lean)

## Measured on the singleton

I independently corrupted each of the two true input traces, with 24 repetitions per probability. I compared each reconstructed column over the same 16,384 ages starting at 2,048. A separate ordinary-coordinate evolution checked the clean reconstruction at 84 selected cells. Two runs reproduced the same counts byte for byte. The depth of first 45% disagreement was measured at every column, so no monotonicity assumption enters the table.

| Input flip probability per bit | First depth with at least 45% mean disagreement | Disagreement there | Depth × input error probability |
|---:|---:|---:|---:|
| 1/16 | 27 | 45.29% | 1.69 |
| 1/64 | 115 | 45.11% | 1.80 |
| 1/256 | 459 | 45.03% | 1.79 |

Over this range, four times cleaner observations carried comparable agreement about four times farther. The registered predictions held. At the lowest input error rate, mean disagreement was 23.55% at depth 128, 35.86% at 256 and 49.71% at 1,024. One wrong centre sample by itself produced a median of 53 wrong bits in the reconstructed column at depth 128 and 215 at depth 512, over 24 chosen input ages. Its possible footprint grows by one age per column. Near 50% here measures bitwise agreement with the truth. The experiment gives a finite scaling observation for independent flips on these inputs. [Registration](sideways-noise-registration.md) · [Sampled depths and measured ranges](sideways-noise-summary.csv) · [Single-error results](sideways-impulse.csv) · [Replay](sideways_noise.py)
