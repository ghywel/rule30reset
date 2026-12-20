# Checks and attribution

The working directory for both scripts is this directory. Choose new
output paths. No generated build objects are needed in the repository.

    bash verify.sh BUILT_KIT_ROOT NEW_LEAN_OUTPUT
    bash run.sh NEW_COMPUTATION_OUTPUT

## Kernel checks

The first script uses the existing kit build at 056463a, Lean 4.35.0,
warnings as errors, leanchecker and the kit's Check.lean partial checker.
Each declared headline passed, with only standard axioms. The 456
constants are the sum of the checker counts for these eleven modules.

| File | Headlines | Constants | Main result |
|---|---:|---:|---|
| [Last](Last.lean) | 11 | 54 | First onset, reversal alternative, joint changes and Problem 1 equivalence |
| [Cross](Cross.lean) | 4 | 30 | Western parity, white-entry alternative and unconditional window |
| [WestEntry](WestEntry.lean) | 5 | 25 | Sharp exception for entry into white |
| [EntryStreams](EntryStreams.lean) | 8 | 45 | Two one-bit channels, necessity of four labels |
| [EntryRecovery](EntryRecovery.lean) | 7 | 29 | Backward recovery and a white phase with an aperiodic channel |
| [EntryZero](EntryZero.lean) | 4 | 30 | Both colours in every specified window |
| [Counterfeit](Counterfeit.lean) | 6 | 63 | Exact onset behind any finite observation and sharp example |
| [ConstantExtended](ConstantExtended.lean) | 5 | 88 | Checkerboard or extinction criterion |
| [EntryResidual](EntryResidual.lean) | 6 | 30 | Error recurrence and isolated-black targets |
| [Triple](Triple.lean) | 2 | 38 | A false match requires arbitrarily late black triples |
| [Wrong](Wrong.lean) | 4 | 24 | Full-line orbit passing the wrong 0111 test |
| **Total** | **62** | **456** | **Partial results** |

## Computation and scope

The second script uses Python 3, NetworkX (tested with 3.7), and a
C++17 compiler with 128-bit unsigned integers. Keep assertions enabled.
The integer counts, the counting arguments in [stream.md](stream.md)
and the inverse ancestry arguments in [tails.md](tails.md) are separate
from the Lean results.

* [example.py](example.py) constructs the finite imitations from the
  west, evolving finite sets of black positions. [Output](example.txt).
* [false_paths.py](false_paths.py) checks [all 41 primitive necklaces
  through length seven](trials.txt) in an eastern strip of width eight.
  Vertices store phase, eastern cells and the last two errors, dropping
  00 since the backward recurrence would close. The next centre for the
  strip update is supplied by the current trial bit XOR the current
  error. The outer eastern bit is arbitrary. Each strongly connected
  component with a cycle is refined by the current and future eastern
  colours. A branch means two possible continuations have different
  eastern traces. With no such branch, each class has a deterministic
  successor and every infinite trace in the component is eventually
  periodic. On a false match the error pair would then also be eventually
  periodic by backwards recurrence on a finite state space, so a
  periodic trial would force the actual centre periodic too. This is a
  check of **wrong trials** only. The branch for 0111 survives a separate
  check through width 15. The exact orbit is in Wrong.lean.
* [qphases.cpp](qphases.cpp) and [phasebits30.cpp](phasebits30.cpp)
  compute the edge tests by two different methods and at different
  widths. [Direct table](qphases.txt) and [72-site result](phasebits30.txt).
* [River.cpp](River.cpp) constructs the finite graph, finds the two
  integer potentials and checks every required inequality. [Output](river.txt).
  [teststream.py](teststream.py) independently checks emission on
  all 131,070 nonempty words through width 16. It enumerates the free
  terminal registers and advances the recovered cone by ordinary Rule 30.
  It also checks equal frequencies for all colour strings given their
  decoded length. [Output](teststream.txt).

## Earlier block checks

The registered comparison of simultaneous inverse layers is retained in
[blocks.py](blocks.py) and [blocks.txt](blocks.txt). The later streaming
bound supersedes it. Invert k steps together. A register of 2k bits
gives both the inverse output on the next observed bit and the register
after that step. Partition by output and then refine by transitions.
Read from the far end until every possible register is in the same
class. Call this read cost L. The remaining bits invert by a triangular
bijection. To output the k old centre readings, use the k oldest-row
positions from 1−k through 0 and keep a buffer of k−1 known eastern cells
to evaluate the intermediate centre updates. Conditional on that eastern
buffer, the old k centre bits are in bijection with those k western
bits. The remaining eastern word is fresh and fair. The buffer can be
reused, so each block costs D=L+k, plus the one initial buffer.

For k=3 the mean cost per bit is below 9.409, improving the single-layer
bound 10. The certificate at z=50/47 gives E[z^D]≤8, which supplies base
2/z=1.88. At z=16/15 three layers fail this check but four pass.
To see the vocabulary implication, after m=n−(k−1) available operations
let M be the number of completed independent blocks. At block M+1 the
cumulative cost exceeds m. Each next factor z^D/2^k has conditional
mean at most one. Iterating up to that bounded stopping index gives
E[2^(−kM)]≤2^k z^(−m−1). Each complete block of k prescribed bits
costs another factor 2^(−k) under uniform counting. This proves the
stated growth bases with a constant depending only on k. The hypotheses
concern uniform observations, never an assumed distribution of the seed.

An independent fixed-block C++ calculation [six.cpp](six.cpp) checks
a 6-layer quotient, mean cost below 8.856 per bit and z=77/72.
[Output](six.txt). Only the 4-layer streaming calculation is needed for
the final bounds.

## Starting points

The local kit supplies Rule30Jen and Rule30MaskedJen for the moving edge,
Rule30Realization for prescribing a centre, Rule30ControlledResponse for
two eastern inputs that remain indistinguishable, Rule30CheckerboardLock
and Rule30MultiStrainHealing for the period-one classification.
Rule30TwoBlockCounts contains related black-child identities.
Rule30ClockEntry concerns a last western error, a different location
from the last centre mismatch here. Rule30EasternRecovery supplies
progressions with deep eastern recovery. Rule30InverseSpatialPeriod,
Rule30InverseSixBlack and Rule30NineStepQuadruple supply the periodic
ancestry bounds. The mean question is in the [earlier S28 work](../../../rule4/s28/strengthening.md).
No claim of priority or release readiness is made.
