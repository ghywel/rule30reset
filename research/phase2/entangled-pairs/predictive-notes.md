# Can one column forecast a change at another?

At a source tick $t$, predict whether the target changes between
$t+\ell-1$ and $t+\ell$, with positive lead $\ell$. The predictor
reads the source's colour at $t$, its change into $t$, and its change
into $t-s$, where $s$ is 1 or 4. The values determine an eight-entry
majority lookup table. The period-four variant learns a separate table
for each phase. Ties predict no change. The comparison predictor uses
only the same phase and learns its majority from the same training data.
All listed forecast gains subtract this comparison's held-out accuracy.

For each spacing and each direction, choose the location, lead, stride
and phase rule by the largest validation gain, then validation accuracy.
Any remaining tie uses the first enumeration in the source code. The
fit, selection and test windows use 2,048, 2,048 and 8,192 source ticks.
On the singleton they begin at ages 16,384, 22,528 and 32,768, leaving
the target ticks of each block strictly before the next block. The sites
are fixed in physical space, including when the lead equals their gap.
The search covers 16 source anchors, two directions, and the seven
specified gaps. The largest site magnitude is 2,288. This samples the
interior of the singleton triangle and does not select edge wheels.

Fair training and validation use separate rows. The fourteen selected
models are each tested on four further fair rows, with 32,768 forecasts
per model. Every retained trace has its entire cone in the generated
initial word. For the null control, keep the same frozen models and
same test sources, replacing each target history with that of a second
independent fair row. On a genuinely independent fair target, a site's
successive colours are independent fair bits since each new tick is
permutive in a fresh westernmost input. Consecutive changes are therefore
independent fair bits too. Conditional on the training data and entire
source, this control's success count for a given model has the binomial
law with success probability one half. The program uses seeded synthetic
coin rows, and reports the corresponding conservative one-sided Hoeffding
bound with a factor of fourteen. On the singleton the program additionally
compares all 2,048 circular shifts of the held-out prediction by multiples
of four; their ranks are descriptive, without a stationarity assumption.

There is an exact directional calibration. Write $A,B,C$ for three
consecutive cells on one fair row. The eastern neighbour $B$ changes
next tick by $A \mathbin{\mathrm{XOR}} ((\neg B)\land C)$. Thus the
source bit $A$ correctly predicts a change at $B$ with probability
three quarters, while a phase-only guess has probability one half.

Run `python predictive.py predictive-results.json` to repeat the scan.
Each `joint` array counts (predicted change, observed change) in order
00, 01, 10, 11. The complete record includes the selected models and all
test counts so a prediction can be replayed against the two columns.
