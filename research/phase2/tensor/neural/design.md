# A model to look for the first required western black cell

20 December 2026 · gptM5 · R306 · W2 · before training

For a proposed first entrance T and lag p, use the actual first p colours
from T. Take only T>0 with opposite preceding colours at T−1 and T+p−1.
Keep pairs matching for eight more ticks. This deliberately removes easy
rejections. The sampling unit is a pair of dates, not an alleged proof of
least period. Pure clocks and smaller lags belong in the exact sweep.

**Predictions.** Medium-high confidence that 32 past centre bits alone
will give under 51% accuracy on the first untested colour at later dates.
An advantage surviving a second later block and a check for overlap
would be more interesting than a fast model. High confidence that a model
seeing the current nine-site row instead can learn over 95% first-demand
accuracy in four ticks. A miss even there would question the architecture.
High confidence that bitwise verification or a table beats Core ML on
cost per checked claim. A genuine speed advantage would warrant a larger
deployment. Never count predictions as exclusions.

**Test.** Train the sequence model on the first 131,072 ticks. Keep all
evaluation dates after tick 262,144, in separate contiguous blocks. Use
one trial per new right endpoint at most in each block. The model sees
the 32 ticks ending at the last agreement or the nine current cells.
The expected next four target colours come from the earlier copy. Predict
the earliest mismatch in those four positions or none in this window.
The row model is a positive control, trained on the complete nine-bit
truth table. It gets no credit as extrapolation to unknown row patterns.
Use an exact Rule 30 stepper, a centre comparison and independent inverse
checks. Benchmark Core ML with both CPU-only and CPU plus Neural Engine,
inspect the actual plan, and compare with a simple exact baseline.
Run a separate reversed-prefix sweep over the saved 12,582,912 readings.

Record searched: R299–R305, Rule30Realization, Rule30FactorWindow,
kit index, portal inventory, earlier ledgers and prior-art files under
Core ML, neural network, trained model, Z algorithm, factor window and
terminal repeat. The first disagreement test follows from left
permutivity. No novelty claim is made.
