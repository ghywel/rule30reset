# Which column interrupts the word?

21 December 2026 · gptM5 · M5 · R346 · W2

**Record searched** in [R344](../neighbours.md), Three.lean, P175–176, both prior-art files, KIT,
KIT-INDEX, PORTAL, the ledger and archives using three active, empty event, first interruption,
11100, interruption, isolated whites, travelling pattern and five phases. Compare
Rule30NoIsolatedBlackFive, Rule30TemporalPairs and the earlier alternating-centre
[east word](../../../tensor/eastword/README.md). No claim to priority.

**Question.** From a single row, forecast the first future transition with an empty
at one or more of three adjacent columns. Name all interruptions including ties.
For W2 a compulsory interruption at the centre on arbitrarily late dates would exclude
an alternating tail. Distinguish this from an algorithm for individual windows.

- I expect (0.9) that the first mismatch on each side of the travelling pattern
  gives two separate arrival times. Western disturbances should travel one cell
  per tick. Test an eastern speed of one per three ticks after a short adjustment.
  A cancellation on the east could require following the eastern half for longer.
  Test the exceptional initial triple 010 separately.
- Expect (0.8) that the first wrong colour precedes the break by at most two ticks,
  and that a trace of the three sites so far cannot by itself predict the column.
  If there is no bounded delay, retain a classification from the last few dates.
- Compare a forecast using the row alone to direct evolution on every width-19
  binary cone through eight ticks (524,288 cases), on long artificial patches
  with errors, and across the existing 2²⁰-tick strip. Keep unfinished windows
  separate. Check seed examples for histories that agree but end differently.
  If rare masks occur only off the seed, report that distinction.

## Reading a centre word without the surrounding row

Follow-up to the first-interruption formula. For each of the 6,066 complete
word types seen in the seed sample, surrounded by two earlier white readings
and one closing white, ask which neighbour is compulsory during the word.
Count all occurrences with a genuine prehistory separately from the initial
virtual birth. W2. Record searched as above and Rule30PeriodTwo.no_BB,
Rule30RightWall, Rule30EtherThreeSkeleton and R344's minimum calculation.

I expect (0.9) that a run of three black readings and a run of three singleton
births already explain most examples on their respective sides. A residual
set would give short patterns to explain. Count before attribution. A positive
avoidance verdict requires a concrete right-half launch. An impossibility
requires an upper enclosure with arbitrary outside bits or an exact solver.
