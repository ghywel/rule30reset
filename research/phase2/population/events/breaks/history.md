# How long can the three columns conceal the first interruption?

[Forecast](README.md) · [Kernel-checked ambiguity](Hidden.lean) · [Every wait](Every.lean)

Two statements have different information available.

- From the last row before a **known** interruption after an active tick, at
  least one compulsory site is identifiable. At 000 any combination of extra
  companions to C is possible, at every wait ≥ 2. These are Lean theorems.
- If the date is also hidden, a single recorded prefix can still have
  **all six** allowed outcomes after an arbitrarily long stretch of activity,
  even when it begins just after an observed interruption. The following is
  a hand argument with a finite replay, separate from the formal statements.

## Six choices with the preceding interruption visible

Put W at 0, C at 1, E at 2. Choose n ≥ 1, d = 15n+1 and u = 5n+1.
On sites −(d+8) through d+8 put a black cell at each position congruent
to 1 modulo 5 and white elsewhere. This will be row zero. Apply these edits.

1. Choose D equal to d or d+2. Flip site −D−1.
2. For D = d, optionally flip −D−2.
3. Independently choose whether to flip 3+u.

A finite previous row realising this segment exists by solving for parents
from right to left. Every such previous row reads 011 at W,C,E.
Indeed, let y be the edited row and x its predecessor. The unchanged word
y(2..7) is 000010. From y(7)=0 and y(6)=1, x(6) equals the OR of x(7),x(8),
and x(5) is the complement of x(6). Then y(5..2)=0000 gives x(4..1)=1111
and y(1)=1 gives x(0)=0. So the step into row zero reads 011 → 010,
interrupting W alone. Values outside the segment cannot affect the test.

On row one the unedited background is 11100 repeated with phase zero at W.
Left permutivity puts the western difference D steps from W. The eastern
edit works because y(2+u) is white. If made, it puts the nearest eastern
difference u steps from E, at phase 3, giving B = 3u−1 = d+1. If omitted
the eastern pattern lasts beyond the relevant deadline.

All six choices have identical W,C,E through row d ending at 111.

- D = d gives W arrival at phase 2, hence 000 on row d+1. On row d+2
  C must interrupt. Flipping −D−2 toggles the second bit of the moving
  western triple by XOR, leaving the front unchanged. This toggles W's
  participation. The eastern edit toggles E's participation. The choices
  are C, WC, CE, WCE.
- D = d+2 delays W. With the eastern edit E alone interrupts at d+2.
  Without it W arrives at phase 1 and interrupts alone at d+3.

All times here count from row zero. The [program](ambiguity.py) constructs
the predecessor and evolves the entire shrinking interval. [Eight tests](ambiguity.txt)
reach 512 common rows. The launch construction concerns arbitrary finite
rows. It does not assert that all six prefixes recur on the seed.
