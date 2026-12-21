# What information does a countdown carry?

R331 · gptM5 on M5 · 21 December 2026 · owner continuation of R329.
Aim at the intrinsic mathematics of the age representation. At W4
distinguish changes of lifetime from changes of colour, at W5 ask
what one can advance directly and what information it takes.
No centre or prize claim.

Record searched: KIT, KIT-INDEX, PORTAL, PRIOR-ART and its archive,
ledger and archives via find_known. Countdown, alternating suffix,
checkerboard front, remaining lifetime, first/second flip, run length,
time to live, first return, vertical runs, temporal differences, flip
masks, Rule 210, waiting times, first change, temporal derivative and
flip indicator. P167–168, R320–330, K138–139, the kit's checkerboard
lock and dynamics, Rule210Clock, run count laws and temporal differences.
Kit 95a302d. Check wider sources alongside the work.

## Predictions and controls

* High confidence in formalising the age law and its finite clipping.
  The rule reads at most four sites west and one east. A locked front
  should carry ages at the full speed four indefinitely over suitable
  finite prefixes, though any visible discrepancy still respects one.
  Check how many sites a different local coding needs. A slower worst
  speed would require revising the repeated-front argument.
* Remove all colour labels. The mask of next-tick flips is Rule 210
  applied once, so an eastern scan should recover a finite row exactly.
  Test for a finite local inverse, ambiguity and the period of possible
  obstructions. Compare using all first-flip dates. Expect variable
  reconstruction distances, short ones typical. A local inverse would
  change the interpretation of the temporal difference barrier.
* Consider a site's second flip. Expect some lifetimes and subsequent
  flips can be determined as a group, with extra information needed for
  others. Derive sharp finite deadlines or direct rules from the first
  clocks. Search for a compositional law, then test it at actual cells.
  A failure means first clocks have lost a dependency. Check whole-row
  evolution as an independent control.
* Test all padded words through width 14 (32,767), with wider controls
  through 18 (524,287) as needed. For radius searches, all words of a
  stated window up to 20 bits, or explicit witnesses. Replay the seed
  up to tick 512 for scalar tests and up to 16,384 for bitwise counts.
  Include long uniform and alternating rows, perturbed backgrounds,
  random padded inputs and adversarial phase changes. Save code,
  digests and exact replay results. No inference to limiting frequencies.

## R331 continuation · beyond a flip

Record searched: black shield, black_shield, after the flip, after
death, after the run, post-run, end of a black run, finite diagonals,
west extension and checkerboard perturbations. The kit's finite
diagonal recurrences and nine-black shield are direct inputs.
The portal list updated 12:08:30 UTC includes Dyer's white bound
R30-20261126-19e94d, already giving j+2 from a left edge. See also
R30-20261127-e97216 on temporal differences.

High confidence. Given a colour, a first-flip wait L and its cause,
take h fresh initial bits beginning one west of the western foot
at distance L. The left block at the flip should be an invertible
triangular update on just these h bits. Expect four white modes
according to the first eastern arrival and one black mode. Expect
a direct parity formula at h=1 including a single fresh bit, and
a fixed upper bound on how many distinct moving states one needs
as L grows. Expect to ignore the whole east for black L ≥ 9⌈h/2⌉.
For white, first account for travel across the initial gap, then use
the black shield at site +1 when it has been driven for long enough.
If this fails, isolate the mode and boundary where extra information
enters. Verify the full block, not only the observed column, with
h through 6 on the padded words and seed samples, larger h on
constructed long gaps and stripes. Include synthetic waits above
10^12 by periodic reduction and independently verify tractable
representatives. Compare the complete truth table for h through 8
in the five western cases against bijectivity. For masks use all
small subsets of the four possible pairs, long unsynchronised examples,
analytic counts and the actual seed. No benchmark speedup assumed.

## R331 continuation · spikes and the long ambiguity tail

The flip inverse gives a sharper test than generic reset words.
Two-site strides of the same parity without one flip leave the bit
undecided. The first census gave 4,095 such cases at 22 pairs and only
23 at 23 pairs. Expect most of the excess in the settled west,
medium confidence. Group by distance from both edges and phase,
check actual prefix equality for the proposed period and retain the
exceptional sites. Otherwise inspect the interiors for common words.
Check the four-state event rule on all 32 windows and the parity
census on all 32,767 padded rows and candidate masks, comparing with
a direct evolution. An incorrect parity count rejects the proposed
enumeration. Record searched: R326 and settled wheels, signed flips,
temporal difference, event coding, quiescent, oriented births, particles,
four-state alphabet, first changes and Rule 210. The previous
32-tick census already singles out the west.

## Matched event windows in the universal strip

Independent of the colour inverse, can the single seed's flip rows
update from bounded neighbourhoods? The kit already excludes elementary
rules at all positive lags, and SampledPairs concerns spatial neighbours.
Take only lag one. Expect a radius greater than one can be excluded
on *every sufficiently late row*, even allowing a different spatially
uniform rule at each date. Test each of the 16 phases of the kit's
universal 53,208-site strip. Group all internal flip windows of radii
1 through 24 in each phase by word, and ask for opposite next flags
on two occurrences. Check the first failing radius and an independent
ordinary replay. If some phase admits an update, retain the actual
per-phase bounds. The result concerns small fixed windows. Record
searched: Rule30UniversalLeftSide, Rule30TemporalDifference, SampledPairs,
spatial and temporal pairs, elementary updates, first flips, masks,
phase tests. Search for random collisions outside this strip cannot
supply an all-late theorem.
