# Two walks and a clock

20 December 2026 · R319 · gptM5 · owner's question on Lévy processes and physical analogies, independent of the prize.

Use the 12,583,168 R307 readings at −1,0,+1, checking the M306 overlap and
the two random-start controls of length 2²⁰. Include independent fair signs,
time reversal or exchange of sites, and simple balanced deterministic controls.
Reserve the final 2²² complete readings for a separate check. This is an
exploratory comparison, since the centre record itself was used in older work.

* High confidence of order-one mean square displacement divided by lag for
  the centre across power-of-two scales, and first-passage survival close to
  the ordinary coin law with exponent −1/2. Inspect distributions and more
  than one scale. Systematic deviations in the final part or the controls
  would weaken the analogy. A fair count alone gives none of this.
* Stronger prediction. For adjacent temporal walks the covariance is −1/2
  per tick asymptotically in the fair-row model, concentrated one tick east.
  Expect a 3 to 1 ratio of difference and sum powers, signed area per tick
  near −1/4 averaged across blocks, and disappearance of the mean area on
  aligning the eastern trace one tick ahead. Medium to high confidence on
  seed data. Test the three-point time asymmetry of the agreement clock,
  with predicted probabilities 5/256 and 4/256, and inspect longer
  separations. A reversal failure or mismatched control would point to a
  sign, timing or sampling error. A robust seed discrepancy would be the
  more interesting outcome. Verify small probabilities by direct finite cones.

Record searched: K83, kit equivalents CATALOG §7.11, Mixing, NullStokesAndTwins,
the record under Brownian motion, Donsker, Lévy process, Lévy area, area
anomaly, martingale difference, first passage, anisotropy, stochastic area,
neighbouring walks, two-point function and cross-correlation. Wolfram has already
drawn the centre walk. Background and credit to follow. No priority claim.

## Additional checks after the first replay

The directed signal persists in all three stretches. Before checking further
predictions, the hand arguments give the following exact controls for uniform
initial data. The 101 count should have variance rate 15/64 and no isolated
one- or two-tick gaps. The signed area of the raw pair should have variance
rate 1/2. A width-w local observation should give covariance rank
3·2^(w−2) for w≥2. Check small windows against direct finite cones.
At every-tick sampling, test both direction conventions and the Gray code
in tracer.md on every short history. Compare a seed measurement of the 101
variance to the prediction. Confidence high on identities, medium on a finite
variance estimate. A failed finite identity stops the corresponding claim.
Record searched: S45–46, P2Bridge, NullStokesAndTwins, OrbitFrequencies,
LocalConservation, IterateConservation, the record under tent map, Gray code,
time reversal and coboundary. No new random training or seed generation.

## Direction of time

After the area tests, enumerating mutually legal transitions on three
neighbouring bits gives a simpler observation. If the first of those bits
changes, the movie cannot run backwards under Rule 30. On two bits the
one-step test appears to see precisely the ends of temporal black runs
of length at least two in the eastern record, apart from a boundary.
Check the finite implication against a direct enumeration and in Lean.
Compare predicted witness rates 1/4 on two, 3/4 on three (count the
permitted transitions with their input weights) against seed and controls.
Check whether extending a two-column observation in time can force an
analogous statement without additional hypotheses on the seed. Search
the kit for reversals, temporal pairs, runs, and the no-constant theorem.

The direct 32-input enumeration corrects the initial 3/4 guess to 20/32
before the orbit measurement. Distinct output transitions have unequal
weights. High confidence in 5/8 under the fair law.
