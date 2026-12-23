# Plan for bounding the previous position of a settling edge

R407, gptM5, 23 December 2026. For any reference and any advancing western edge, predict that a jump of length at least k≥2 is attainable exactly when the resetting parent is black, the next agreed output is white, and the remaining outputs survive a specific three-state inverse test. Expect an equivalent run description and at most four possible origins given an endpoint. Check against arbitrary binary words through length ten and generate extremal examples before any applications to a seeded strip. These are statements about individual steps and local completions. No prediction of how often a step occurs.

Prior art searched under jump, heal, leap, reset, edge, predecessor, inverse and scanner. Rule30ErrorEdge gives one-step healing and behaviour after jumps to seven. Rule30PreimagePeriodExact and Rule30PreimageResetLanguage give the three-state inverse mechanism and reset runs. M38 describes the connection between long heals and coalescence empirically and in words. The separate S53 release note gives a sharp period-dependent upper bound and witnesses. Aim for an exact arbitrary-width test for a prescribed reference, and for inverse branching bounds independent of period.

After the first check, four possible origins tightened to three using the prescribed output at the first post-edge disagreement. A convention error in an early scratch check reversed the spatial row. Corrected it to the kit's western-origin recurrence and used the same convention throughout. Expect some actual seed transitions forced in reverse from one endpoint and a reference strip alone. At f=53,207 and f=58,286, reconstruct the reference of R404 and count unique prior edges through the selection checkpoint. Count all 149,014 one-step transitions in the two overlapping replays. The result is a finite diagnostic.

Outcome. KERNEL CHECKED. Exact prescribed-row forward test, sharp three origins, ternary history encoding and the six-bit forced jump. PROOF-SKETCH. The table of exact origins is a deduction from the three classes. COMPUTED. Both the direct enumeration and two overlapping seed replays agree with the table. A unique origin occurred just 101 times on the 77,905-step replay. The last approach to either checkpoint admits three origins. This rules out a unique one-step explanation of either arrival without additional past information.

## Do the alternative origins have a past?

A first arrival excludes the stall immediately. Test the long and
unit jumps at both R404 checkpoints by requiring a deeper admissible
past. Prediction 0.65 that at least one long jump loses all predecessors
within 32 more steps. A persistent alternative means the one-step
ambiguity survives the extra age test up to the observed depth.
The reference and its phase are given. No assumption about the initial
seed other than black edge, no cells supplied east of E. Up to four
terminal pairs per inverse tick, at most 32 more inverse layers, cap
50,000 prefixes at a layer. A capacity stop is unknown. Record searched
as above, also every-k, Rule30ErrorEdge, PreimageResetLanguage, R404.

The layers are full before depth ten. Replace exhaustive enumeration
with one verified witness per first-arrival origin through 1,024 ticks
of past. Predict (0.95) the lower bound will hold at both forks.
Failure of the chosen path would only be inconclusive on existence.

Outcome. The 32-step exclusion prediction failed for both long
jumps. The exhaustive search passed 50,000 at depth nine. A separate
construction verified a 1,024-step past by forward replay for each
of six possible first-arrival predecessor prefixes, including both
long jumps. These histories start with an arbitrary black edge.
They do not test reachability from the singleton.
