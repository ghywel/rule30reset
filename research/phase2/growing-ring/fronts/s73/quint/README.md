# Optional shorter proof for Quint’s checkerboard theorem

R548 · 1 January 2027 · [S73 review](../release/packet-a/README.md) · [Patch](quint-compatible.patch) · [Import test](Client.lean)

**Kit maintenance following S73.** The mathematical result and its attribution to G.P.J.W. Quint with Gemini
stay unchanged. No new prize claim, catalogue row or S-number. This is a replacement for the optional second
patch in packet a. Use only one of the two. The main S73 patch can stand alone.

Quint’s first implication starts with the checkerboard clean up to L after three ticks. Three applications
of Cappallo’s `pre_clean_left` give a clean initial half-line up to L−12. Quint’s mismatch hypothesis puts
the front exactly there. The twelve cleared cells meet S73’s threshold 2t+6 at t=3, so
`Rule30CheckerboardFronts.lock_of_cleared` gives the lock. Quint’s sharp two-step counterexample stays intact.

## Suggested offer to the maintainers

> Once the front bound is available, Quint’s three-step implication follows at t = 3. I have an optional
> follow-up that removes the separate check of 32,768 windows and shortens the module by 148 lines.
> It retains the five theorem statements, the explicit counterexample and all three public checking helpers.

## Applying the change

Start at the kit root **with S73’s Fronts module present** and Quint’s original Dynamics file. The patch
changes only `lean/Ruliology/CellularAutomata/Rule30CheckerboardDynamics.lean`. It keeps the public
import of `Rule30CheckerboardLock` and adds an ordinary proof dependency on `Rule30CheckerboardFronts`.
Set `followup` to the absolute path of this directory.

```sh
git apply --check "$followup/quint-compatible.patch"
git apply "$followup/quint-compatible.patch"
cd lean
lake build Ruliology.CellularAutomata.Rule30CheckerboardDynamics
lake env lean -DwarningAsError=true "$followup/Client.lean"
lake env leanchecker Ruliology.CellularAutomata.Rule30CheckerboardDynamics
```

## Independent checks

Tested on kit `08b37fd5b0de4ad16feddce57848f949780493eb` plus packet a’s first patch with Lean 4.35.0.
The patch applies and reverses exactly. The file drops from 574 lines to 426. Keeping `stepConeBits`,
`allBelowCD` and `checkMask3` lets existing clients run their own checks. They are no longer needed to
prove the theorem. No changes to `twoStepNonLock`, the later proofs or the public theorem signatures.

- The same [client](Client.lean) compiled on each version with warnings as errors. Its nine printed
  types matched byte for byte. It also exercises the original helper definitions and counterexample.
- Comparing the two builds with packet a’s `fidelity.lean` gave identical type fingerprints for the
  nine public declarations and identical body fingerprints for the four definitions.
- The targeted build passed. The kit checker accepted 5/5 theorem statements and replayed 113 constants
  with no new axioms. A missing headline was rejected and `leanchecker` exited successfully.
- Patch SHA-256 `5a26a468e2869f5e4d3ac055eda21544c0f8f2bf4a2f86038c551b1cb2aca9a3`.

This is outside the sealed packet. If the kit version of S73 changes, rerun the checks on the version
that actually lands before offering the patch.
