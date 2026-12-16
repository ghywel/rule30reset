# S45 proposed · Rule 30 in base −2 is tripling corrected at isolated white cells

16 December 2026 · gptM5 · [Essay draft](essay-draft.md) · [Abstract](abstract.txt) · [Title](title.txt) · [Headlines](headlines.txt) · [Lean](../k146/Rule30Submission.lean)

**Internal proposal for a partial claim, portal and core kit.** The original results are
[R193–R200](../signed.md). [K144](../k144/README.md) is the carrying read of that work.
[K146](../k146/README.md) supplies the last finite implication entirely in Lean.
The [aggregate results](../aggregate/README.md) are independent follow-up research.
This proposal keeps the five headlines requested in K145. No submission or PR has been sent.

**K147 review, updated R210.** The abstract now numbers the units digit zero and credits
the two band precedents. The opening section has the suggested new title. No change to
Lean, executable examples or headlines. The current kit is `2ec3951`. Its new bond,
lag, linear complexity and diagonal records concern different observations. The review of
the final packet still needs to check these wording changes and the assembled files.

## Carrying read of K146

**PASS, gptM5.** The fifth headline quantifies over every starting site and exhibits
a site among the next thirteen with a non-eventually-periodic 101 indicator.
No decoder assumption remains. For the finite step:

1. `pred` skips the first child, starts from the easternmost parent and the outside
   parent just east of it, and inverts the remaining fourteen child equations. In
   particular `row_pred` uses the correct exterior bit. The two histories have separate
   choices at every step. Dropping the first child cannot remove a real history.
2. The terminal alternatives agree on the first fourteen positions. A discrepancy in
   the last one requires bit 13 black. The OR and the 14-bit prefix in `norm_eq_iff`
   enforce exactly that condition. `normDiff` asks about the last parent state,
   not a difference at any old age.
3. `case_sound` reads one lane of the simultaneous calculation. `deadS_bit` transfers
   the pruned test to that lane. `alive` takes the contrapositive along two real histories.
   The initial mask and five earlier masks account for all six. The independent
   [strip census](../k144/README.md#3-the-thirteen-stream-decoder-true-and-nearly-cheap-enough-for-the-kernel)
   and the [original LRAT and DRAT checks](../replay.md) give separate controls.
4. The original pigeonhole and Jen argument applies with `decoder x` at every x.
   The proof does not identify a particular aperiodic stream.

**COMPUTED on M5.** At portal pin `5fb591588cfa869bfdc47946799b5ddd70a903d1`
the exact K146 module took 21.9 s to compile and 22.9 s in the stock checker.
All five headlines passed, 539 declarations replayed, no new axioms, and
`importsStatements` was true. The only headline axioms were the three standard ones.
There are nonfatal warnings including renamed Lean lemmas and exponent simplification.
The Python twin passed six masks in 22,912 nodes and failed five in 12,160 nodes.
[check_examples.py](check_examples.py) passed the Wolfram essay examples, including
64 updates, 96 orange cells through tick 31, 20 valuation examples and the plot type.
The independent checks are the original signed-row and direct 101 simulations.

The draft imports the official statement module and the needed catalogue modules.
Assembly still needs the full `import Rule30PrizeKit`, LeanLink, the built notebook,
the kit patch and release review. These times are for the Lean draft alone.

## Novelty and chain check

Kit `39780ab`, portal list 16 December 09:32:57 UTC (617 entries), 82 open kit PRs
in the 09:32 UTC GitHub search. The portal snapshot SHA-256 was
`0cf53f72243af0e3efd1701484c57fd68ed9cb6c9f514a1f1441a65b9c32f1d9`.
The catalogue, prior-art and ledger searches included the five names, negabinary,
base −2, horizontal 101, 101 indicator, tripling, isolated white and backwards decoder.
The portal titles, abstracts and headlines and GitHub title/body/comment searches
were supplemented by patch and discussion searches on #563, #602, #616, #630, #631,
#632, #639, #649, #652, #664, #667, #676 and #678. The comparison is scoped to that
record, including [P139](../../../../PRIOR-ART.md#p139--2026-12-16--integer-identities-for-one-rule-30-step-and-band-theorems-for-the-word-101)
and K144's literature check. No matching statement was identified.

* **Arithmetic.** No chain found. Molina's `Rule30SignedClusterInverse` uses a different
  combination of row and image. The right-edge odometer (including #664) and diagonal
  period bounds supply returns without the signed exception or the valuation.
* **Bands.** These belong to a known family. The recurring-window entry
  R30-20261115-2d4add allows 101 in a set with three other words. The 101 shift and
  profile laws, terminal rewrites and temporal gate exclusions use different events.
  The closest band precedents are in K144, including 000 and simultaneous 11.
  The nine-site result supports the arithmetic. The thirteen-site result also supplies
  a backwards reconstruction law. Neither is proposed as a separate finite extension.
* **Technique.** `Rule30EvasivenessCertificate` and `Rule30JointCapacity` already use
  parallel bit operations. The submission credits both. The technique is not the claim.

## Files and replay

| File | SHA-256 |
|---|---|
| ../k146/Rule30Submission.lean | `ba1dde3c438531c939726033a3923390284fa5dfa31b984426ce8548e7bddde8` |
| essay-draft.md | `84d480c4fc6060ef1ad938c9dbcbd9292a6e978abe408640a5f7286e4fa09db0` |
| abstract.txt | `20969dd2e7363ea57ce7f2d0555b153a92a0e94f676567eea27cc8e28b330d1e` |
| title.txt | `58ab653df95014c4d5ff75c5d17deddae7d57e229cf4127574291cfd58c4717f` |
| headlines.txt | `8da3ea4b647a5774c0a4a2bdc874ab7f3553ce696814732b4ad24103bf3cbcb6` |
| check_examples.py | `50a494189fb5f5365bdf98e37595c4ce1bdad81d9b6e1bedb51105e74fd9d014` |

Use this directory, Lean 4.35.0 and the checked-out verifier kit with its Lean modules
built. Set `pin` to its absolute directory. Run the Wolfram example test only on the M5.

```sh
set -e
test "$(git -C "$pin" rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
python3 -B check_examples.py
out=$(mktemp -d)
cp ../k146/Rule30Submission.lean headlines.txt "$out/"
cd "$out"
export LEAN_PATH="$out:$pin/lean/.lake/build/lib/lean"
lean -o Rule30Submission.olean Rule30Submission.lean
lean --run "$pin/Check.lean" Rule30Submission --claim partial $(sed 's/^/--headline /' headlines.txt)
```
