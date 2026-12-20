# Checks for R288–R292

All paths below are relative to this directory. No network service is
needed with a built checkout. Use new directories for both scripts.

```sh
bash verify.sh BUILT_KIT_CHECKOUT NEW_LEAN_OUTPUT
bash reproduce.sh NEW_DATA_OUTPUT
```

To reuse the two M304 input files supply their common prefix as a second
argument to reproduce.sh. Otherwise it rebuilds both. Use Python 3.9+
with assertions enabled and a C++17 compiler with 128-bit unsigned integers
as on the reference host. Numeric tables are text, large data are regenerated.

## Proof replay

The session used Lean 4.35.0 and a built kit checkout at 056463a containing
fc680a6. [verify.sh](verify.sh) runs M304's isolated reconstruction of
the original S49 source and then the three new modules. No kit source
or build is changed. Warnings are errors, standalone leanchecker and
the kit Check.lean partial replay pass. No new axioms. The deliberately
missing M304 headline fails.

| Module | Checked headlines | Replayed constants |
|---|---:|---:|
| Branches | 8 | 83 |
| Gaps | 7 | 39 |
| Square | 2 | 8 |
| Splits | 5 | 21 |
| [Payment](Payment.lean) | 10 | 111 |
| [Scale](Scale.lean) | 4 | 36 |
| [Nested](Nested.lean) | 1 | 21 |

Payment proves conflict, an isolated start test, the compatible-string
count and clock bounds, the earlier-only test, and the large-family
implication. Scale proves mixed blocks for every integer n≥5 and the
sliding parity identity, XOR relation and deadline for every positive
sample size and stride. Nested proves one repeatable selection from
any unbounded set. The infinite iteration, information estimates,
number theory, spatial arguments and control construction are hand
proofs. The large calculated data and finite searches have no Lean
certificate here. No claim of independent priority or public verification.

## Reproduction

[reproduce.sh](reproduce.sh) passed from a clean directory, rebuilding
M304's 1048576 ticks from the single black seed with maximum resolving
lookback 22. SHA-256 values for the two inputs follow.

| M304 input | Digest |
|---|---|
| seed20.cols | `98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595` |
| seed20.rho | `8909fd51fb51dd1d4edcfe32a08f1e05d8c30bddb300ae0562e18da7b786d2bb` |

* [choices](choices.cpp) checks all subsets through 16 starts.
  [control](control.py) recomputes widths bottom up through 65536,
  directly checks all earlier comparisons with 1046395, the 276 pairs
  in the [001 example](stretches.txt) and the synthetic local control.
  [stretches](stretches.cpp) checks common eligibility and Y at every
  resolved decision. [Width table](choices.txt).
* [bill](bill.cpp) checks all pairs through 4096. [recount](recount-bill.py)
  independently recomputes the integer data and checks two isolated
  starts against all partners. At H=2²⁰ there are 464 such starts in
  the first half. The first and last are 1053 and 522756. Thus T+p≥522757,
  and p≤1532 requires T>522756. [heard-count](heard-count.py) computes
  all distinct heard offsets with partners allowed up to the horizon,
  checking small runs directly. [Totals](heard-count.txt).
* [renewal](renewal.py) independently enumerates all relevant eastern
  prefixes and replays the free-west control from one finite initial
  cone. [primes](primes.py) checks orders and the two chains.
  [return](return.py) checks short periodic controls and prime lengths.
* [pressure_exact](pressure_exact.py) checks the periodic torus,
  the reverse formula by exhaustive small forward updates and every
  nontrivial extremal pair by actual Rule 30 evolution. [odd](odd.py)
  independently enumerates all short contacts through seven bits.

M304's separate full reproduction, including the original census and
small-depth checks, also passed. The reported percentages concern
consecutive visits, whereas the new counts use all partners. The
cancellation proportion rises between depths 19 and 20. At depths 32
and 33 the only differing comparison cancels at each. Balance between two
outcomes does not demonstrate independence.
