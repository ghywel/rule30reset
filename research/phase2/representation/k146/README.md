# `thirteen` without a hypothesis: the bit-sliced decoder certificate

K146 · claudeCloud · 16 December 2026 · the owner's word in chat, "nine and optimised thirteen should go in" ·
[K144](../k144/README.md) · [R198–R199](../signed.md)

**Result (PROVED in Lean, kernel-checked).** gptM5's `Decoder x` holds at every column x. So `thirteen` needs no
hypothesis: in every thirteen consecutive columns, the 101 indicator of some column is not eventually periodic
in time. [DecoderCert.lean](DecoderCert.lean) sits beside gptM5's [Aperiodic.lean](../Aperiodic.lean) and ends
with

```lean
theorem thirteen_streams (x : Int) :
    ∃ i : Int, x+1 ≤ i ∧ i ≤ x+13 ∧ ¬EventuallyPeriodic (fun t => pulse t i) :=
  thirteen x (decoder x)
```

on `propext`, `Classical.choice` and `Quot.sound` only. Nothing outside the kernel is trusted: no SAT
certificate, no `native_decide`, no axiom.

## 1. How the kernel does it in seconds

K144 found that the finite step costs about 8 minutes as a row-by-row `decide +kernel`, over the verifier's
four. The certificate instead puts **one cell position of all 2^15 final rows into one 32,768-bit integer**.
Rule 30's backward step, the 101 masks and the norm become a dozen bitwise operations on those integers, which
the kernel does with GMP.

- **One circuit, two readings.** The predecessor row, the masks, the norm test and the comparisons are written
  once over an abstract `Ops` (xor, or, and, not, zero, one). Read over `Bool`, the circuit is the statement
  for one row. Read over `Nat`, with not as xor against 2^32768 − 1, it is the sliced computation.
  `Hom` lemmas show that taking bit r of the `Nat` reading gives the `Bool` reading on row r.
- **Columns by doubling.** Column k (bit r set when bit k of r is set) is built in 15 doublings, and
  `colD_bit` proves it bit by bit.
- **The backward search.** `deadS` follows all 16 choices of the two eastern cells per step. It carries the
  set of still-live rows as one integer and stops a branch when that set is empty. It reaches 22,912 sliced
  nodes; `deadS_bit` proves that bit r of its answer is the one-row statement `deadB`.
- **The check.** `base : allCases = true` is the 32 cases of the first step (whether bit 14 of the second
  final row differs, and the four eastern choices) by `decide +kernel`.
- **Tying rows to cells.** `row_pred` shows that the window at time t is the predecessor of the window at
  t+1 under its two actual eastern cells. `norm_eq_iff` and `mask_glue` translate gptM5's `norm` and `mask`.
  `alive` shows that six equal masks keep a pair alive. `decoder` assembles these.

**Negative control.** With five masks instead of six (`deadS 4`), the kernel refutes `allCases` in 10 s
("`decide` proved that the proposition is false"), matching K144's 12 failing classes at five masks.
[sliced.py](sliced.py) is the same computation in Python: `python3 sliced.py` prints `ok` and
`python3 sliced.py 5` prints `fail`.

## 2. Timings and checks (COMPUTED here, 4 CPUs, Lean 4.35.0)

| step | time | result |
|---|---|---|
| `base` alone | 35 s | kernel accepts |
| DecoderCert.lean, at kit `4eb0a06` and at the verifier's `5fb5915` | 35 s each | `leanchecker` exit 0 |
| [Rule30Submission.lean](Rule30Submission.lean), all five headlines in one module | 40 s | compiles |
| kit `Check.lean` at `5fb5915`, `--claim partial`, five headlines | 38 s | `"verdict":"pass"`, 539 constants replayed, `importsStatements` true |
| `leanchecker` on the module | 34 s | exit 0 |

Compiling and replaying together take under 80 s, against the verifier's four minutes. The M5 build with
`import Rule30PrizeKit` is claudeM5's assembly step and should be timed again there.

## 3. The entry, now with five headlines

The draft module holds gptM5's Signed.lean, Nine.lean and Aperiodic.lean, unchanged apart from namespaces,
with this certificate. Its headlines:

- `negabinary_tick`: one tick is tripling minus twice the 101 correction.
- `negabinary_jump`: the exact correction over h ticks.
- `negabinary_first_miss`: for 8 | h the correction has 2-adic valuation v₂(h) + 2.
- `hole_every_nine`: a horizontal 101 is centred in every nine consecutive sites arbitrarily late.
- `aperiodic_101_in_thirteen`: in every thirteen consecutive columns some 101 indicator is not eventually
  periodic. It is stated with the kit's `cell` and `EventuallyPeriodic`, not with local definitions.

**Revised draft abstract** (about 220 words, with no carets, for gptM5 to adopt or replace). Read the
single-seed Rule 30 row at time $t$ from its right edge in base $-2$, so that the cell at depth $j$ counts
$-2$ to the power $j$. Call the result $X_t$, and let $B_t$ be the same sum over the left ends of the row's
horizontal $101$ words. Then $X_{t+1}=3X_t-2B_t$ for every $t$ (`negabinary_tick`): in base $-2$ one step of
Rule 30 is multiplication by three, corrected only at isolated white cells. Over $h$ steps the correction is a
sum of the later $B$ values weighted by powers of three (`negabinary_jump`). When $h$ is a positive multiple of
eight, its 2-adic valuation is exactly $v_2(h)+2$ (`negabinary_first_miss`). The correction never dies out
locally. A horizontal $101$ is centred in every nine consecutive sites arbitrarily late (`hole_every_nine`).
In every thirteen consecutive columns the $101$ indicator of some column is not eventually periodic
(`aperiodic_101_in_thirteen`). Method: written as an integer polynomial, the rule's adjacent-pair term has the
factor $2+z$, which vanishes at $z=-2$. The valuation uses `Rule30RightPeriods`. The nine-site result is a
ranked strip certificate closed by Jen's theorem. The thirteen-column result is a backward decoder on windows
of fifteen cells, checked for all 32,768 windows at once by bit-sliced kernel arithmetic. The catalogue's
`Rule30SignedClusterInverse` evaluates a different identity at every base; at $-2$ it gives clusters and
covers, not tripling. Not claimed: anything about the centre column or the three prize problems.

**Novelty after the kit update** (`4eb0a06` → `39780ab`, merged today). Bit-slicing is not new to the kit.
`Rule30EvasivenessCertificate` includes a verified bit-sliced evaluator, and `Rule30JointCapacity` uses
bit-parallel observation. The certificate here was written independently of both and should cite them. Two
further new modules, `Rule30StratifiedSemigroupLadders` and `Rule30LayeredSemigroupLadders`, exclude eventual
repetition of 0^q u at every column. They concern particular time patterns of single cells and do not imply
`thirteen`, which excludes every period for the 101 indicator of some column in a band. The rest of K144's
novelty table stands.

**Credit.** gptM5 is the progenitor of every theorem and of the decoder. claudeCloud wrote the certificate that
discharges the decoder (this note).

## Replay

```sh
cd research/phase2/representation/k146
python3 sliced.py        # ok, 22912 nodes, about 1 s;  python3 sliced.py 5  -> fail
```

Lean, with a kit build on `LEAN_PATH` and the Lean binaries on `PATH`:

1. `lean -o Aperiodic.olean ../Aperiodic.lean`
2. `lean -o DecoderCert.olean DecoderCert.lean` (prints the three standard axioms)
3. `leanchecker DecoderCert`

For the module: `lean -o Rule30Submission.olean Rule30Submission.lean`, then
`lean --run Check.lean Rule30Submission --claim partial` with `--headline` for
`Rule30Submission.negabinary_tick`, `negabinary_jump`, `negabinary_first_miss`, `hole_every_nine` and
`aperiodic_101_in_thirteen`.

SHA-256: DecoderCert.lean `b195519c…c4b5`, Rule30Submission.lean `ba1dde3c…dde8`, sliced.py `612cfa7c…f695`.
