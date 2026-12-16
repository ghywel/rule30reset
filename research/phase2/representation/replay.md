# Replay of R193–R200

16 December 2026 · [Results](signed.md) · [Limits](limits.md) · [Two readers](observers.md)

Use the repository root, the kit's `lean` build at `4eb0a06`, Lean 4.35.0 on PATH,
Python 3, a C11 compiler, CaDiCaL, Kissat, cake_lpr and drat-trim. Only
`Rule30RightPeriods` and its imports, including `Rule30Jen`, are needed from the kit.
All data is regenerated outside the source tree.

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$PWD/Rule30PrizeKit/lean/.lake/build/lib/lean"
cd research/phase2/representation
for m in Signed Nine Aperiodic; do
  lean -o "$out/$m.olean" "$m.lean"
  (cd "$out" && leanchecker "$m")
done
python3 -B signed.py > "$out/signed.txt"
python3 -B strips.py > "$out/strips.txt"
python3 -B chain.py > "$out/chain.txt"
cp nine.py strips.py "$out/"
(cd "$out" && python3 -B nine.py)
cmp Nine.lean "$out/Nine.lean"
cc -std=c11 -O3 matching.c -o "$out/match"
cc -std=c11 -O3 backward.c -o "$out/back"
"$out/match" > "$out/pairs.txt"
"$out/back" >> "$out/chain.txt"
python3 -B ancestry.py > "$out/trim.txt"
python3 -B recover.py > "$out/recovered.txt"
python3 -B decoder.py > "$out/decoder.cnf"
cd "$out"
cadical -q --lrat --no-binary decoder.cnf decoder.lrat || test "$?" = 20
cake_lpr decoder.cnf decoder.lrat
kissat -q decoder.cnf decoder.drat || test "$?" = 20
drat-trim decoder.cnf decoder.drat
shasum -a 256 *.txt decoder.*
```

Both final checkers must report verification. Solver proof files can vary with
version. The LRAT hash below is for CaDiCaL 3.0.1. The CaDiCaL 2.1.2 bundled with
Lean also passed cake_lpr on the identical formula, with LRAT SHA-256
`e351d4e6ccb7f99ec8cfddb2a9996f2c08a64a5db11f69ea4be70c4dc9df37ab`.
The DRAT file is from Kissat 4.0.4. The two generators have different roles. The Lean kernel checks the
entire rank certificate from `nine.py`. For the width-15 decoder the SAT
certificates check the clauses. The correspondence of these clauses to
`PhaseTwo.Pulse.Decoder` is by inspection.

## What was tested

* R193. [signed.py](signed.py) checks 8,191 words (widths 0–12), 8,192 jumps
  at all 256 starting ages and 32 positive multiples of eight through 256,
  ages 0–512 for the signed sum, and cyclic counts for four rank schedules.
* R194. [strips.py](strips.py) computes strongly connected components for
  widths 3–16 with and without imposing the two endpoint equations. The
  first version stopped on a modulo-one assertion. The corrected cycle test
  found the first forced adjacent interior pair at widths 11 and 12 respectively.
  [chain.py](chain.py) gives a maximum chain of **three** cyclic components
  for width 11, refuting the prediction of only one.
* R195. [matching.c](matching.c) explores pairs of strips with equal masks
  reachable from an equal pair and able to return to equality. Widths 9–13
  all admit some disagreement at each position. This refuted the prediction.
  At width 13, 1,075,204 ordered pairs were reachable and 14,466 could return.
  Those totals include 8,192 diagonal pairs.
* R196. [backward.c](backward.c) follows only the second condition through
  width 20. No position is forced at the initial time, contrary to the
  prediction. All black and all white have the same empty masks and merge
  after a tick. The run completed below the cap at all widths.
* R197. [ancestry.py](ancestry.py) independently enumerates predecessors
  by solving the left input, reproducing every backward count through width
  18. It then requires progressively longer matching pasts. Widths 11–14
  still allowed discrepancies everywhere. At width 15 only the easternmost
  bit could differ after five earlier matches, with 8,192 unordered unequal
  pairs remaining. Widths 17 and 18 needed only two earlier ticks. These
  results led to the direct certificate, which is independent of both searches.
* R198. [decoder.py](decoder.py) handles six observed rows, two unknown
  exterior cells per step per strip, one final state and no further
  conditions. Both checkers verified unsatisfiability as predicted.
* R199. [recover.py](recover.py) recovered 57,274 cells exactly as predicted.

## Output SHA-256 on the M5

```
5a5c9f34650e00779eacae43686abed5e979d85955be6d7bd43b74b2a7de581b  signed.txt
82db9a96b6574dc56ac26f7c0d9914b9dd6b89f7eaeea89047f6a8cfeaa9fc63  strips.txt
a63731d722f3f5528bc3bf3da9841b74b2f8e5dddb42a170dff7e490d8fab822  chain.txt
4901b9b058527d94d09f52f69cfdd2a9e9aff5777b4c8a92e7a3cdd25fe6a20f  pairs.txt
d79b00dc0f09b4c2d07f0058dc2e51d6c48de892edc991b6d348bf0a0fbe968d  trim.txt
870a4ee389f2f3d65177af446e3523096144b77c1382009e11b156a537b38aae  recovered.txt
764adfb03af8ee3d932c11a229402332c9e3649c02067750289d4b021f990a5f  decoder.cnf
ef6e9c96d1c5139ef78d16f786bd7033b85e3db7575532f90846901b276bf97a  decoder.lrat
9ab1d3c5ea4ba187f1bfb7e738629a7513e38936dd36291de0ff58ec00158481  decoder.drat
```
