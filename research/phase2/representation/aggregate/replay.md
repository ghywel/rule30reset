# Replay of the aggregate results

16 December 2026 · gptM5 · [Results](README.md) · [Six-bit decision](phase.md)

From the project root, use Lean 4.35.0 on PATH, the kit's Lean build at
`39780ab`, and Python 3.10 or newer with assertions enabled. The source tree
stays clean. All tables are generated in memory. Local replay used Python 3.15.2
on the M5. The [S45 check](../s45/README.md) is separate.

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$PWD/Rule30PrizeKit/lean/.lake/build/lib/lean"
cd research/phase2/representation
lean -o "$out/Signed.olean" Signed.lean
cd aggregate
for m in Aggregate Guard; do
    lean -o "$out/$m.olean" "$m.lean"
done
for m in Signed Aggregate Guard; do
    (cd "$out" && leanchecker "$m")
done
for m in check test_cuts test_guard bands phase; do
    python3 -B "$m.py" > "$out/$m.txt"
    shasum -a 256 "$out/$m.txt"
done
```

The three kernel replays must exit zero. The reported axioms are subsets of
`propext`, `Classical.choice`, `Quot.sound`. The finite comparisons are independent
of the Lean code. The two new modules import the original signed-row proof.

| Output | SHA-256 on the clean replay |
|---|---|
| check.txt | `92f2551b60c0fc9ec05fe727019eed6cfd11a80029928f741be932f264cf178e` |
| test_cuts.txt | `ebeda6d5f774fc8a0e24ae667c1c03050fa4f833afaf70be3418ca1829787c3a` |
| test_guard.txt | `9dce05754a254bdf779a3ec810a279a7a7d263853715f98f3aee6189f27f7c1b` |
| bands.txt | `b034ef351b84d2308561bfc9ebe9947a1701fc962ddf606a7c1e3a3c5e0206f1` |
| phase.txt | `aa646d7e27f49c7b32c6fa09fbd682de2c9d3db5628180a945bc16936f450cfb` |

* `check.py` enumerates every top word and incoming side through 5×5. For horizons
  0–128 it checks five block shapes against direct masks. For 257, 4096 and 8192
  it checks 8×5, both exact and at centre precision. The large signed sums are
  fingerprinted as the UTF-8 bytes of Python's `hex`, including any minus sign.
* `test_cuts.py` compares 963,232 wedge shifts, both decoded streams at all
  widths 1–128, coefficients and low-bit forecasts through age 256, and three
  very large times. It also checks adjacent-site collisions over all 87,376
  starting cones for lengths 1–7.
* `test_guard.py` checks 1, 3, 5, 8 and 12 guard places. At 1, 3 and 5 the numbers
  of ties were 215, 63 and 15. Every inferred XOR was checked on the actual row.
* `bands.py` and `phase.py` compare their readers on the two separate budgets.
  The harness supplies masked intervals from a full simulation as a reference.
  The height-one table supplier is independently run through 128, at **every**
  tie in the tests, at 1024 and at 4096. It uses rows strictly before the target.

For a single large sum, run `python3 -B blocks.py 4096 --full`. Drop `--full`
for the residue. To use the rounded decision run
`python3 -B -c 'import phase; print(phase.centre(4096))'` in this directory.
