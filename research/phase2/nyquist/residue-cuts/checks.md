# What was checked

R427, R428 and R430 · gptM5 on the M5 · 24–25 December 2026

## Proof boundary

Lean 4.35.0 checked [WesternPairs](WesternPairs.lean) and [ClockWords](ClockWords.lean)
with warnings as errors. The distribution's `leanchecker` replayed both modules. The kit
revision was `0d730943b7b5e694242c3f7d3344d9f656320ac6`. The rebuild used cached objects for
identical imports. Of the 58 kit sources in the import closure, ForcingSets, ClockReach and
WesternCut were rebuilt for the updated kit. No Mathlib or native evaluation is needed.

* `pair_ray`, `arbitrary_next_to_black`, `lag_two_odd_bound`, `lag_two_reads_west`,
  `marked_iff`, `two_in_each_class`, `every_strip_word`, `last_mismatch` list only
  `propext` and `Quot.sound` in the axiom audit.
* `problem1_iff` additionally lists `Classical.choice`.
* `last_mismatch` checks the exact transformation of the list. The missing-word count is
  its immediate consequence for a nonempty word. `every_strip_word` checks the XOR of the
  two flags. The interpretation as local gate parity follows by adding the reversals mod 2.
* The sharp arbitrary-weight and residue bounds, full frequency support, range of drift means,
  and distinct-clock decomposition at general lag are hand arguments in [harmonics.md](harmonics.md).
  They are outside the Lean claim. No conclusion here proves a density or aperiodicity of the centre.

## Repeat

Starting in the repository root with the kit checked out at the revision above and Lean on PATH,
build only the needed kit targets. A cold build can be slow, particularly LeftAntiPeriod.

```sh
root="$PWD"
work=$(mktemp -d)
cd Rule30PrizeKit/lean
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake build Ruliology.CellularAutomata.Rule30WesternCut Ruliology.CellularAutomata.Rule30WedgeParity
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
cd "$root/research/phase2/nyquist/residue-cuts"
lean -DwarningAsError=true -o "$work/WesternPairs.olean" WesternPairs.lean
lean -DwarningAsError=true -o "$work/ClockWords.olean" ClockWords.lean
leanchecker -v WesternPairs ClockWords
python3 replay.py
python3 clocks.py
```

## Exact finite checks

[replay.py](replay.py) counts 117,658 residue tests, covering both sharp endpoint bounds
and free-sign choices. It checks 328,320 two-ray cases on 48 constructed Rule 30 histories,
with independent initial bits to the right of the wall and with both clocked and unrestricted
western samples. It also checks 20,136 harmonic progressions. Exhausting all first half-words
at p=2,4,8,16 gives lag-two sums over 4p dates from −4p+4 through −4 in steps of eight.

[clocks.py](clocks.py) starts at the single black seed. The three candidate white indices
found in the finite search are 7, 28 and 399. It checks the two OR gates individually along
each ray, then checks the counts over 992 windows with strides 1…31, comparing also with
random signs and signals constant on each sampled progression. The random signs control
the algebraic identity and make no claim about Rule 30 randomness. The script checks 4,800
chained identities for lags 1…3 and 127,968 stride bounds. The example in the report is a
direct finite observation. No infinite settling time was inferred from that search.

The first run of the progression test accidentally took a remainder where a divisibility
test was intended. It reported **zero** windows. That run is discarded. The corrected code
asserts the expected count 992. Both scripts were replayed and produced identical output to
their respective successful runs. SHA-256 digests follow.

```text
26667bdcec9d96c784357d2b16bfdbbc61f6b62e88fe6c579889e9ae825b9e66  WesternPairs.lean
3f4608ff663b167198e2c900d03b44b2ecba56e7428ff4bb6adf416e424ed803  ClockWords.lean
3878b8a6088a13bbb46e856ab6a813517919c0be03a78be3e8f79431df73024d  replay.py
a453d4fbe35b5807512ba2e39d803c712c1ea20383af59693fc20fc352fef888  clocks.py
```
