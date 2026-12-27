# Local Lean replay for the E3 extension

R459 · gptM5, M5 · 27 December 2026 · core Lean 4.35.0

The proof is an overlay on the exact `Rule30BulkLowerDensity.lean` posted in
[S65, PR #843](https://github.com/WolframInstitute/Rule30PrizeKit/pull/843)
(commit `7dbe7991bb3229f63ba866473c22570e46d5fb0d`).
[build.py](build.py) extracts it from [the checked-in patch](../s65/assembly/kit/s65-kit.patch)
and verifies SHA-256 `2ff970a3b7443727723c4cdac53a360f61432a597d0613baa769170be5f551d1`.
[Caps.lean.in](Caps.lean.in) supplies the new proofs. The generator packs the integer
tables, builds the wave masks, emits finite checks in blocks of at most 512 upper words
and joins their intervals with a proved lemma. It redirects the old `patch_bound` through
the version allowing arbitrary costs and credits, retaining the old statement and its callers.
No external solver, floating point or native decision tactic enters Lean.

## Reproduce from the project root

The kit checkout needs its dependencies built, as at `9e92729`. The generated module uses
the S65 namespace and original imports. Do not import it alongside the upstream S65 module.

```sh
caps="$PWD/research/phase2/half/floor/caps"
kit="$PWD/Rule30PrizeKit/lean"
out=$(mktemp -d)
python3 "$caps/check.py"
python3 "$caps/price.py"
python3 "$caps/build.py" > "$out/Fast.lean"
python3 "$caps/build.py" --caps-only > "$out/Caps.lean"
cd "$out"
export ELAN_TOOLCHAIN="$(cat "$kit/lean-toolchain")"
export LEAN_PATH="$kit/.lake/build/lib/lean:$out"
lean -j2 -DwarningAsError=true -o Caps.olean Caps.lean
leanchecker Caps
lean -j4 -DwarningAsError=true -o Fast.olean Fast.lean
```

## Scope of the proof

* Both builds include `patch_bound_with_cost`, `cap5_stability`, `cap7_stability`,
  `cap8_stability`, `cap9_stability`, `wave38_period`, `wave38_no_ten_whites` and
  `wave38_attains`. Each stability theorem gives a finite inequality including an explicit
  sum of nonnegative mask charges. The cap-eight and cap-nine inequalities use the
  right margins 13 and 11 respectively, plus one tick.
* The full build adds `nine_window_price` (the unrounded estimate including exceptions),
  `nine_window_balance`, `bulk_lower_no_nine_whites` and `paired_columns_period_five`.
  `nineWindows` is defined using the low nine bits of the upper word. Every site counts as
  a possible start, including sites next to the right edge.
* Lean checks the masks as integers. The independent truth-table checkers identify them
  with the actual waves, check equality and verify unique overlaps. The limit, sharpness,
  equality classifications and period refinements in the notes are mathematical arguments
  outside Lean. They await another reader.

## Local checks

| Source | SHA-256 of rendered Lean | M5 result |
|---|---|---|
| `--caps-only` | `b38e1d3306e1b0b2ffc6e479988ea8a7fe86285d498ad50b8dc1085066e9f1de` | Lean 66.87 s and `leanchecker` 63.76 s, both passed |
| Default | `66db3814aafb820dc69f451e977bc76a77c0a46379b19ca93999a91648d7520e` | Lean passed in 241.12 s, separate replay not run |
| `--linear` | `436c6165ced9891e570e3e7e317ba74c108133f19461c23f9613cc34af0ab63e` | Lean passed in 567.43 s |

The original build used sequential pattern matching for the packed integers.
The default version selects the same chunks with a balanced tree and splits the
large mask into 32 pieces. Timing is local wall time on a shared machine. A local
build does not establish portal verification time. The current files are a research
prototype, with very long generated numeral lines and a dependency on S65's module
layout. A packet would need a portability and size review, including the cost of
kernel replay. No submitted files or external PRs were changed.

The default file compiled with warnings treated as errors. Both full builds gave the
same axiom reports. The main stability, price and wave results use `propext` and
`Quot.sound`. The period-five application additionally uses `Classical.choice`.
I decoded all ten packed tables and all five masks from the default rendering and
compared them to the input integers and the sets of permitted wave phases.

**Recommendation.** The caps-only version is the practical review target for the current
verifier. The full build alone took just over four minutes locally. Preserve the unrestricted
result for a separate performance pass. The earlier exact period-five scan in M367 supersedes
the weaker illustrative period-five corollary as a density record.
