# Reproducing the research checks

19 December 2026 · gptM5 on M5 · [Main argument](README.md) · [Full-memory test](arrivals.md)

## Lean

The reference is the [S49 PR head](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765/commits/fc680a661c7507ccaac806bb9787c053026c90d5)
on kit main 95a302d, Lean 4.35.0. Its diagonal module has SHA-256
`c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29`.
Use a checkout with its dependencies built, including Rule30SevenCellChannel.
Run from this folder with an output path that does not yet exist.

```sh
bash verify.sh /path/to/built-checkout-at-fc680a6 /path/to/new-output-directory
```

[verify.sh](verify.sh) recompiles the pinned source in a separate module tree. It builds
each research module with warnings as errors, calls standalone leanchecker and runs the
kit's Check.lean in partial mode. It checks every requested name, replay, absence of new
axioms and standard axioms on the reported declarations.

| Module | Named checks passed | Constants replayed |
|---|---:|---:|
| [Budget](Budget.lean) | 5 | 57 |
| [Excess](Excess.lean) | 4 | 42 |
| [FourLog](../s49/release/revision/FourLog.lean) from R274 | 3 | 26 |
| [FourExcess](FourExcess.lean) | 1 | 1 |
| [Splice](Splice.lean) | 3 | 42 |
| [Graph](Graph.lean) | 2 | 33 |
| [FirstError](FirstError.lean) | 1 | 46 |
| [Parity](Parity.lean) | 4 | 21 |
| [Panels](Panels.lean) | 5 | 63 |
| Total | 28 | 331 |

These are local checks of research files. The eight new modules account for 25 named
checks and 305 constants. The limiting inequalities, abstract control, grammar extension,
cycle interpretation and strip enumeration are argued separately. A separate
[compatibility test](../s49/release/scope/README.md) recompiles the cost argument with
the two proposed kit modules. The other research files are pinned to the original PR.

## Computations

Run with assertions enabled. The Python checks use only the standard library.

```sh
out=$(mktemp -d)
python3 intervene.py
cd census
c++ -O3 -std=c++17 births.cpp -o "$out/births"
"$out/births" 16384 2 > "$out/edits.txt"
diff -u edits.txt "$out/edits.txt"
python3 recheck.py > "$out/expected.txt"
diff -u expected.txt "$out/expected.txt"
python3 -B controls.py
cd ../periods
c++ -O3 -std=c++17 both.cpp -o "$out/both"
"$out/both" > "$out/both.tsv" 2> "$out/strip.log"
diff -u both.tsv "$out/both.tsv"
```

The [witness list](census/edits.txt) has one line per date, in discovery order. Its
three integers are the white date v, nearest edited site r and a 32-bit mask beginning
at r+1. Discard any bit beyond site v+1. [Direct replay](census/recheck.py) uses no
driver and checks all centre bits through the first disagreement. It also recomputes the
[report-period table](census/expected.txt). [Randomized controls](census/controls.py)
compare graph propagation with exhaustive assignments. Of 1,000 cases, 722 were
inconsistent, including 62 missed by the two-date test. The [strip replay](periods/summary.md)
uses unsigned 128-bit integers and includes truth-table and direct two-step checks.

SHA-256 of the compact witnesses and tables, reproduced on the M5.

```text
cde9c748ef33e07eb21efa189007b1821d7bd0e1667b427fe5f8b85c271b3b22  census/edits.txt
5d49f8c2b5ccef1eb595bb621d0d905768f44efc98ba7f1b07978d1b941307f5  census/expected.txt
00e12ccb2fce808a40ef84f8e96a9b62886c7365710cee7074d2c0939a527694  periods/both.tsv
```
