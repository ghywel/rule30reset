"""claudeM5: write the S48 portal source, Rule30Submission.lean.

The body is gptM5's single source, tested at the verifier's revision in R268: proposal/preflight.py, SHA-256
8f25562b... It carries the parts of four kit modules that the verifier's revision lacks, then SparseSpan,
ThreeWhites and SparsePhase, each in a section. This script adds three things:
* a module docstring after the imports;
* before the closing `end Rule30Submission`, a section carrying the part of the kit module Rule30ExitPhase (at kit
  336d661, unchanged at 946f547) that the bridge uses: the local equations and the refined white phase through
  `exit_white_of_trivial`. Its declaration bodies are verbatim; the module header and imports are dropped, as
  preflight.py does for the other carried modules;
* then claudeM5's research-block bridge, review/ExitBridge.lean, in a section, with the namespace treatment
  preflight.py gives the local files.
Removing the three gives the tested source back byte for byte. The embedded source may hold no quotation mark and
no backslash.

Usage: python3 -I portal_form.py OUT.lean
"""
import hashlib, importlib.util, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
PERIODS = HERE.parent.parent
TESTED = '8f25562bfc69c58cf5dff734535780360cd07c6c15ffa25966a8b43e0d582667'
REV = '336d66114571fa6b632eda7832428969a6b67769'
EXIT_PATH = 'lean/Ruliology/CellularAutomata/Rule30ExitPhase.lean'
EXIT_LINES = [(43, 58), (89, 144), (225, 225)]

HEADER = """/-!
# Sparse Rule 30 periods and the one phase where the west can change

Fix any row with a leftmost black cell and any site `m`. Suppose column `m` has period `p > 0` from `T`, and let
`k` be the number of white ticks in `[T, T+p)`. Neither the transient nor the minimality of `p` is assumed.

* `Rule30SparseSpan.segmentLimit`: an interval from `T` on that ends at a white date `v`, where the eastern
  neighbour differs between `v` and `v+p`, has length at most `limit` of its white count, including `v`.
  `limit` begins 0, 9, 23, 48, 82 and continues `b + (13(b/4+1)+10)/2` (`firstLimits`).
* `Rule30SparseSpan.periodLimit`: `p ≤ limit k`. `Rule30ThreeWhites.period47`: `p ≤ 47` when `k = 3`.
* `Rule30SparsePhase.threshold` and `bands`: if `k = 1` or `p > 9 + limit (k-1)`, the cycle cannot be cut into
  two arcs that each end at such a change (`NoSplit k p`).
* `Rule30SparsePhase.least`: then every eventual period of the column, from any onset, is at least `p`.
* `Rule30SparsePhase.single`, `active` and `uniquePhase`: then from `T+p` the western neighbour is constant on
  each phase but one. That phase `r` is white. For every positive multiple `h` of `p`, every white date from
  `T+p` on where the eastern neighbour differs at lag `h` lies on phase `r`, and arbitrarily late such dates
  exist, at which the western neighbour differs too.
* `Rule30SparseExit.exitAtSparse`: for the single seed's centre with `p > 1`, every return to that phase from
  `T+p` on is a refined white phase of `Rule30ExitPhase` at stride `p` itself. Its exit signal is not
  eventually periodic, so it lies in one of the two nontrivial cases of `ExitBoundCore`.

The kit modules `Rule30PulseRelay`, `Rule30FivePairRelay`, `Rule30WallPotential` (with its certificate) and
`Rule30ExitPhase` are newer than the verifier's kit revision. The declarations used here are carried unchanged,
apart from their module headers and imports, under `Rule30Submission.Ruliology.CellularAutomata`.
-/"""


def tested_source():
    spec = importlib.util.spec_from_file_location('preflight', PERIODS / 'proposal' / 'preflight.py')
    pre = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pre)
    text = pre.generate()
    assert hashlib.sha256(text.encode('utf-8')).hexdigest() == TESTED, 'the local or kit sources moved since R268'
    return text, pre


def exit_part(pre):
    raw = subprocess.check_output(['git', '-C', str(pre.KIT), 'show', f'{REV}:{EXIT_PATH}']).decode()
    lines = raw.splitlines(keepends=True)
    parts = [''.join(lines[a - 1:b]) for a, b in EXIT_LINES]
    body = pre.body('\n'.join(parts))
    assert body.startswith('namespace Ruliology.CellularAutomata.Rule30ExitPhase\n')
    assert body.endswith('end Ruliology.CellularAutomata.Rule30ExitPhase')
    for name in ('structure Phase', 'theorem center_return', 'theorem exit_white_of_trivial', 'theorem center_succ'):
        assert name in body, name
    return f'-- Rule30ExitPhase at {REV}\n' + body


def bridge_part(pre):
    text = pre.body((PERIODS / 'review' / 'ExitBridge.lean').read_text(encoding='utf-8'))
    return text.replace('namespace ' + pre.BASE, 'namespace ').replace('end ' + pre.BASE, 'end ')


def main(path):
    text, pre = tested_source()
    assert '"' not in HEADER and '\\' not in HEADER
    lines = text.split('\n')
    k = max(i for i, line in enumerate(lines) if line.startswith('import '))
    assert lines[k + 1] == ''
    source = '\n'.join(lines[:k + 1]) + '\n\n' + HEADER + '\n' + '\n'.join(lines[k + 1:])
    tail = 'end Rule30Submission\n'
    assert source.endswith(tail) and source.count(tail) == 1
    extra = '\n'.join(['section', exit_part(pre), 'end', '', 'section', bridge_part(pre), 'end', '', ''])
    source = source[:-len(tail)] + extra + tail
    back = source.replace(extra, '', 1).replace('\n\n' + HEADER + '\n', '\n', 1)
    assert back == text, 'removing the additions must give the tested source'
    assert '"' not in source and '\\' not in source
    pathlib.Path(path).write_text(source, encoding='utf-8')
    print(path, len(source.encode('utf-8')), 'bytes; sha256', hashlib.sha256(source.encode('utf-8')).hexdigest())


if __name__ == '__main__':
    main(sys.argv[1])
