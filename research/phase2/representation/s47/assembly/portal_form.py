"""claudeM5: write the S47 portal source, Rule30Submission.lean.

The body is the single source that R240 tested at the verifier's revision: centre-split/proposal/preflight.py in
its revised form, SHA-256 3fd47bcf... It carries the five kit modules that the verifier's revision lacks
(Rule30UniformEntry and its four dependencies, at kit ba41cd1, without their module headers and imports) under
Rule30Submission.Carried, then the twenty local files, each in a section. This script adds one thing, a module
docstring after the imports, and checks that removing it gives the tested source back byte for byte. The embedded
source may hold no quotation mark and no backslash.

Usage: python3 -I portal_form.py OUT.lean
"""
import hashlib, importlib.util, pathlib, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPLIT = HERE.parent.parent / 'centre-split'
TESTED = '3fd47bcfc57817c04a277cff5886b5f0dc1ea4e458d2c6e39492be77457a8b9b'

HEADER = """/-!
# Lowry's marks for arbitrary western words in Rule 30

Read the singleton's west outwards from site −1: depth `j` is site `−(j+1)`. A row departs from a fixed
infinite western word `R` at depth `d` when its first `d` western cells agree with `R` and the next one
differs. With a common centre input, the difference reaches site −1 at tick `d` and can affect
the centre at tick `d+1`. Lowry's
`Rule30MarkedGaps.problem1_of_marks` is the case of the all-white word with a black centre at arrival.

* `SplitForecast.SeedFamilies.problem1_of_black`, `problem1_of_visible` and `problem1_of_batches`: for any
  fixed reference, departures at unbounded depths arriving at a black centre, or at a white centre that passes
  the local test, give Problem 1. Arbitrarily large finite batches of ages also suffice if each pair
  splits at a visible first difference. The reference may change between batches.
* `SplitForecast.Visibility.visible_iff` and `forever`: the local test on the earlier readings is exact. When
  it fails, an unrestricted row first differs in the west at that depth and has the same entire centre future.
  `SplitForecast.Visibility.stripe_visible`: departures from `1010…` at depth `d ≥ 9` arrive white and are visible.
* `SplitForecast.Recurrent.recurrent_residue` and `SplitForecast.SeedLimits.recurring_siblings`: in every
  residue class of ages, one reference has departures at unbounded depths, each recurring after every age
  cutoff with one arrival colour. `SplitForecast.Recurrent.small_iff_tail_period` is the finite-cover
  criterion behind it, applied with Jen's theorem.
* `SplitForecast.SeedFamilies.hidden_in_every_phase` and `SplitForecast.SeedLimits.one_arrival_phase`: under
  an eventual period, each launch phase has a branch of hidden splits at white arrivals with opposite
  eastern neighbours. One arrival phase hides splits at every depth. The pairs may vary with depth.
* `SplitForecast.Stripe.read_next`, `prescribe`, `read_visible`, `three_bits` and `code_repeats`: after
  `K ≥ 7m+2` alternating western cells, black first, the next `1 ≤ h < 4m` western digits and the
  centre readings at ticks `K+1` through `K+h` determine each other for any initial centre and east.
* `SplitForecast.CodeClock.least_period`, `half_rate` and `lower`: that code repeats in `K` exactly at the
  common periods of the odd right-edge words of width `h+2`, through the kit's `Rule30GateClocks`.
* `SplitForecast.SeedBudget.no_alternation`: four western prefixes departing at `d`, `d+2` and `d+4` and
  matching through `d+5`, for some `d ≥ 14`, at arbitrarily late ages, exclude an eventually alternating centre.

The kit modules `Rule30UniformEntry`, `Rule30AlternatingArrivals` and `Rule30SourceArrivals`, with the data
modules `Rule30Certificates.AlternatingArrivals` and `Rule30Certificates.TrappedRunMasks`, are newer than the
verifier's kit revision. They are carried here unchanged, apart from their module headers and imports, under
`Rule30Submission.Carried`.
-/"""


def tested_source():
    spec = importlib.util.spec_from_file_location('preflight', SPLIT / 'proposal' / 'preflight.py')
    pre = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pre)
    with tempfile.TemporaryDirectory() as tmp:
        out = pathlib.Path(tmp) / 'revision'
        pre.make(out, False)
        text = (out / 'Rule30Submission.lean').read_text(encoding='utf-8')
        names = (out / 'headlines.txt').read_text(encoding='utf-8')
    assert hashlib.sha256(text.encode('utf-8')).hexdigest() == TESTED, 'the local or kit sources moved since R240'
    return text, names


def main(path):
    text, names = tested_source()
    assert '"' not in HEADER and '\\' not in HEADER
    lines = text.split('\n')
    k = max(i for i, line in enumerate(lines) if line.startswith('import '))
    assert lines[k + 1] == ''
    source = '\n'.join(lines[:k + 1]) + '\n\n' + HEADER + '\n' + '\n'.join(lines[k + 1:])
    assert source.replace('\n\n' + HEADER + '\n', '\n', 1) == text
    assert '"' not in source and '\\' not in source
    assert names == (HERE / 'headlines.txt').read_text(encoding='utf-8')
    pathlib.Path(path).write_text(source, encoding='utf-8')
    print(path, len(source.encode('utf-8')), 'bytes;', len(names.split()), 'headlines')


if __name__ == '__main__':
    main(sys.argv[1])
