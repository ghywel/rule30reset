"""Write the kit form of the core part of portal entry S44 (the single-flip reach bounds on two-column entropy).

usage: python3 kit_form.py KIT_ROOT

Joins the core research modules into three certificate modules and one catalogue row, all under the namespace
root Ruliology.CellularAutomata.Rule30FlipReachEntropy. Each research module becomes one `section`, so its `open`
lines stay local; its top-level namespace N becomes Rule30FlipReachEntropy.N, and references between modules then
resolve through the enclosing namespace. Mathlib modules stay at the portal: the kit gets the natural-number forms.
Sources are the research files in ../../intel (and ../../../entangled-pairs/TracePairs.lean), with the packet's
src/ copies where they exist (HealingRecord and ArrivalMultiplicity come from ../../k136 through src/) and the
kit-only edits in EDITS. EastDependence is a Mathlib file; only its
natural-number part goes in (`Deficit`).
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
INTEL = HERE.parents[1] / 'intel'
SRC = HERE.parent / 'src'
KIT = Path(sys.argv[1]) / 'lean' / 'Ruliology' / 'CellularAutomata'
ROOT = 'Ruliology.CellularAutomata.Rule30FlipReachEntropy'
CA = 'Ruliology.CellularAutomata.'
NAMES = {'CubeBoundary', 'CubeCollision', 'FlipRecord', 'PhysicalEntropy', 'OriginMean', 'FirstHitLower',
         'FirstHitMean', 'EastCorner', 'CornerGates', 'CornerDeficit', 'CornerOrder', 'CornerPhysical',
         'CornerGateCore', 'CornerPhysicalCount', 'CornerSharp', 'TracePairs', 'EastDependence', 'HealingRecord',
         'ArrivalMultiplicity'}

FILES = [
    ('Rule30Certificates.FlipReachCube', ['Init'],
     'Finite fair cubes: fibre tables, the entropy-influence inequality in natural numbers, rotation of the free '
     'bits, and collision counts.',
     ['CubeBoundary', 'CubeTable', 'CubeRotation', 'CubeCollision']),
    ('Rule30Certificates.FlipReachPhysical', [CA + 'Rule30Certificates.FlipReachCube', CA + 'Rule30LightCone', CA + 'Rule30Coupled'],
     'The adjacent-column word at sites -1 and 0, the historical westward record of one flipped cell, and the '
     'identification of each eastern pivotal input with a record event.',
     ['FlipRecord', 'PhysicalEntropy']),
    ('Rule30Certificates.FlipReachCorner', [CA + 'Rule30Certificates.FlipReachPhysical'],
     'The two furthest eastern inputs of the adjacent-column cone: after a black cell they enter through their OR, '
     'and on a gate event of probability 2^-L the word splits their four values three to one.',
     ['TracePairs', 'CornerGates', 'EastCorner', 'CornerDeficit', 'CornerOrder', 'CornerPhysical', 'CornerGateCore']),
    ('Rule30FlipReachEntropy', [CA + 'Rule30Certificates.FlipReachCorner', CA + 'Rule30HealingBound'],
     None,
     ['OriginMean', 'Deficit', 'FirstHitLower', 'FirstHitMean', 'CornerPhysicalCount', 'CornerSharp',
      'HealingRecord', 'ArrivalMultiplicity']),
]

ROW_DOC = """/-!
# Two Rule 30 columns and the westward reach of one flipped cell

On a row of independent fair bits, observe sites -1 and 0 from tick 0 through tick L. `PhysicalEntropy.label L` is
that word, on the cube of the 2L+2 seed bits at sites -L-1 through L. `OriginMean.record L u` is the greatest distance
west reached through tick L by a flip of site 0; each threshold is read on a ring whose windows carry its full-line
law (`OriginMean.threshold_window`).

* `OriginMean.entropy_origin_record`: in natural numbers, 2^(n 2^n) <= 2^(2^n (L+2) + sum of records) * prod m^m over
  the word fibres, n = 2L+2. Taking logarithms: the Shannon entropy of the word is at most L+2 plus the mean record.
* `EastDependence.inside_record`: the directed single-bit edges inside the word fibres and the summed records add up
  to L * 2^n exactly; the difference between the two sides of the entropy bound is the averaged conditional dual
  total correlation of the eastern seed bits.
* `HealingRecord.reach_le_frontier`, `HealingRecord.halfline_le_frontier`: a flip of site 0 seen at or west of -j by
  tick L satisfies j + B <= L, where B counts the black cells read in the first L ticks by the recruitment frontier of
  `Rule30HealingBound`; the same bound holds for every change confined to the eastern half-line. On a fair row the
  reads are fair coins, so the mean record is at most L/2.
* `CornerPhysicalCount.physical_product`, `CornerSharp.product_two`: at every L >= 2, 2^L faces in the two furthest
  eastern inputs split three to one, each costing a factor 27/16 in the product; at L = 2 the bound is attained.
* `FirstHitLower.first_contact`, `FirstHitLower.paired_errors`, `FirstHitMean.origin_record_forecast`,
  `FirstHitMean.origin_band_forecast`: on a first arrival from depth j the row and its flip at j have the same
  western history and opposite next centre colours, so every forecast from the western past errs on one of the two;
  summed over a finite cube, twice the errors bound the record gains.
* `ArrivalMultiplicity.multiplicity_forecast_bound`: with D the number of listed eastern sources first arriving at the
  forecast tick and e the error of any forecast from the western past, summed over a finite cube,
  (sum D)^2 + 2 (sum e)(sum D) <= 4 (sum e)(sum D^2); with one source this is `FirstHitLower.finite_forecast_bound`.

The real-valued forms (Shannon entropy, the collision bound, the dependence floor and the conditional entropy of the
next centre reading) use Mathlib and are in the portal entry.
-/"""


def read(name):
    if name == 'TracePairs':
        return (INTEL.parents[1] / 'entangled-pairs' / 'TracePairs.lean').read_text(encoding='utf-8')
    if name == 'Deficit':
        t = read('EastDependence')
        body = t[t.index('def inside'):t.index('def posteriorDependence')].rstrip()
        return ('/-! The natural-number part of the deficit identity: directed edges inside the word fibres plus\n'
                'the summed single-flip records equal L times the cube size. -/\nnamespace EastDependence\n'
                'open CubeBoundary (tab sumx total)\nopen PhysicalEntropy (label)\n\n' + body + '\n\nend EastDependence\n')
    p = SRC / f'{name}.lean'
    return (p if p.exists() else INTEL / f'{name}.lean').read_text(encoding='utf-8')


# Kit-only edits, each with the number of times it applies. Under the module system an exposed public definition
# cannot use a private one: TracePairs' `completion` uses `stage`, which uses `repair`.
EDITS = {
    'TracePairs': [('private def repair (', 'def repair (', 1), ('private def stage (', 'def stage (', 1)],
}


def part(name):
    text = read(name)
    for old, new, count in EDITS.get(name, []):
        assert text.count(old) == count, (name, old)
        text = text.replace(old, new)
    lines = [l for l in text.split('\n') if not l.startswith('import ')]
    out = []
    for l in lines:
        m = re.match(r'^(namespace|end) (\w+)\s*$', l)
        if m and m.group(2) in NAMES:
            l = f'{m.group(1)} {ROOT}.{m.group(2)}'
        if l.strip() == 'open Ruliology.CellularAutomata':
            continue
        out.append(l)
    body = '\n'.join(out).strip('\n')
    assert '#eval' not in body and '#print' not in body and 'sorry' not in body, name
    return f'section\n\n{body}\n\nend\n'


for module, imports, doc, parts in FILES:
    head = 'module\n\n' + ''.join(f'public import {i}\n' for i in imports if i != 'Init') + '\n'
    head += (ROW_DOC if doc is None else f'/-! {doc} -/') + '\n\n@[expose] public section\n\n'
    text = head + '\n'.join(part(p) for p in parts)
    target = KIT / (module.replace('.', '/') + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding='utf-8')
    print(f'{module}: {", ".join(parts)} ({len(text.splitlines())} lines)')
