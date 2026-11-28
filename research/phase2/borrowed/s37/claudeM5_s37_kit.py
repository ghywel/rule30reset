"""K92.5.B, claudeM5: the seven-spaced single-spike entry as kit modules, beside Rule30MassCounterexamples.

The proofs are the research modules' (research/phase2/borrowed: SevenSpacedCutoffs, SevenSpikeWindows,
SevenSpikeMassUpper, SevenSpikeGReplay, SevenSpikeGCertificates, SevenSpikeEven, SevenSpacedExcess) and the two-scale
corollary (s37/SevenSpikeTwoScales), unchanged except for these edits:
  * each module's body is placed inside `namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike`, so that its
    own namespace (SevenSpacedCutoffs, ...) becomes `Ruliology.CellularAutomata.Rule30SevenSpacedSpike.<name>`;
  * the research import names become kit module names (below);
  * SevenSpacedExcess and the corollary are joined into the headline module, with a kit docstring;
  * in SevenSpacedCutoffs, `open Rule30ZeroBoundary.IntegerForm (F iter)` names its namespace in full: inside the kit
    namespace the short name resolves twice (through the enclosing namespace and through `open
    Ruliology.CellularAutomata`), and Lean then reports `F` as ambiguous.
Output (OUT_DIR mirrors lean/Ruliology/CellularAutomata):
  Rule30Certificates/SevenSpikeCutoffs.lean        SevenSpacedCutoffs
  Rule30Certificates/SevenSpikeWindows.lean        SevenSpikeWindows
  Rule30Certificates/SevenSpikeMassUpper.lean      SevenSpikeMassUpper
  Rule30Certificates/SevenSpikeGReplay.lean        SevenSpikeGReplay
  Rule30Certificates/SevenSpikeGCertificates.lean  SevenSpikeGCertificates
  Rule30Certificates/SevenSpikeEven.lean           SevenSpikeEven
  Rule30SevenSpacedSpike.lean                      SevenSpacedExcess and SevenSpikeTwoScales
SevenSpacedCutoffs and SevenSpikeGCertificates are taken from S37_DIR, made shallow by claudeM5_s37_shallow.py (the
offset-17 tape in 2,048 segments of 3,584 ticks, and added_literal_failure moved after it), as in the portal source.
Usage: python3 -I claudeM5_s37_kit.py RESEARCH_DIR S37_DIR OUT_DIR
"""
import pathlib, sys

NS = 'Ruliology.CellularAutomata.Rule30SevenSpacedSpike'
CERT = 'Ruliology.CellularAutomata.Rule30Certificates.'
NAMES = {'SevenSpacedCutoffs': 'SevenSpikeCutoffs', 'SevenSpikeWindows': 'SevenSpikeWindows',
         'SevenSpikeMassUpper': 'SevenSpikeMassUpper', 'SevenSpikeGReplay': 'SevenSpikeGReplay',
         'SevenSpikeGCertificates': 'SevenSpikeGCertificates', 'SevenSpikeEven': 'SevenSpikeEven'}
KIT_IMPORTS = {'Ruliology.CellularAutomata.Rule30MassCounterexamples'}

MAIN_DOC = '''/-!
# One added black cell beyond a seven-spaced cut: a sharp wall deadline and the optimal mass intercepts

`Rule30MassCounterexamples.Suffix.row n q` is the seven-spaced reference beside a white wall: black cells 2 and 4,
the spikes `1 + 7i` for `i < n`, and a suffix `q` from the first omitted spike `c = cut n = 1 + 7n` on. One added
black cell at `c + k` is `q = 2^k`. `GWord (tr Y) H` says the wall trace of `Y` passes the G test at every tick
`t < H` (`Rule30PeriodTwoMass`).

* `SevenSpikeGCertificates.all_deadlines`: for every `n ≥ 1` and `k`, the row fails a G test before `c + 44`.
  `SevenSpacedCutoffs.sharp_first_G`: on `n = 551499 + j·2^46` with `k = 17` the first failure is exactly `c + 43`.
* `SevenSpacedCutoffs.two_black_bits_of_survival`, `SevenSpacedCutoffs.black_bit_of_survival`: for every suffix
  `q`, passing every test through `c + 43` forces two black cells among its first 44 cells, and passing every test
  through `c + 17` forces one among its first 18.
* `SevenSpacedCutoffs.all_horizon_intercept_iff`, `SevenSpacedCutoffs.even_horizon_intercept_iff`: over the whole
  family the least `b` with `H ≤ 7·wt H Y + b` at every accepted horizon containing the seed is 23, and 22 at even
  horizons. Both are attained at unbounded horizons (`arbitrarily_late_excess_23`,
  `arbitrarily_late_even_excess_22`), so `MassFloor 7 d` needs `d ≥ 23` (`necessary_slope_seven_intercept`).

Offsets `k ≥ 18` fail by `c + 17` from eighteen white suffix cells (`SevenSpikeWindows.eighteen_white`), `k = 0` at
the next ordinary cut, offsets 1 to 8 within eight driven periods (`SevenSpikeMassUpper.first_eight`), and offsets
9 to 17 by nine checkpoint tapes (`SevenSpikeGCertificates`). Galindo's moving strip carries each tape to every seed
length.
-/'''


def convert(path, extra_after_body=None):
    lines = path.read_text(encoding='utf-8').split('\n')
    assert lines[0] == 'module', path
    out = []
    seen_section = False
    for l in lines:
        if l.startswith(('public import ', 'import all ')):
            kw = 'public import ' if l.startswith('public import ') else 'import all '
            mod = l[len(kw):].strip()
            if mod in KIT_IMPORTS:
                out.append(l)
            else:
                assert mod in NAMES, (path, l)
                out.append(kw + CERT + NAMES[mod])
            continue
        assert not l.startswith('import '), (path, l)
        if l == 'open Rule30ZeroBoundary.IntegerForm (F iter)':
            l = 'open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm (F iter)'
        out.append(l)
        if l == '@[expose] public section':
            assert not seen_section
            seen_section = True
            out += ['', f'namespace {NS}', '']
    assert seen_section, path
    text = '\n'.join(out).rstrip('\n')
    if extra_after_body:
        text += '\n\n' + extra_after_body.strip('\n')
    return text + f'\n\nend {NS}\n'


def body_of(path):
    """A research module's text after its `@[expose] public section` line."""
    s = path.read_text(encoding='utf-8')
    return s[s.index('@[expose] public section\n') + len('@[expose] public section\n'):]


def main():
    research, s37, out = (pathlib.Path(a) for a in sys.argv[1:4])
    cert = out / 'Rule30Certificates'
    cert.mkdir(parents=True, exist_ok=True)
    files = {}
    for src, dst in NAMES.items():
        files[cert / f'{dst}.lean'] = convert((s37 if src in ('SevenSpacedCutoffs', 'SevenSpikeGCertificates') else research) / f'{src}.lean')
    excess = convert(research / 'SevenSpacedExcess.lean', body_of(s37 / 'SevenSpikeTwoScales.lean'))
    # the research docstring of SevenSpacedExcess stands before the section line; put the kit docstring first
    excess = excess.replace('import all Ruliology.CellularAutomata.Rule30MassCounterexamples\n',
                            'import all Ruliology.CellularAutomata.Rule30MassCounterexamples\n\n' + MAIN_DOC + '\n', 1)
    files[out / 'Rule30SevenSpacedSpike.lean'] = excess
    for p, t in files.items():
        low = t.lower()
        assert 'claude' not in low and 'gpt' not in low and 'intel' not in low, p
        p.write_text(t, encoding='utf-8')
        print(p.relative_to(out), len(t.encode('utf-8')), 'bytes')


if __name__ == '__main__':
    main()
