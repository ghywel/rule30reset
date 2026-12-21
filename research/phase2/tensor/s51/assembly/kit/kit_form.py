"""claudeM5: write the kit form of S51, the catalogue module Rule30OnsetReports, with its import, row and count.

usage: python3 -I kit_form.py CLEAN_KIT_ROOT [PORTAL_ID]

The module is reports/OnsetReports.lean (the digest is asserted in ../portal_form.py). Kit main has
Rule30ClockEntry, which the verifier's commit lacks, so the kit form imports it and adds one bridge:
`seed_clock_iff` identifies `Clock seed` with `Rule30ClockEntry.Center`. Everything else is the reviewed module.
The `public import` goes at the end of lean/Ruliology.lean, the row (row.md) at the end of the table *Added in the
kit* in lean/README.md, with `{PORTAL_ID}` filled when PORTAL_ID is given, and the catalogue count in
Rule30PrizeKit.lean is raised to the number of module files. Run it on a clean checkout of kit main.
"""
import importlib.util, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30OnsetReports'
KITNS = 'Ruliology.CellularAutomata.'

spec = importlib.util.spec_from_file_location('portal_form', HERE.parent / 'portal_form.py')
form = importlib.util.module_from_spec(spec)
spec.loader.exec_module(form)


def kit_module():
    src = form.module_text()

    def swap(a, b):
        nonlocal src
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    swap('public import ' + KITNS + 'Rule30Realization\n',
         'public import ' + KITNS + 'Rule30Realization\npublic import ' + KITNS + 'Rule30ClockEntry\n')
    swap('For the single seed both conditions hold (`seed_white`, `seed_east`), so Problem 1 holds exactly\n'
         'when for every `p > 0` a window of `p+2` reports fails arbitrarily late (`criterion`).\n',
         'For the single seed both conditions hold (`seed_white`, `seed_east`), so Problem 1 holds exactly\n'
         'when for every `p > 0` a window of `p+2` reports fails arbitrarily late (`criterion`). At the seed\n'
         '`Clock` is `Rule30ClockEntry.Center` (`seed_clock_iff`).\n')
    swap('\nend ' + KITNS + NAME + '\n',
         '\n/-- At the seed, a period of the centre from `s` is the catalogue\'s `Rule30ClockEntry.Center`. -/\n'
         'theorem seed_clock_iff (s p : Nat) : Clock seed s p ↔ Rule30ClockEntry.Center s p := by\n'
         '  unfold Clock Rule30ClockEntry.Center\n'
         '  simp only [C, evol_seed]\n'
         '\nend ' + KITNS + NAME + '\n')
    for word in ('claude', 'gpt', 'R31', 'M30', 'M31', 'Rule30Submission', '.py', '.md', 'census', 'S50', 'S51',
                 'proposal', 'sorry', 'observe'):
        assert word.lower() not in src.lower(), ('internal name left in the module', word)
    assert all(len(line) <= 104 for line in src.splitlines())
    return src


if __name__ == '__main__':
    kit = pathlib.Path(sys.argv[1])
    pid = sys.argv[2] if len(sys.argv) > 2 else '{PORTAL_ID}'
    lib = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
    assert not (lib / (NAME + '.lean')).exists(), 'already in the catalogue'
    (lib / (NAME + '.lean')).write_text(kit_module(), encoding='utf-8')

    ruli = kit / 'lean' / 'Ruliology.lean'
    t = ruli.read_text(encoding='utf-8')
    imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
    t = t[:imports[-1]] + 'public import ' + KITNS + NAME + '\n' + t[imports[-1]:]
    ruli.write_text(t, encoding='utf-8')

    row = (HERE / 'row.md').read_text(encoding='utf-8').strip('\n')
    cells = row.split(' | ')
    assert row.count('{PORTAL_ID}') == 2 and len(row) <= 1900 and len(cells) == 4
    assert all('|' not in c for c in cells[1:3])
    row = row.replace('{PORTAL_ID}', pid) + '\n'
    readme = kit / 'lean' / 'README.md'
    t = readme.read_text(encoding='utf-8')
    added = t.index('## Added in the kit')
    section = t[added:t.index('## Certificate data')]
    ends = [m.end() for m in re.finditer(r'^\| `[^\n]*\|\n', section, flags=re.M)]
    t = t[:added + ends[-1]] + row + t[added + ends[-1]:]
    readme.write_text(t, encoding='utf-8')

    count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
    root = kit / 'Rule30PrizeKit.lean'
    t = root.read_text(encoding='utf-8')
    old = re.search(r'the whole catalog, (\d+) modules', t)
    assert old, 'catalogue count not found'
    t = t[:old.start(1)] + str(count) + t[old.end(1):]
    root.write_text(t, encoding='utf-8')
    print('kit form written:', NAME, '; row', len(row.rstrip('\n')), 'characters; catalogue', old.group(1), '->',
          count)
