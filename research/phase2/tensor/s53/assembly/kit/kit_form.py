"""claudeM5: write the kit form of S53, the catalogue module Rule30Settling, with its import and row.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The module is ../Rule30Settling.lean: gptM5's s53/proposal/Rule30Settling.lean (R353) with one section added for the
edge window, its import and two docstring lines. Its digest is asserted. The `public import` goes at the end of
lean/Ruliology.lean and the row (row.md) at the end of the table *Added in the kit* in lean/README.md, with
`{PORTAL_ID}` filled when PORTAL_ID is given. The catalogue count in Rule30PrizeKit.lean is left alone: the
maintainer updates it when a merge batch is assembled.
"""
import hashlib, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30Settling'
KITNS = 'Ruliology.CellularAutomata.'
SOURCE = HERE.parent / (NAME + '.lean')
DIGEST = '8f5e69c3199ff667821192fb6629f6860c5c4c05d68758b430b00a7190208d64'


def kit_module():
    raw = SOURCE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'module changed'
    src = raw.decode('utf-8')
    for word in ('claude', 'gpt', 'R31', 'R33', 'R34', 'R35', 'M30', 'M31', 'M32', 'Rule30Submission', '.py',
                 '.md', 'census', 'S50', 'S51', 'S52', 'S53', 'proposal', 'sorry', 'observe'):
        assert word.lower() not in src.lower(), ('internal name left in the module', word)
    assert all(len(line) <= 104 for line in src.splitlines())
    assert '/-- **' not in src, 'bold docstring label'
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
    print('kit form written:', NAME, '; row', len(row.rstrip('\n')), 'characters; catalogue count left alone')
