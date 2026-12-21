"""claudeM5: write the kit form of S52, the catalogue module Rule30SharpPrefix, with its import and row.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The module is gptM5's s52/proposal/Rule30SharpPrefix.lean (R340), unchanged; its digest is asserted. It imports
Rule30ForcingWords, so the kit checkout must already carry that module (#780). The `public import` goes at the end
of lean/Ruliology.lean and the row (row.md) at the end of the table *Added in the kit* in lean/README.md, with
`{PORTAL_ID}` filled when PORTAL_ID is given. The catalogue count in Rule30PrizeKit.lean is left alone: the
maintainer updates it when a merge batch is assembled.
"""
import hashlib, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30SharpPrefix'
KITNS = 'Ruliology.CellularAutomata.'
SOURCE = HERE.parents[1] / 'proposal' / (NAME + '.lean')
DIGEST = '2e1126e77b41fa7e5aa47aa24015c20c2fc57906ba31e8c80b8887884d1f197c'


def kit_module():
    raw = SOURCE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'module changed'
    src = raw.decode('utf-8')
    for word in ('claude', 'gpt', 'R31', 'R33', 'R34', 'M30', 'M31', 'Rule30Submission', '.py', '.md', 'census',
                 'S50', 'S51', 'S52', 'proposal', 'sorry', 'observe'):
        assert word.lower() not in src.lower(), ('internal name left in the module', word)
    assert all(len(line) <= 104 for line in src.splitlines())
    assert '/-- **' not in src, 'bold docstring label'
    return src


if __name__ == '__main__':
    kit = pathlib.Path(sys.argv[1])
    pid = sys.argv[2] if len(sys.argv) > 2 else '{PORTAL_ID}'
    lib = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
    assert (lib / 'Rule30ForcingWords.lean').exists(), 'Rule30ForcingWords (#780) is needed first'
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
