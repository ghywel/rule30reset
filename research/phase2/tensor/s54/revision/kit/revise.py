"""Revise the kit form of S54 for the maintainer's changes on the kit pull request (M329).

The module states the window argument for any family of periodic templates and keeps the finite lag results;
the 28-sample instance stays in the submission. QuietCheck.lean beside the module recovers the posted statements.
usage: python3 -I revise.py KIT_ROOT PORTAL_ID
"""
import hashlib, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30Quiet'
SOURCE = HERE.parent / (NAME + '.lean')
DIGEST = 'f2f95bcf2d5e11bbb90d8fdbe087dede7bdefe815ffa5df71bef974421fc3e47'


def kit_module():
    raw = SOURCE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'module changed'
    src = raw.decode('utf-8')
    for word in ('claude', 'gpt', 'R35', 'R36', 'M32', 'Rule30Submission', '.py', '.md', 'census', 'S53', 'S54',
                 'proposal', 'sorry', 'condrey', 'foltz', 'un1crom', '14179', 'native_decide', 'motif', 'Splice'):
        assert word.lower() not in src.lower(), ('internal name or instance left in the module', word)
    assert all(len(line) <= 104 for line in src.splitlines())
    assert '/-- **' not in src and '**' not in src, 'bold in a docstring'
    return src


if __name__ == '__main__':
    kit = pathlib.Path(sys.argv[1]); pid = sys.argv[2]
    assert re.fullmatch(r'R30-\d{8}-[0-9a-f]{6}', pid)
    module = kit / 'lean' / 'Ruliology' / 'CellularAutomata' / (NAME + '.lean')
    assert module.exists(), 'apply to the branch that adds the module'
    row = (HERE / 'row.md').read_text(encoding='utf-8').strip('\n')
    assert row.count('{PORTAL_ID}') == 2 and len(row.replace('{PORTAL_ID}', pid)) <= 1900
    assert len(row.split(' | ')) == 4
    row = row.replace('{PORTAL_ID}', pid)
    readme = kit / 'lean' / 'README.md'
    t = readme.read_text(encoding='utf-8')
    old = [m for m in re.finditer(r'^\| `' + NAME + r'` \|[^\n]*\n', t, flags=re.M)]
    assert len(old) == 1, 'expected one row'
    src = kit_module()
    t = t[:old[0].start()] + row + '\n' + t[old[0].end():]
    module.write_text(src, encoding='utf-8')
    readme.write_text(t, encoding='utf-8')
    print('revised', NAME, '; row', len(row), 'characters')
