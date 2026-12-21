"""claudeM5: write the S50 portal source, Rule30Submission.lean, from the forcing-word module.

usage: python3 -I portal_form.py OUT.lean

The module is claudeM5's universal/ForcingWords.lean (M309), checked by digest. It imports only Rule30Prize and
Rule30LightCone, both at the verifier's commit 5fb5915, and carries its own copy of the eight-tick shield, since
Rule30WesternReferences is not at that commit. The transform is the one used for S49: the module header and
`public import`s become plain imports, `@[expose] public section` becomes `open Ruliology.CellularAutomata`,
and the namespace moves under Rule30Submission.
"""
import hashlib, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
MODULE = HERE.parent.parent / 'universal' / 'ForcingWords.lean'
DIGEST = 'fc84044ab723ab730e908ce53edd99a08f5b024b37820a743958ef71036551de'
NAME = 'Rule30ForcingWords'
KIT = 'Ruliology.CellularAutomata.'


def portal(src):
    for a, b in [('module\n\npublic import ' + KIT + 'Rule30Prize\npublic import ' + KIT + 'Rule30LightCone\n',
                  'import ' + KIT + 'Rule30Prize\nimport ' + KIT + 'Rule30LightCone\n'),
                 ('@[expose] public section', 'open Ruliology.CellularAutomata'),
                 ('namespace ' + KIT + NAME, 'namespace Rule30Submission.' + NAME),
                 ('end ' + KIT + NAME, 'end Rule30Submission.' + NAME)]:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    assert '"' not in src and chr(92) not in src
    return src


def module_text():
    raw = MODULE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'ForcingWords.lean is not the reviewed module'
    return raw.decode('utf-8')


if __name__ == '__main__':
    text = portal(module_text())
    heads = (HERE / 'headlines.txt').read_text().splitlines()
    assert 0 < len(heads) <= 20 and len(heads) == len(set(heads))
    assert all(h.startswith('Rule30Submission.' + NAME + '.') for h in heads)
    pathlib.Path(sys.argv[1]).write_text(text, encoding='utf-8')
    print('portal source written:', len(text.encode('utf-8')), 'bytes, sha256',
          hashlib.sha256(text.encode('utf-8')).hexdigest())
