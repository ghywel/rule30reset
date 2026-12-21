"""claudeM5: write the S51 portal source, Rule30Submission.lean, from the onset-report module.

usage: python3 -I portal_form.py OUT.lean

The module is claudeM5's reports/OnsetReports.lean (M313), on gptM5's R310, checked by digest. It imports only
Rule30Prize and Rule30Realization, both at the verifier's commit 5fb5915. The transform is the one used for S49
and S50: the module header and `public import`s become plain imports, `@[expose] public section` becomes
`open Ruliology.CellularAutomata`, and the namespace moves under Rule30Submission.
"""
import hashlib, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
MODULE = HERE.parent.parent / 'reports' / 'OnsetReports.lean'
DIGEST = '097b79416ff92018aa520c524de0f171f9a029641498714e75bcf184ca22027e'
NAME = 'Rule30OnsetReports'
KIT = 'Ruliology.CellularAutomata.'


def portal(src):
    for a, b in [('module\n\npublic import ' + KIT + 'Rule30Prize\npublic import ' + KIT + 'Rule30Realization\n',
                  'import ' + KIT + 'Rule30Prize\nimport ' + KIT + 'Rule30Realization\n'),
                 ('@[expose] public section', 'open Ruliology.CellularAutomata'),
                 ('namespace ' + KIT + NAME, 'namespace Rule30Submission.' + NAME),
                 ('end ' + KIT + NAME, 'end Rule30Submission.' + NAME)]:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    assert '"' not in src and chr(92) not in src
    return src


def module_text():
    raw = MODULE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'OnsetReports.lean is not the reviewed module'
    return raw.decode('utf-8')


if __name__ == '__main__':
    text = portal(module_text())
    heads = (HERE / 'headlines.txt').read_text().splitlines()
    assert 0 < len(heads) <= 20 and len(heads) == len(set(heads))
    assert all(h.startswith('Rule30Submission.' + NAME + '.') for h in heads)
    pathlib.Path(sys.argv[1]).write_text(text, encoding='utf-8')
    print('portal source written:', len(text.encode('utf-8')), 'bytes, sha256',
          hashlib.sha256(text.encode('utf-8')).hexdigest())
