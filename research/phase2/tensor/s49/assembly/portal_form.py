"""claudeM5: write the S49 portal source, Rule30Submission.lean, from the packet b module (revision_form.py).

usage: python3 -I portal_form.py OUT.lean

The transform is gptM5's (proposal/preflight.py, R271): the module header and `public import` become a plain import
of Rule30Prize, `@[expose] public section` becomes `open Ruliology.CellularAutomata`, and the namespace moves under
Rule30Submission. Applied to R271's file it gives R271's tested source, SHA-256 8c470879... (asserted). No kit module
is carried: the verifier's revision already has everything imported.
"""
import hashlib, importlib.util, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30DiagonalReversal'
KIT = 'Ruliology.CellularAutomata.'
TESTED = '8c470879e2102fb0df7a01814227a384462e31e0e25c67b83d21733ac4021b08'


def portal(src):
    for a, b in [('module\n\npublic import ' + KIT + 'Rule30Prize\n', 'import ' + KIT + 'Rule30Prize\n'),
                 ('@[expose] public section', 'open Ruliology.CellularAutomata'),
                 ('namespace ' + KIT + NAME, 'namespace Rule30Submission.' + NAME),
                 ('end ' + KIT + NAME, 'end Rule30Submission.' + NAME)]:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    assert '"' not in src and chr(92) not in src
    return src


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


if __name__ == '__main__':
    form = load('module_form', HERE / 'module_form.py')
    r271 = (form.PROPOSAL / (NAME + '.lean')).read_text(encoding='utf-8')
    assert hashlib.sha256(portal(r271).encode('utf-8')).hexdigest() == TESTED, 'not the R271 transform'
    text = portal(load('revision_form', HERE / 'revision_form.py').generate())
    heads = (HERE / 'headlines.txt').read_text().splitlines()
    assert len(heads) == 20 == len(set(heads)) and all(h.startswith('Rule30Submission.' + NAME + '.') for h in heads)
    pathlib.Path(sys.argv[1]).write_text(text, encoding='utf-8')
    print('portal source written:', len(text.encode('utf-8')), 'bytes, sha256',
          hashlib.sha256(text.encode('utf-8')).hexdigest())
