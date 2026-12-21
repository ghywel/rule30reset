"""claudeM5: write the kit revision of S49 after the maintainer's scope review of #765: two modules,
Rule30DiagonalReversal and Rule30ReversalLags.

usage: python3 -I scope_form.py OUTDIR      writes OUTDIR/Rule30DiagonalReversal.lean and OUTDIR/Rule30ReversalLags.lean

The reviewed packet b module (revision_form.py, SHA-256 c682afb1...) goes through gptM5's split
(release/scope/split.py, R279), checked by digest. The split removes the parts the maintainer listed, imports
Rule30LateObservation for History, keeps one shift and one first-split lemma, and moves the lag results to a module
importing the first. Its two outputs are asserted, and then each docstring gains a paragraph on the method, in the
style of the catalogue's recent modules.
"""
import hashlib, importlib.util, os, pathlib, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPLIT = HERE.parent / 'release' / 'scope' / 'split.py'
DIGESTS = {
    'split': '66260175aa5c8c2f88e3e91f2c77854a4a9fef95bf0f6ed83a9a59d87466ad6d',
    'Rule30DiagonalReversal': 'f4b2af0025f4c529cf3bed68ead0dd8dcf8b32316dbf7b970975c816ff95a29a',
    'Rule30ReversalLags': 'bba08478e08426444114de7163a82c41dd0b2d9e1c77d5d8351904b7b5fe24f5',
}
METHOD = {
    'Rule30DiagonalReversal': (
        "already determined dates and logarithmically growing lookback.\n-/",
        "already determined dates and logarithmically growing lookback.\n\n"
        "A first disagreement at site −1, with a common centre through the next\n"
        "tick, complements the whole diagonal record, so recovery runs date by\n"
        "date. For the omission test, join another eastern half to the original\n"
        "western half and flip one launch bit: the test becomes a finite search\n"
        "over eastern launches. Under a centre period, two clock starts share\n"
        "a western prefix, and the moving edge bounds both dates of the resulting\n"
        "disagreement.\n-/"),
    'Rule30ReversalLags': (
        "With a single changing phase every positive period lag works.\n-/",
        "With a single changing phase every positive period lag works.\n\n"
        "Slide two agreeing copies until their final selected windows differ.\n"
        "The earlier windows agree across copies, so applying the word bound to\n"
        "those and the two final windows forces a match within one copy. The\n"
        "next disagreement gives the reversal.\n-/"),
}
sha = lambda b: hashlib.sha256(b).hexdigest()


def generate():
    assert sha(SPLIT.read_bytes()) == DIGESTS['split'], 'split.py moved'
    spec = importlib.util.spec_from_file_location('revision_form', HERE / 'revision_form.py')
    form = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(form)
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / 'reviewed.lean'
        src.write_text(form.generate(), encoding='utf-8')
        work = pathlib.Path(tmp) / 'work'
        (work / 'Ruliology' / 'CellularAutomata').mkdir(parents=True)
        subprocess.run([sys.executable, '-I', str(SPLIT), str(src)], cwd=work, check=True)
        for name in ('Rule30DiagonalReversal', 'Rule30ReversalLags'):
            raw = (work / 'Ruliology' / 'CellularAutomata' / (name + '.lean')).read_bytes()
            assert sha(raw) == DIGESTS[name], ('not gptM5 split', name)
            text = raw.decode('utf-8')
            old, new = METHOD[name]
            assert text.count(old) == 1
            out[name] = text.replace(old, new)
    for text in out.values():
        assert '"' not in text and chr(92) not in text
        for word in ('claude', 'gpt', 'R27', 'M29', 'Rule30Submission', '.py', '.md', 'census', 'S49', 'proposal',
                     'sorry'):
            assert word.lower() not in text.lower(), ('internal name left in the module', word)
    return out


if __name__ == '__main__':
    d = pathlib.Path(sys.argv[1])
    for name, text in generate().items():
        (d / (name + '.lean')).write_text(text, encoding='utf-8')
        print(name, len(text.splitlines()), 'lines, sha256', sha(text.encode('utf-8')))
