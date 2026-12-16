"""claudeM5: the S45 kit contribution on kit main b679dcf (packet b, R216), after kit_form.py.

Runs gptM5's split.py (release/split.py, R215 addendum 1) on the decoder module, which proves `Pulse.base` by four
kernel checks in place of one, then updates the comments that described one evaluation, in the words of gptM5's
tested candidate (release/s45-kit-b679dcf.zip), with one capital restored. The output equals that candidate but for
the capital. No proof line changes here beyond split.py's.

Usage: python3 -I kit_form.py PORTAL_SOURCE KIT_ROOT [PORTAL_ID]; python3 -I kit_b.py KIT_ROOT
"""
import hashlib, pathlib, subprocess, sys

kit = pathlib.Path(sys.argv[1])
here = pathlib.Path(__file__).resolve().parent
split = here.parent.parent / 'release' / 'split.py'
assert hashlib.sha256(split.read_bytes()).hexdigest() == \
    '42b0aaedeb013445cf11ed2f2c6935cbf940e65d27ef261776146acbae26a69b', 'split.py is not the R215 version'
ca = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
decoder = ca / 'Rule30Certificates' / 'NegabinaryDecoder.lean'
subprocess.run([sys.executable, '-I', str(split), str(decoder)], check=True)

EDITS = {
    decoder: [
        ("the terminal state one tick earlier. Its finite step `base` is four bit-sliced evaluations by `decide +kernel`: each\n"
         "cell position",
         "the terminal state one tick earlier. The proof of `base` uses four bit-sliced checks by `decide +kernel`. Each\n"
         "cell position"),
        ("held in one 32,768-bit integer, so one evaluation of the circuit below checks the backward decoder\n"
         "for every row at once. `base` is that evaluation; the lemmas after it read one bit of it back as the\n"
         "statement for one row, and tie rows to Rule 30's cells. -/",
         "held in one 32,768-bit integer. The four checks split the first two choices and retain every row.\n"
         "The lemmas after `base` read one bit back as the statement for one row and tie rows to Rule 30's cells. -/"),
    ],
    ca / 'Rule30NegabinaryTripling.lean': [
        ("terminal state one tick earlier (`Pulse.decoder`). The finite step is one bit-sliced evaluation (`Pulse.base`):\n"
         "  each cell of all",
         "terminal state one tick earlier (`Pulse.decoder`). Four bit-sliced checks prove `Pulse.base`.\n"
         "  Each cell of all"),
    ],
    kit / 'lean' / 'README.md': [
        ("proved for all 32,768 terminal rows by one bit-sliced kernel evaluation,",
         "proved for all 32,768 terminal rows by four bit-sliced kernel checks,"),
        ("`101`; one bit-sliced evaluation of the backward decoder on all 32,768 terminal rows",
         "`101`; four bit-sliced checks of the backward decoder on all 32,768 terminal rows"),
    ],
}
for path, edits in EDITS.items():
    t = path.read_text(encoding='utf-8')
    for old, new in edits:
        assert t.count(old) == 1, (path.name, old[:60])
        t = t.replace(old, new)
    path.write_text(t, encoding='utf-8')
    print(path.relative_to(kit), len(edits), 'comment edits')
