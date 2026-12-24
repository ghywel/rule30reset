"""claudeM5 (S57 assembly, M334, row revised M335): the kit form of gptM5's ClockReach.lean (R407-R409) and its catalogue entry.

usage: python3 -I kit_form.py                      write ../Rule30ClockReach.lean, the kit form
       python3 -I kit_form.py KIT_ROOT [PORTAL_ID]  also add it, its import and its row to a kit checkout
The changes to the source are only these: a module docstring that states what is proved, a section comment
without a contributor's name, three lines wrapped to the kit's 104 characters, and shallow proofs of the two
gap certificates (same statements). The portal source is derived
from the kit form (../portal_form.py), so both carry the same proofs. Leave the catalogue count to the maintainer.
"""
import hashlib, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30ClockReach'
KITNS = 'Ruliology.CellularAutomata.'
SOURCE = HERE.parents[3] / 'half' / 'paired' / 'front' / 'ClockReach.lean'
DIGEST = 'dae73ba44624dcd827c08f391584a6652c0b5a4f4769344fc8013bfcacd05f1f'
DOC = '''/-!
# White runs limited by a settled western clock

Rows are read from their leftmost black cell. If diagonals k−1 and k repeat with period p from
T, a white run of length L read along a fixed physical column, starting at distance m from the
edge at age a, satisfies L + k ≤ m + 2 when k ≥ 3, p ≥ 1, a ≥ T + 4p² + 3p + 1 and
m ≥ k + 4p + 3 (`white_run_of_pair`). Equal prefixes through k at T and T + p suffice
(`white_run_of_return`). For every configuration with a leftmost black cell, the prefix through
`depth n` repeats with period 2^(4+n) from `onset (2^(4+n))` (`boundary`). Hence
L + 14⌊log₂ a⌋ + 87656 ≤ m in every column when a ≥ 262144 and a ≤ 2m (`every_column`), and
at the centre of the single seed (`seed_log`).
-/'''
# The two certificates are proved through a staged, shallow evaluation (gap_block.lean, M334): LeanLink's
# in-process KernelCheck rejected the direct `decide +kernel` proofs for deep recursion.
GAP_OLD = '''set_option maxRecDepth 250000
set_option maxHeartbeats 3200000
set_option Elab.async false

private theorem gap24 : pairedGapExclude 24 12 5 0 0 = true := by decide +kernel
private theorem gap26 : pairedGapExclude 26 10 2 2 0 = true := by decide +kernel
'''
EDITS = [
    ('module docstring', re.compile(r'/-!\n# How far the western clock rules out a white run\n.*?\n-/', re.S), DOC),
    ('section comment',
     "/-! Antipov's two certificate inputs rechecked with the kit's\n"
     "pairedGapExclude. Replace this section by the upstream gap lemma if merged. -/",
     '/-! Gap certificates at widths 24 and 26 for `pairedGapExclude`, checked by the kernel. The first\n'
     'plane is packed by halving and every stage is evaluated before the final loops, which keeps the\n'
     'kernel\'s recursion shallow enough for an in-process check. -/'),
    ('long line 104',
     'theorem stripe_stop (law : Recurrence b) (root : b 0 0 = true) {k T p a : Nat} (hk : 1 ≤ k) (hp : 0 < p)\n',
     'theorem stripe_stop (law : Recurrence b) (root : b 0 0 = true) {k T p a : Nat}\n    (hk : 1 ≤ k) (hp : 0 < p)\n'),
    ('long line 239',
     '  exact fun t ht => ⟨both _ (by omega) (by omega) start.1 t ht,both _ (by omega) (by omega) start.2 t ht⟩\n',
     '  exact fun t ht =>\n    ⟨both _ (by omega) (by omega) start.1 t ht,both _ (by omega) (by omega) start.2 t ht⟩\n'),
    ('long line 433',
     '  refine ⟨d, ⟨?_,?_,?_⟩,?_,?_, fun i => ⟨cycle i,fun t ht => uniform_period law i t (by omega)⟩⟩\n',
     '  refine ⟨d, ⟨?_,?_,?_⟩,?_,?_,\n    fun i => ⟨cycle i,fun t ht => uniform_period law i t (by omega)⟩⟩\n'),
    ('gap certificates', GAP_OLD, (HERE / 'gap_block.lean').read_text(encoding='utf-8')),
]
INTERNAL = ('claude', 'gpt', 'R40', 'M33', 'S57', 'Rule30Submission', '.py', '.md', 'proposal', 'sorry',
            'native_decide', 'bv_decide', 'antipov', 'lowry', 'cappallo', 'herbert', 'quint', 'gemini', 'dyer',
            'benboubakeur', 'perez', 'bair82', 'aiovernight', 'R30-', '#504', 'PR ')


def kit_module():
    raw = SOURCE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'source changed'
    src = raw.decode('utf-8')
    for what, old, new in EDITS:
        if isinstance(old, str):
            assert src.count(old) == 1, what
            src = src.replace(old, new)
        else:
            src, n = old.subn(lambda _: new, src)
            assert n == 1, what
    for word in INTERNAL:
        assert word.lower() not in src.lower(), ('internal or personal name left in the module', word)
    long = [i + 1 for i, line in enumerate(src.splitlines()) if len(line) > 104]
    assert not long, ('lines over 104 characters', long)
    assert '/-- **' not in src and '**' not in src, 'bold in a docstring'
    return src


if __name__ == '__main__':
    src = kit_module()
    out = HERE.parent / (NAME + '.lean')
    out.write_text(src, encoding='utf-8')
    print(out.name, len(src.encode('utf-8')), 'bytes, sha256', hashlib.sha256(src.encode('utf-8')).hexdigest())
    if len(sys.argv) > 1:
        kit = pathlib.Path(sys.argv[1])
        pid = sys.argv[2] if len(sys.argv) > 2 else '{PORTAL_ID}'
        lib = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
        assert not (lib / (NAME + '.lean')).exists(), 'already in the catalogue'
        (lib / (NAME + '.lean')).write_text(src, encoding='utf-8')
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
