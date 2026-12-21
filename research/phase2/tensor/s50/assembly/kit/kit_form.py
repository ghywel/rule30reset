"""claudeM5: write the kit form of S50, the catalogue module Rule30ForcingWords, with its import, row and count.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The module is universal/ForcingWords.lean (the digest is asserted in ../portal_form.py) with two kit reuses, since
kit main has what the verifier's commit lacks:
  * the local eight-tick shield section is dropped, and its two uses call Rule30WesternReferences.Stripe.shield
    on the history `evol X`, which satisfies Rule30CoincidentForks.IsR30 by definition;
  * the local `Patch` is dropped for Rule30EasternRuns.Patch, the same definition.
The `public import` goes at the end of lean/Ruliology.lean, the row (row.md) at the end of the table *Added in the
kit* in lean/README.md, with `{PORTAL_ID}` filled when PORTAL_ID is given, and the catalogue count in
Rule30PrizeKit.lean is raised to the number of module files. Run it on a clean checkout of kit main.
"""
import importlib.util, pathlib, re, sys, textwrap

HERE = pathlib.Path(__file__).resolve().parent
NAME = 'Rule30ForcingWords'
KITNS = 'Ruliology.CellularAutomata.'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def kit_module():
    src = load('portal_form', HERE.parent / 'portal_form.py').module_text()

    def swap(a, b, count=1):
        nonlocal src
        assert src.count(a) == count, (a, src.count(a))
        src = src.replace(a, b)

    swap('public import ' + KITNS + 'Rule30LightCone\n',
         'public import ' + KITNS + 'Rule30EasternRuns\npublic import ' + KITNS + 'Rule30LightCone\n'
         'public import ' + KITNS + 'Rule30WesternReferences\n')
    start, end = src.index('section Shield\n'), src.index('end Shield\n') + len('end Shield\n\n')
    src = src[:start] + src[end:]
    swap('    have s := (shield X (2*(q:Int)) (t-9) (fun u l r => ih u (by omega) (by omega))).2\n',
         '    have s := (shield (x := evol X) (fun _ _ => rfl) (2*(q:Int)) (t-9)\n'
         '      (fun u l r => ih u (by omega) (by omega))).2\n')
    swap('have s := shield X (2*((n/2:Nat):Int))', 'have s := shield (x := evol X) (fun _ _ => rfl) (2*((n/2:Nat):Int))')
    swap('open Rule30LightCone (evol_window)\n', 'open Rule30LightCone (evol_window)\nopen Rule30WesternReferences.Stripe (shield)\n')
    swap('(`shield`)', '(`Rule30WesternReferences.Stripe.shield`)')
    start = src.index('Black at a site from tick')
    end = src.index('(`west`).', start) + len('(`west`).')
    src = src[:start] + textwrap.fill(' '.join(src[start:end].split()), width=104, break_on_hyphens=False) + src[end:]
    swap('''/-- The row at time `a` agrees with `y` on the sites from `-r` to `r`. -/
def Patch (x : Row) (a r : Nat) (y : Row) : Prop :=
  ∀ i : Int, -(r:Int) ≤ i → i ≤ (r:Int) → evol x a i = y i

''', '')
    swap('open Rule30LightCone (evol_window)\n', 'open Rule30LightCone (evol_window)\nopen Rule30EasternRuns (Patch)\n')
    for word in ('claude', 'gpt', 'R31', 'M30', 'Rule30Submission', '.py', '.md', 'census', 'S50', 'proposal',
                 'sorry', 'observe'):
        assert word.lower() not in src.lower(), ('internal name left in the module', word)
    assert '"' not in src and chr(92) not in src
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
