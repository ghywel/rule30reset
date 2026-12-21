"""Kit form for the S50 revision. Apply this file in assembly/kit/.

Usage: python3 -IB kit_form.py CLEAN_KIT_ROOT [PORTAL_ID]

Start from the digest-checked research module. Use EasternRuns.Patch and
the public western stripe diagonal via the center's black triangle. The
portal version still supplies its own shield at the older verifier pin.
"""
import importlib.util, pathlib, re, sys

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
    start, end = src.index('Black at a site from tick'), src.index('-/\n\n@[expose]')
    src = src[:start] + '''The center's black run yields a western stripe by `Rule30CenterRuns.black_triangle_evol`.
The moving edge of `Rule30WesternReferences.Stripe.diagonal` then supplies both boundary values
(`boundary`). In the finite triangle each cell is the reading on its own antidiagonal XOR a Boolean
function of earlier readings (`east`), and left permutivity carries the same form west (`west`).
''' + src[end:]
    # Only the temporal-to-spatial conversion is new in this boundary proof.
    start, end = src.index('section Shield'), src.index('/-- After `K ≥')
    src = src[:start] + src[end:]
    start, end = src.index('  by_cases p : n%2'), src.index('private theorem xor_congr_iff')
    src = src[:start] + '''  -- Shift the center to the stripe theorem's site -1.
  let y := fun t (i : Int) => evol X t (i+1)
  have hy : Rule30CoincidentForks.IsR30 y := by
    intro t i
    change rule (evol X t (i+1-1)) (evol X t (i+1)) (evol X t (i+1+1)) =
      rule (evol X t (i-1+1)) (evol X t (i+1)) (evol X t (i+1+1))
    rw [show i+1-1=i-1+1 by omega]
  have a : Prefix y K := by
    intro d hd
    unfold y
    rw [show -1-(d:Int)+1 = 0-d by omega]
    exact Rule30CenterRuns.black_triangle_evol X 0 0 K (by simpa using h) d 0 (by omega) (by omega)
  simpa only [y, show (n:Int)+1+1 = n+2 by omega] using diagonal hy a wide n hn

''' + src[end:]
    swap('open Rule30LightCone (evol_window)\n',
         'open Rule30LightCone (evol_window)\nopen Rule30WesternReferences.Stripe (Prefix diagonal)\n')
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
