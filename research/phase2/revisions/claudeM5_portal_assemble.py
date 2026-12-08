"""claudeM5: one plain portal source for a revision, at the verifier's pin, from research modules and kit main.

The research modules (OWN, in build order) may import each other by file stem, kit modules, and Mathlib. Every kit
module they need that the pin lacks is carried from kit main with its own such imports, in dependency order. Each
carried or own file loses its `module` line, its imports and its `public section` line, and its body goes inside
`namespace Rule30Submission` with `open Ruliology.CellularAutomata`. Its namespaces `Ruliology.CellularAutomata.X`
become `X` there, so `Rule30Submission.X`, and fully qualified references to each carried namespace (compared
in full, so `Rule30Certificates.Y` at the pin is untouched) are renamed to match. Relative names then resolve as in the kit: through the `Rule30Submission` prefix for carried and own code,
and through the `open` line for the pin's modules. Nothing else in a file changes. A file that reopens a namespace
the pin also declares is refused, since a renamed copy could not extend it.
With KEEP_KIT_NAMESPACES=1 in the environment, carried modules keep their kit namespaces and are not wrapped (as
the posted S26 source did); only this entry's own modules go under `Rule30Submission`.
With OWN_NO_OPEN=1, this entry's own modules are wrapped without the `open Ruliology.CellularAutomata` line, for
sources that open it themselves: a second open makes names such as `evol` ambiguous (S44).
Usage: python3 -I claudeM5_portal_assemble.py KIT_LEAN PIN_LEAN HEADER OUT OWN.lean [OWN.lean ...]
"""
import os, pathlib, re, sys

CA = 'Ruliology.CellularAutomata.'
IMPORT = re.compile(r'^(?:public meta import|meta import|public import|import all|import) (\S+)\s*$')

def imports(text):
    return [m.group(1) for l in text.split('\n') if (m := IMPORT.match(l))]

def kit_path(root, m):
    return root / (m.replace('.', '/') + '.lean')

def declared_roots(text):
    return {m.group(1) for m in re.finditer(r'^namespace ' + re.escape(CA) + r'([\w.]+)', text, re.M)}

def main():
    kit, pin, header, out = (pathlib.Path(a) for a in sys.argv[1:5])
    own = [pathlib.Path(a) for a in sys.argv[5:]]
    stems = {p.stem for p in own}
    order, seen, pin_imports, mathlib = [], set(), [], False

    def visit(m):
        nonlocal mathlib
        if m in seen or m in stems:
            return
        seen.add(m)
        if m.startswith(('Mathlib', 'Init', 'Std', 'Lean')):
            mathlib = mathlib or m.startswith('Mathlib')
            if m not in pin_imports: pin_imports.append(m)
            return
        if kit_path(pin, m).exists():
            if m not in pin_imports: pin_imports.append(m)
            return
        p = kit_path(kit, m)
        assert p.exists(), f'neither the pin nor kit main has {m}'
        for i in imports(p.read_text(encoding='utf-8')):
            visit(i)
        order.append(m)

    for p in own:
        for i in imports(p.read_text(encoding='utf-8')):
            visit(i)
    carried = [(m, kit_path(kit, m).read_text(encoding='utf-8')) for m in order]
    owned = [(p.stem, p.read_text(encoding='utf-8')) for p in own]
    keep = os.environ.get('KEEP_KIT_NAMESPACES') == '1'
    roots = set()
    for _, t in (owned if keep else carried + owned):
        roots |= declared_roots(t)
    pin_roots = set()
    for f in pin.rglob('*.lean'):
        pin_roots |= declared_roots(f.read_text(encoding='utf-8', errors='replace'))
    clash = roots & pin_roots
    assert not clash, f'these namespaces are also declared at the pin: {sorted(clash)}'

    own_open = os.environ.get('OWN_NO_OPEN') != '1'

    def plain(name, text, wrap=True, open_ca=True):
        lines = text.split('\n')
        body = [l for l in lines if l.strip() not in ('module', '@[expose] public section', 'public section')
                and not IMPORT.match(l)]
        body = [re.sub(r'^(\s*(?:private |protected )?)meta (def|theorem|instance|abbrev) ', r'\1\2 ', l) for l in body]
        for l in body:
            s = l.lstrip()
            assert not s.startswith(('public ', '@[expose] public')) and not re.match(r'(private |protected )?meta ', s), (name, l[:80])
            assert not s.startswith(('#eval', '#print', '#check', '#exit')), (name, l[:80])
        t = '\n'.join(body).strip('\n')
        if not wrap:
            return t
        t = re.sub(r'^(namespace|end) ' + re.escape(CA) + r'(\w)', r'\1 \2', t, flags=re.M)
        for r in sorted(roots, key=len, reverse=True):
            t = re.sub(re.escape(CA + r) + r'(?![\w])', 'Rule30Submission.' + r, t)
        assert all(m.group(1) not in roots for m in re.finditer(re.escape(CA) + r'([\w.]*\w)', t)), name
        opener = 'open Ruliology.CellularAutomata\n' if open_ca else ''
        return 'namespace Rule30Submission\n' + opener + '\n' + t + '\n\nend Rule30Submission'

    parts = [''.join(f'import {i}\n' for i in pin_imports), '\n', header.read_text(encoding='utf-8').rstrip('\n'), '\n']
    for m, t in carried:
        parts.append(f'\n/-! ## Carried from the kit at main: {m.replace(CA, "")} -/\n\n{plain(m, t, not keep)}\n')
    for name, t in owned:
        parts.append(f'\n/-! ## {name} -/\n\n{plain(name, t, True, own_open)}\n')
    text = ''.join(parts)
    out.write_bytes(text.encode('utf-8'))
    print(out, len(text.encode('utf-8')), 'bytes;', 'pin imports:', ', '.join(i.replace(CA, '') for i in pin_imports))
    print('carried:', ', '.join(m.replace(CA, '') for m, _ in carried))
    print('quotes:', text.count('"'), 'backslashes:', text.count('\\'), 'Mathlib:', mathlib)

if __name__ == '__main__':
    main()
