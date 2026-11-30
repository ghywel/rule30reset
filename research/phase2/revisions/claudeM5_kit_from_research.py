"""claudeM5: a revision's research files as kit modules, unchanged apart from the module-system header.

MAP.json: {"files": [[research_path, kit_module], ...], "catalogue": kit_module,
           "catalogue_imports": [kit_module, ...], "edits": {research_path: [[old, new], ...]}}
kit_module is relative to Ruliology.CellularAutomata (for example "Rule30Certificates.OuterCoverPairs").
A file already in `module` form keeps its header, with imports of other research files renamed. A plain file gets
`module`, its imports as `public import` (research stems renamed), and `@[expose] public section` after its leading
module doc. The catalogue module also imports `catalogue_imports`, so that `import Ruliology` brings them. Each edit
must match exactly once. Refuses text naming a generator script, a worker, an S-number or a ledger post.
Usage: python3 -I claudeM5_kit_from_research.py KIT_ROOT MAP.json   (paths in MAP.json relative to MAP.json's folder)
"""
import json, pathlib, re, sys

CA = 'Ruliology.CellularAutomata.'
IMPORT = re.compile(r'^(public import|import all|import) (\S+)\s*$')

def main():
    root, mp = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    spec = json.loads(mp.read_text(encoding='utf-8'))
    base = mp.parent
    stems = {pathlib.Path(p).stem: k for p, k in spec['files']}
    for path, kit in spec['files']:
        t = (base / path).read_text(encoding='utf-8')
        for old, new in spec.get('edits', {}).get(path, []):
            assert t.count(old) == 1, (path, old[:50])
            t = t.replace(old, new)
        lines = t.split('\n')
        is_module = lines[0].strip() == 'module'
        imports, body = [], []
        for l in (lines[1:] if is_module else lines):
            m = IMPORT.match(l)
            if m:
                kind, name = m.groups()
                name = CA + stems[name] if name in stems else name
                imports.append(f'{kind if is_module else "public import"} {name}')
            else:
                body.append(l)
        if kit == spec.get('catalogue'):
            imports += [f'public import {CA}{k}' for k in spec.get('catalogue_imports', [])]
        text = '\n'.join(body).strip('\n')
        if not is_module:
            assert '@[expose] public section' not in text, path
            m = re.match(r'(/-!.*?-/)\s*', text, re.S)
            text = (m.group(1) + '\n\n@[expose] public section\n\n' + text[m.end():]) if m else \
                   ('@[expose] public section\n\n' + text)
        out = 'module\n\n' + '\n'.join(imports) + '\n\n' + text + '\n'
        for pat in (r'\.py\b', r'\.cpp\b', r'(?i)claudeM5|claudeIntel|claudeCloud|gptIntel|gptM5',
                    r'\bS\d{1,2}\b', r'\b[MINK]\d{2,3}\b|\bR(?!30-)\d{2,3}\b'):
            assert not re.search(pat, out), (path, pat, re.search(pat, out).group(0))
        p = root / 'lean' / (CA + kit).replace('.', '/')
        p = p.with_suffix('.lean')
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(out, encoding='utf-8')
        print(p.relative_to(root), len(out.encode('utf-8')), 'bytes')

if __name__ == '__main__':
    main()
