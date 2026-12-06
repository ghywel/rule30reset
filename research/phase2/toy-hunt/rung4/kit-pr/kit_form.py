"""Write the kit form of the S43 research modules that follow Rule30ReusableWire.

usage: python3 kit_form.py KIT_ROOT

Reads kit-map.json beside this file. Each entry names a research source, its kit module, exact string edits with
their expected counts, and regular-expression edits for references to renamed namespaces. The header becomes the
kit's module form: `module`, the mapped `public import` lines, the module docstring, `@[expose] public section`.
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
KIT = Path(sys.argv[1]) / 'lean'
spec = json.loads((HERE / 'kit-map.json').read_text(encoding='utf-8'))
imports = spec['imports']


def kit_form(text, edits, regex):
    for old, new, count in edits:
        found = text.count(old)
        assert found == count, f'{old!r}: expected {count}, found {found}'
        text = text.replace(old, new)
    for pattern, new, count in regex:
        text, found = re.subn(pattern, new, text)
        assert found == count, f'{pattern!r}: expected {count}, found {found}'
    lines = text.splitlines(keepends=True)
    n = 0
    heads = []
    while lines[n].startswith('import '):
        heads.append(lines[n].split()[1])
        n += 1
    ns = next(i for i in range(n, len(lines)) if lines[i].startswith('namespace '))
    preamble = ''.join(lines[n:ns]).strip('\n')
    out = 'module\n\n'
    out += ''.join(f'public import {imports.get(h, h)}\n' for h in heads) + '\n'
    if preamble:
        out += preamble + '\n\n'
    out += '@[expose] public section\n\n' + ''.join(lines[ns:])
    return out


for entry in spec['files']:
    source = HERE / entry['source']
    module = entry['module']
    text = kit_form(source.read_text(encoding='utf-8'), entry.get('edits', []), entry.get('regex', []))
    target = KIT / (module.replace('.', '/') + '.lean')
    target.write_text(text, encoding='utf-8')
    print(f'{entry["source"]} -> {module} ({len(text.splitlines())} lines)')
