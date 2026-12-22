"""Emit the two classification modules as one kit preview on stdout."""
from pathlib import Path

src = Path(__file__).resolve().parent
parts = []
imports = []
for name in ['Rule30Settling', 'Rule30MortalWest']:
    head, body = (src / (name + '.lean')).read_text().split('/-!', 1)
    imports.extend(line for line in head.splitlines() if line.startswith('public import Ruliology.'))
    parts.append('/-!' + body.replace('@[expose] public section\n', '').rstrip())
print('module')
print('\n'.join(dict.fromkeys(imports)))
print('\n@[expose] public section')
print('\n' + '\n\n'.join(parts))
