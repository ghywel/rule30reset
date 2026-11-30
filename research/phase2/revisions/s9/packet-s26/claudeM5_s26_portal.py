"""claudeM5: the portal source of the S26 replacement, at the Mathlib pin.

The posted source of R30-20261126-97edd5 is kept verbatim (it carries S9's kit modules and holds the S26 theorems in
`Rule30Submission`), except that one doc comment names the S9 entry by its portal id, and a new header follows the
imports. `InteriorDiscrepancy` is appended: its imports become `import Mathlib.Tactic` beside the others, its namespace
`Rule30InteriorDiscrepancy` becomes `Rule30Submission.InteriorDiscrepancy`, and `open Rule30RealDensityRegion`, the
research name of the S26 source, becomes `open Rule30Submission`. Nothing else changes.
Usage: python3 -I claudeM5_s26_portal.py POSTED.lean INTERIOR.lean HEADER.lean OUT.lean
"""
import pathlib, re, sys
posted, interior, header, out = (pathlib.Path(a) for a in sys.argv[1:5])
p = posted.read_text(encoding='utf-8')
old = 'The physical construction is the arbitrary controller schedule from S9.'
assert p.count(old) == 1
p = p.replace(old, 'The physical construction is the arbitrary controller schedule from R30-20261123-b2be99.')
lines = p.split('\n')
last = max(i for i, l in enumerate(lines) if l.startswith('import '))
imports = [l for l in lines[:last + 1] if l.startswith('import ')]
rest = '\n'.join(lines[last + 1:]).strip('\n')
i = interior.read_text(encoding='utf-8')
assert i.startswith('import Rule30RealDensityRegion\nimport Mathlib.Tactic\n')
body = i.split('\n', 2)[2].strip('\n')
for a, b in (('namespace Rule30InteriorDiscrepancy\n', 'namespace Rule30Submission.InteriorDiscrepancy\n'),
             ('end Rule30InteriorDiscrepancy', 'end Rule30Submission.InteriorDiscrepancy'),
             ('open Rule30RealDensityRegion\n', 'open Rule30Submission\n')):
    assert body.count(a) == 1, a
    body = body.replace(a, b)
imports.append('import Mathlib.Tactic')
text = '\n'.join(imports) + '\n\n' + header.read_text(encoding='utf-8').rstrip('\n') + '\n\n' + rest + \
       '\n\n/-! ## InteriorDiscrepancy -/\n\n' + body + '\n'
for pat in (r'\bS\d{1,2}\b', r'Rule30RealDensityRegion\b'):
    assert not re.search(pat, text), pat
out.write_text(text, encoding='utf-8')
print(out, len(text.encode('utf-8')), 'bytes;', 'quotes', text.count('"'))
