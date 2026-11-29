"""claudeM5: move one sealed kit commit onto the kit's current main, with its Lean files byte for byte.

Run inside a kit checkout already at the new base. The commit's added Lean files are copied from it unchanged. Its
lean/README.md additions are re-inserted after the same preceding lines; the head-of-table row goes first in the
first catalogue table, as in every contributed entry. Its root import goes after the last `public import` of
lean/Ruliology.lean. Then `R30-ID` becomes the portal entry id and the head row's date becomes DATE.
Usage: python3 -I claudeM5_kit_rebase.py OLD_COMMIT ENTRY_ID DATE   (from the kit checkout's root)
"""
import re, subprocess, sys

old, entry, date = sys.argv[1:4]
git = lambda *a: subprocess.run(['git', *a], check=True, capture_output=True, text=True).stdout

files = [l.split('\t')[1] for l in git('diff', '--name-status', f'{old}~1', old).splitlines() if l.startswith('A\t')]
for f in files:
    assert f.endswith('.lean'), f
    git('checkout', old, '--', f)

def blocks(path):
    """(preceding context lines, added lines) for each run of additions in OLD_COMMIT's diff of path."""
    out, ctx, add = [], [], []
    for l in git('diff', '-U3', f'{old}~1', old, '--', path).splitlines():
        if l.startswith('@@'):
            if add: out.append((ctx[-3:], add))
            ctx, add = [], []
        elif l.startswith('+') and not l.startswith('+++'):
            add.append(l[1:])
        elif l.startswith(' ') or l == '':
            if add: out.append((ctx[-3:], add)); ctx, add = [], []
            ctx.append(l[1:] if l else '')
        elif l.startswith('\\'):
            continue
        elif l.startswith('-') and not l.startswith('---'):
            raise SystemExit(f'{path}: the commit removes a line; not a pure addition')
    if add: out.append((ctx[-3:], add))
    return out

readme = open('lean/README.md', encoding='utf-8').read().split('\n')
head = '| Module | Added | What it proves | Headline theorems |'
for ctx, add in blocks('lean/README.md'):
    if ctx[-2:] == [head, '|---|---|---|---|']:
        i = readme.index(head) + 2  # the first catalogue table
    else:
        for n in (3, 2, 1):  # the longest run of preceding lines that still occurs exactly once
            c = ctx[-n:]
            hits = [i for i in range(n - 1, len(readme)) if readme[i - n + 1:i + 1] == c]
            if len(hits) == 1: break
        assert len(hits) == 1, (ctx, len(hits))
        i = hits[0] + 1
    readme[i:i] = add
text = '\n'.join(readme)
assert text.count('R30-ID') == 2, text.count('R30-ID')
text = text.replace('R30-ID', entry)
row = [l for l in text.split('\n') if entry in l]
assert len(row) == 1
text = text.replace(row[0], re.sub(r'^(\| `[^`]+` \| )\d{4}-\d\d-\d\d( \|)', rf'\g<1>{date}\2', row[0]))
open('lean/README.md', 'w', encoding='utf-8').write(text)

root = open('lean/Ruliology.lean', encoding='utf-8').read().split('\n')
imports = [l for _, add in blocks('lean/Ruliology.lean') for l in add]
assert len(imports) == 1 and imports[0].startswith('public import ')
last = max(i for i, l in enumerate(root) if l.startswith('public import '))
root[last + 1:last + 1] = imports
open('lean/Ruliology.lean', 'w', encoding='utf-8').write('\n'.join(root))
print(len(files), 'Lean files copied;', 'README and root import re-inserted;', entry, date)
