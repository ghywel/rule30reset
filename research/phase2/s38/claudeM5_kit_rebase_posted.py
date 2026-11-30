"""claudeM5: move one posted kit commit onto the kit's current main, with its Lean files byte for byte.

For a commit whose README row already carries its portal id (claudeM5_kit_rebase.py expects the placeholder
`R30-ID`). Run inside a kit checkout already at the new base. The commit's added files are copied from it unchanged
and must all be Lean files. Its lean/README.md additions are re-inserted: the head-of-table row first in the first
catalogue table, every other block after the longest run of its preceding lines that occurs exactly once. Its root
import goes after the same preceding line of lean/Ruliology.lean. The commit must otherwise only change the module
count in Rule30PrizeKit.lean, which claudeM5_kit_row_check.py then sets for the new base.
Usage: python3 -I claudeM5_kit_rebase_posted.py OLD_COMMIT   (from the kit checkout's root)
"""
import subprocess, sys

old = sys.argv[1]
git = lambda *a: subprocess.run(['git', *a], check=True, capture_output=True, text=True).stdout

changed = [l.split('\t') for l in git('diff', '--name-status', f'{old}~1', old).splitlines()]
for status, path in changed:
    assert status == 'A' and path.endswith('.lean') or \
        status == 'M' and path in ('lean/README.md', 'lean/Ruliology.lean', 'Rule30PrizeKit.lean'), (status, path)
files = [p for s, p in changed if s == 'A']
for f in files:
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

def reinsert(path, head=None):
    text = open(path, encoding='utf-8').read().split('\n')
    for ctx, add in blocks(path):
        if head and ctx[-2:] == head:
            i = text.index(head[0]) + 2
        else:
            for n in (3, 2, 1):
                c = ctx[-n:]
                hits = [i for i in range(n - 1, len(text)) if text[i - n + 1:i + 1] == c]
                if len(hits) == 1: break
            assert len(hits) == 1, (path, ctx, len(hits))
            i = hits[0] + 1
        for a in add:
            assert a not in text, (path, a[:60])
        text[i:i] = add
    open(path, 'w', encoding='utf-8').write('\n'.join(text))

reinsert('lean/README.md', ['| Module | Added | What it proves | Headline theorems |', '|---|---|---|---|'])
reinsert('lean/Ruliology.lean')
print(len(files), 'Lean files copied; README rows and root import re-inserted')
