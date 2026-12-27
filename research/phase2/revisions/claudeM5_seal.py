"""claudeM5: seal a built submission packet (METHOD section 12, step 3), after tools/portal/build_notebook.wl.

PACKET_ROOT holds packet/ (the portal files, with essay.nb and build.json already built), kit/ and build/.
Writes packet/pins.json, pinning the SHA-256 of every file in packet/ except pins.json itself and the private
response, with the verifier's kit commit, the problem, the claim and the repository; then PACKET_ROOT/SHA256SUMS over
every file in the root; then PACKET_ROOT.zip. Refuses if build.json reports a failed check, or if any text file holds
a local path.
Usage: python3 -I claudeM5_seal.py PACKET_ROOT KIT_COMMIT [SUPERSEDES|-] [PROBLEM]
PROBLEM is the prize problem the entry addresses (1, 2 or 3; default 1); it must match the replaced entry's, and the
"Problem N" among the essay's Keywords (S65 packet b was sealed with the wrong one).
SUPERSEDES, an entry id, makes the packet an update to that earlier entry (pins.json "supersedes").
"""
import hashlib, json, os, pathlib, sys, zipfile

root, kit = pathlib.Path(sys.argv[1]), sys.argv[2]
supersedes = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != '-' else None
problem = sys.argv[4] if len(sys.argv) > 4 else '1'
assert problem in ('1', '2', '3'), problem
import re
assert supersedes is None or re.fullmatch(r'R30-\d{8}-[0-9a-f]{6}', supersedes), supersedes
packet = root / 'packet'
assert len(kit) == 40, 'give the full verifier commit'
build = json.loads((packet / 'build.json').read_text())
for k in ('built', 'embedded_source_matches', 'abstract_matches', 'kernelcheck_ok', 'iconized'):
    assert build.get(k) is True, (k, build.get(k))
assert build.get('failed_outputs') == 0 and build.get('message_cells') == 0 and build.get('local_paths') == 0, build
assert build.get('hidden_sources') == 0, 'the notebook never links a listed source: ' + str(build.get('hidden_sources'))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
skip = {'pins.json', 'response.private.json'}
files = {str(p.relative_to(packet)): sha(p) for p in sorted(packet.rglob('*')) if p.is_file() and p.name not in skip}
for need in ('essay.nb', 'title.txt', 'authors.txt', 'agent.txt', 'headlines.txt', 'abstract.txt',
             'Rule30Submission.lean', 'essay.md', 'post.sh', 'post.wl', 'build.json', 'receipts/check-pin.json'):
    assert need in files, need
assert build['source_sha256'] == files['Rule30Submission.lean'] and build['notebook_sha256'] == files['essay.nb']
heads = [h for h in (packet / 'headlines.txt').read_text(encoding='utf-8').splitlines() if h.strip()]
assert 1 <= len(heads) <= 20, f'the portal takes 1 to 20 headlines, not {len(heads)}'
named = re.findall(r'Problem (\d)', re.search(r'^Keywords:.*$', (packet / 'essay.md').read_text(encoding='utf-8'), re.M).group(0))
assert named == [problem], f'the essay names Problem {named} in its Keywords, not {problem}'
abstract = (packet / 'abstract.txt').read_text(encoding='utf-8')
assert abstract.count('[') == abstract.count(']') and abstract.count('(') == abstract.count(')'), \
    'unbalanced brackets in abstract.txt: the essay front matter would swallow the following lines'
pins = {'files': files, 'kitCommit': kit, 'problem': problem, 'claim': 'partial',
        'repository': 'https://github.com/ghywel/rule30reset'}
if supersedes:
    pins['supersedes'] = supersedes
(packet / 'pins.json').write_text(json.dumps(pins, indent=1) + '\n')
bad = tuple(''.join(x) for x in (('/Us', 'ers/'), ('/pri', 'vate/'), ('/ho', 'me/'), ('kuro', 'kendo')))
lines = []
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.name == 'SHA256SUMS' or p.name == 'response.private.json': continue
    if p.suffix in ('.md', '.txt', '.lean', '.json', '.patch', '.py', '.sh', '.wl'):
        t = p.read_text(encoding='utf-8', errors='replace')
        assert not any(b in t for b in bad), ('local path in', p)
    lines.append(f'{sha(p)}  ./{p.relative_to(root)}')
(root / 'SHA256SUMS').write_text('\n'.join(lines) + '\n')
out = root.with_suffix('.zip')
with zipfile.ZipFile(out, 'w', zipfile.ZIP_DEFLATED) as z:
    for p in sorted(root.rglob('*')):
        if p.is_file() and p.name != 'response.private.json':
            z.write(p, str(pathlib.Path(root.name) / p.relative_to(root)))
print(out, os.path.getsize(out), 'bytes, sha256', sha(out))
print('pins.json', sha(packet / 'pins.json'), len(files), 'files pinned')
