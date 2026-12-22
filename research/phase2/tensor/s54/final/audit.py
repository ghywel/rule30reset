"""Offline release check of the sealed C packet and its single-sentence repair."""
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

if not __debug__:
    raise SystemExit('assertions required')
here = Path(__file__).resolve().parent
base = here.parent
files = ('packet/Rule30Submission.lean','packet/essay.nb','packet/abstract.txt',
         'packet/pins.json','kit/s54-kit.patch','kit/pr-body.md')
def digest(data):
    return sha256(data).hexdigest()

def audit(path, expected):
    assert digest(path.read_bytes()) == expected
    print(path.name, expected)
    with ZipFile(path) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) == 72
        assert all(n.startswith(path.stem+'/') and '..' not in n.split('/') for n in names)
        d = {n.split('/',1)[1]:z.read(n) for n in names}
    manifest = d.pop('SHA256SUMS')
    assert manifest == (here/(path.stem[4:]+'.sha256')).read_bytes()
    assert len(manifest.splitlines()) == 71
    assert {line.split('  ./')[1]:line.split('  ./')[0] for line in manifest.decode().splitlines()} == {
        k:digest(v) for k,v in d.items()}
    pins = json.loads(d['packet/pins.json'])
    assert len(pins['files']) == 12
    assert pins == dict(kitCommit='5fb591588cfa869bfdc47946799b5ddd70a903d1',
                        claim='partial',problem='1',repository='https://github.com/ghywel/rule30reset',
                        files={k[7:]:digest(v) for k,v in d.items()
                               if k.startswith('packet/') and k!='packet/pins.json'})
    build = json.loads(d['packet/build.json'])
    assert build['notebook_sha256'] == digest(d['packet/essay.nb'])
    assert build['notebook_bytes'] == len(d['packet/essay.nb'])
    assert build['embedded_source_sha256'] == [digest(d['packet/Rule30Submission.lean'])]
    assert all(build[k] for k in ('built','iconized','embedded_source_matches','abstract_matches','kernelcheck_ok'))
    assert build['output_cells'] == 8 and not any(build[k] for k in
        ('hidden_sources','failed_outputs','message_cells','local_paths'))
    for side, proof, n, count, record in [('packet','pin',20,722,'packet/receipts/check-pin.json'),
                                         ('kit','main',9,133,'kit/check-row-headlines.json')]:
        receipt = json.loads(d[record])
        assert receipt == json.loads((here/'checks'/(proof+'.json')).read_text())
        assert receipt == json.loads((base/'release'/'revision'/'checks'/(proof+'.json')).read_text())
        names = d[side+'/headlines.txt'].decode().splitlines()
        assert len(set(names)) == len(names) == n
        assert [h['name'] for h in receipt['headlines'] if h['ok']] == names
        assert receipt['verdict']=='pass' and receipt['replay']==dict(constants=count,ok=True)
        assert receipt['importsStatements'] and not receipt['newAxioms']
    assert d['build/sources/Rule30Quiet.lean'] == (base/'release/revision/Rule30Quiet.lean').read_bytes()
    for name in ('post.sh','post.wl'):
        assert d['packet/'+name] == (here.parents[4]/'tools/portal'/name).read_bytes()
    row = d['build/row.md'].decode().strip()
    assert ('+'+row+'\n') in d['kit/s54-kit.patch'].decode()
    keys = [s.split('.')[-1] for s in names]
    assert re.findall(r'`(\w+)`',row.split(' | ')[-1]) == keys
    assert all(('`'+s+'`') in d['kit/pr-body.md'].decode() for s in keys)
    assert d['kit/s54-kit.patch'].count(b'{PORTAL_ID}')==2
    assert d['kit/pr-body.md'].count(b'{PORTAL_ID}')==3
    assert len(d['packet/abstract.txt'].decode().split()) == 222
    assert d['packet/authors.txt'].decode().strip() == 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)'
    print('71 files, 12 posting pins, 20 portal claims, 9 kit claims. Both checker receipts agree with R359 and R360.')
    for name in files:
        print(name, digest(d[name]))
    return d

c = audit(base/'S54-packet-c.zip','f9c2c928fe3c0e98965ae601f0106fb1d2bc2e6c7595da168ba1efa57cf40f6b')
published = (base/'README.md').read_text().split('## 6. Packet c (M327)',1)[1]
assert all(f'| `{k}` | `{digest(c[k])}` |' in published for k in files)
r = audit(here/'S54-packet-c-reviewed.zip','42932bb10b32cdd6e2d963281915b8d9e5e3b5a82d50618421558f6c16392ee7')
changed = sorted(k for k in c if c[k]!=r[k])
assert changed == ['build/essay-draft.md','packet/build.json','packet/essay.md','packet/essay.nb','packet/pins.json']
for k in ('build/essay-draft.md','packet/essay.md'):
    before = c[k].decode()
    assert before.count(' has the same trap.') == 1
    assert before.replace(' has the same trap.',
        ' shares the 26 prefixes in Condrey’s set and adds a different prefix, 65607986.') == r[k].decode()
print('Only the following files differ within the manifests:', ', '.join(changed))
