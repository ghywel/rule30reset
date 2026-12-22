"""Read the sealed zip in memory. Compare against the published digest table and checker receipts."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json
import re

if not __debug__:
    raise SystemExit('assertions required')
here = Path(__file__).resolve().parent
base = here.parent
archive = base / 'S54-packet-a.zip'
expected = (base / 'README.md').read_text()
digest = lambda data: sha256(data).hexdigest()
assert digest(archive.read_bytes()) == 'edc3df3a2d28a7513fd474747f7e2ebc401267ba3502701f232ad9c1e1731169'
assert digest(archive.read_bytes()) in expected
print(archive.name, digest(archive.read_bytes()))
with ZipFile(archive) as z:
    paths = [n for n in z.namelist() if not n.endswith('/')]
    assert len(paths) == len(set(paths))
    def read(path):
        return z.read('S54-packet-a/'+path)
    manifest = read('SHA256SUMS')
    assert manifest == (here/'packet-a.sha256').read_bytes()
    names = set()
    for line in manifest.decode().splitlines():
        h, path = line.split('  ./')
        assert digest(read(path)) == h
        names.add('S54-packet-a/'+path)
    assert len(names) == 61 and set(paths) == names | {'S54-packet-a/SHA256SUMS'}
    print('61/61 manifest entries, no missing or extra files.')
    pins = json.loads(read('packet/pins.json'))
    assert pins['kitCommit']=='5fb591588cfa869bfdc47946799b5ddd70a903d1'
    assert pins['claim']=='partial' and str(pins['problem'])=='1'
    assert len(pins['files']) == 12
    for path, h in pins['files'].items():
        assert digest(read('packet/'+path)) == h
    print('12/12 pinned inputs, Problem 1 partial, kit 5fb5915.')
    tab = re.findall(r'\| `((?:assembly|packet)/[^`]+)` \| `([0-9a-f]{64})` \|', expected)
    assert len(tab)>=5
    for name, h in tab[:5]:
        src = {'assembly/Rule30Quiet.lean':'build/sources/Rule30Quiet.lean',
               'assembly/kit/pr-body.md':'kit/pr-body.md'}.get(name,name)
        assert digest(read(src))==h
        if name.startswith('assembly/'):
            assert read(src)==(base/name).read_bytes()
        print(name,h)
    for item,fresh in [('packet/receipts/check-pin.json','pin.json'),('kit/check-row-headlines.json','main.json')]:
        assert json.loads(read(item)) == json.loads((here/'checks'/fresh).read_text())
        print(item,'matches replay')
    print('kit/s54-kit.patch',digest(read('kit/s54-kit.patch')))
