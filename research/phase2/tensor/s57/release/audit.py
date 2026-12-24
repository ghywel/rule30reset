"""Check the sealed S57-a archive, independent verifier receipts, and measured inputs."""
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

here = Path(__file__).resolve().parent
s57 = here.parent
sha = lambda x: hashlib.sha256(x).hexdigest()
archive = s57 / "S57-packet-a.zip"
assert sha(archive.read_bytes()) == "34d162f7616261075e4e3e4c3580944a2a2dc2f396cc6e4079e3d56a4c988623"
with ZipFile(archive) as z:
    data = {f.filename.split("/",1)[1]: z.read(f) for f in z.infolist() if not f.is_dir()}
assert data["SHA256SUMS"] == (here / "packet-a.sha256").read_bytes()
listed = {}
for line in data["SHA256SUMS"].decode().splitlines():
    h, name = line.split(None, 1)
    listed[name[2:]] = h
assert len(listed) == 60 and set(data)-set(listed) == {"SHA256SUMS","build/sources/SHA256SUMS"}
for name, h in listed.items():
    assert sha(data[name]) == h
source = s57.parents[1] / "half/paired/front"
for name, content in data.items():
    if name.startswith('build/sources/'):
        assert content == (source / Path(name).name).read_bytes()
pins = json.loads(data['packet/pins.json'])
assert pins['kitCommit'] == '5fb591588cfa869bfdc47946799b5ddd70a903d1'
assert pins['problem']=='1' and pins['claim']=='partial'
for name,h in pins['files'].items():
    assert sha(data["packet/"+name]) == h
print("Archive, 60 manifest digests, source snapshot and",len(pins['files']),"posting pins match.")
for x, receipt, replay, count in [('packet','packet/receipts/check-pin.json','pin',759), ('kit','kit/check-row-headlines.json','kit',292)]:
    d=json.loads(data[receipt])
    assert d==json.loads((here / 'checks' / (replay+'.json')).read_text())
    assert d['verdict']=='pass' and d['replay']=={'constants':count,'ok':True}
    assert not d['newAxioms'] and all(k['standardAxioms'] for k in d['declared'])
    heads=data[x+'/headlines.txt'].decode().splitlines()
    assert len(heads)==9 and heads==[h['name'] for h in d['headlines'] if h['ok']]
    print(replay, "replay matches all 9 headlines and",count,"constants")
p=data['packet/Rule30Submission.lean']
assert p==(s57/'assembly/Rule30Submission.lean').read_bytes()
assert data['packet/essay.md'].count(p)==1
assert data['kit/pr-body.md']==(s57/'assembly/kit/pr-body.md').read_bytes()
for diff in [data['kit/s57-kit.patch'], (here/'suggested/kit.patch').read_bytes()]:
    module=diff.split(b'+++ b/lean/Ruliology/CellularAutomata/Rule30ClockReach.lean\n')[1]
    code=b''.join(line[1:] for line in module.splitlines(keepends=True) if line.startswith(b'+'))
    assert code==data['build/Rule30ClockReach.lean']==(s57/'assembly/Rule30ClockReach.lean').read_bytes()
for name in ['rebuilt','example']:
    d=json.loads((here/'checks'/(name+'.json')).read_text())
    assert d['kernelcheck_ok'] and d['abstract_matches'] and d['iconized'] and d['embedded_source_sha256']==[sha(p)]
    assert not any(d[k] for k in ['local_paths','hidden_sources','failed_outputs','message_cells'])
    if name=='example':
        assert d['notebook_sha256']==sha(ZipFile(here/'suggested/preview.zip').read('preview.nb'))
print('Same Lean source in the essay, notebooks and both versions of the kit patch, respective namespaces.')
# Use strings and the Rule 30 truth table, independent of the notebook's implementation.
rows=['1']
for _ in range(600):
    old='00'+rows[-1]+'00'
    rows.append(''.join('01111000'[int(old[i:i+3],2)] for i in range(len(old)-2)))
assert rows[8][:9]=='110010001' and rows[10][:9]=='110010000'
assert ''.join(rows[t][t] for t in range(31,34))=='001'
starts=0
for t in range(1,561):
    if rows[t][t]=='1': continue
    starts+=1
    L=next(q-t for q in range(t,601) if rows[q][q]=='1')
    v=next((q-t for q in range(t,t+L) if rows[q][q+1]=='1'),L)
    for r in range(min(L,t+1)):
        assert (rows[t][t-r]=='1') == (r>v and (r%2==1 or r==v+1))
assert starts==283
print("Verified 283 white starts, example at ticks 8, 10 and 31–33.")
for line in (here/'checks/returns.txt').read_text().splitlines()[1:]:
    T,B,p,_,k,a,L=line.split()
    T,B,p,k,a,L=map(int,(T,B,p,k,a,L))
    assert B==T+p and a==T+4*p*p+3*p+1 and a>=k+4*p+3 and L==a+2-k
assert (here/'checks/returns.txt').read_bytes()==(s57/'review/returns.txt').read_bytes()
for a,b in zip((here/'checks/slab.txt').read_text().splitlines(),(s57/'review/slab/slab.txt').read_text().splitlines()[1:],strict=True):
    assert list(map(int,re.findall(r'\d+',a)))==[int(b.split()[i]) for i in (0,1,4)]
print("Six measured returns and 12 slab maxima with multiplicities match M334.")
