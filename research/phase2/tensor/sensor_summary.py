"""Run after sensors.py and gaps.cpp. Avoid keeping a large dump of rejected states."""
import json,sys,csv
from collections import Counter
from pathlib import Path
data=json.load(open(sys.argv[1]))
out=Path(__file__).parent/'data'
groups={}
for g in data:
    tag,d,h,r,s=[g[k] for k in ('tag','d','h','g','salt')]
    if tag=='bare': groups[f'd{d}h{h}']={k:v for k,v in g.items() if k in ('live','longest','states','cycle')}
    if tag=='rule': groups.setdefault('control',{}).setdefault(f'g{r}',[]).append(g.get('longest'))
    if tag=='salt': groups.setdefault('nonlinear',{}).setdefault(f'd{d}',[]).append([s,g.get('longest')])
for line in csv.DictReader(open(out/'gaps.csv')):
    d,h=int(line['distance']),int(line['extra'])
    ok={int(s):int(v) for code in line['code:longest'].split() for s,v in [code.split(':')]}
    for g in data:
        if g['d']==d and g['h']==h and g['g']==14: assert g.get('longest')==ok.get(g['salt'])
(out/'sensors.json').write_text(json.dumps(groups,indent=1)+chr(10))
