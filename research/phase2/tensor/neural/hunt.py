"""Evaluate first-western-black forecasts on disjoint dates, with exact labels."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import statistics
import time

import coremltools as ct
import numpy as np
from models import N, FIT, BATCH, H, rows, bits, cone, windows, signs

OLD = 12582912
SHARD = 16 * BATCH
# Each slab uses its own early dates for the first copy. The old snapshot's
# unseen ticks are reserved for a separate check, outside all slabs.
SLABS = ((2*FIT,4*FIT),(4*FIT,N),(N,OLD))
LOOKUP = cone(np.arange(512, dtype=np.uint16))
WEIGHTS = 1 << np.arange(8,-1,-1)

def save(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    tmp.replace(path)

def read_inputs(root):
    data = rows(root/'rows.bin')
    raw = np.fromfile(root/'extend.cols',np.uint8).reshape(-1,4)
    if len(raw)!=OLD+256 or not np.all(raw[:,3]==10) or not np.all((raw[:,:3]>>1)==24):
        raise ValueError('expected 12583168 binary CWE triples with LF')
    c = raw[:,0]-48
    for j,k in enumerate((4,3,5)):
        assert np.array_equal((data>>k)&1,raw[:N,j]-48)
    assert np.array_equal(LOOKUP[data[:-H]],windows(c[1:N],H))
    return c,data

def load_model(root,name,cpu=False):
    unit = ct.ComputeUnit.CPU_ONLY if cpu else ct.ComputeUnit.CPU_AND_NE
    return ct.models.MLModel(str(root/'models'/(name+'.mlpackage')),compute_units=unit)

def tensor(x):
    out = np.zeros((1,x.shape[1],1,BATCH),dtype='f2')
    out[0,:,0,:len(x)] = x.T
    return out

def inputs(x,y):
    return {'history':tensor(signs(x)), 'intended':tensor(-signs(y))}

def predict(model,feed):
    return model.predict(feed)['mismatch'][0,:,0,:].T

def first(m):
    # Return 1..4 or 5 for no difference in this window.
    return np.where(m.any(axis=1),m.argmax(axis=1)+1,H+1)

def measurements(pred, truth):
    if not np.isfinite(pred).all() or pred.min()<0 or pred.max()>1:
        raise ValueError('bad model scores')
    actual, guess = first(truth),first(pred>0.5)
    # High and low quintiles by score, with chronological tie breaking in each batch.
    order = np.argsort(pred[:,0],kind='stable')
    k = len(order)//5
    return dict(tests=len(truth), first_bit_hits=int(((pred[:,0]>0.5)==truth[:,0]).sum()),
                first_location_hits=int((actual==guess).sum()),
                always_immediate_hits=int(truth[:,0].sum()),no_demand_in_four=int((actual==5).sum()),
                high_group_hits=int(truth[order[-k:],0].sum()) if k else 0,
                low_group_hits=int(truth[order[:k],0].sum()),group_size=k,
                ties=int((pred[:,0]==0.5).sum()))

def add(total,more):
    for k,v in more.items():
        total[k] = total.get(k,0)+v

def anchor_table(c,a):
    # Encode preceding bit and first 8 matching colours as a nine-bit integer.
    key = windows(c[a:a+32008],9) @ WEIGHTS
    order = np.argsort(key,kind='stable') + a+1
    cut = np.r_[0,np.bincount(key,minlength=512).cumsum()]
    if np.any(np.diff(cut)==0):
        raise RuntimeError('anchor missing')
    return order,cut

def sample(c,u,anchors,rng):
    order,cut = anchors
    key = (windows(c,9)[u-8] @ WEIGHTS)^256
    t = order[rng.integers(cut[key],cut[key+1])]
    p = u-7-t
    assert (p>=32).all() and (c[t-1]!=c[t+p-1]).all()
    assert np.array_equal(windows(c,8)[t],windows(c,8)[u-7])
    return windows(c,H)[t+8],windows(c,H)[u+1]

def run_shard(c,data,models,anchors,left,right):
    rng = np.random.default_rng(left)
    stats = {name:{} for name in models}
    for start in range(left,right,BATCH):
        u = np.arange(start,min(start+BATCH,right))
        expected,actual = sample(c,u,anchors,rng)
        for name,model in models.items():
            x = windows(c,32)[u-31] if name=='trace' else bits(data[u],9)
            pred = predict(model,inputs(x,expected))[:len(u)]
            add(stats[name],measurements(pred,actual!=expected))
    return stats

def median_us(f):
    for _ in range(5):
        f()
    timings=[]
    for _ in range(51):
        t=time.perf_counter_ns()
        f()
        timings.append((time.perf_counter_ns()-t)/1000)
    return statistics.median(timings)

def control(root,models,c):
    v=np.repeat(np.arange(512,dtype='u2'),16)
    y=bits(np.tile(np.arange(16),512),4)
    truth = LOOKUP[v]!=y
    report={}
    for name,model in models.items():
        x = bits(v,9) if name=='cone' else windows(c,32)[2*FIT:2*FIT+BATCH]
        feed=inputs(x,y)
        for device,m in (('cpu_and_ne',model),('cpu_only',load_model(root,name,True))):
            pred = predict(m,feed)
            result = {'median_us':median_us(lambda:first(predict(m,feed)>0.5))}
            if name=='cone':
                result.update(measurements(pred,truth))
                result['all_bit_errors']=int(((pred>0.5)!=truth).sum())
            report[name+'_'+device]=result
    report['exact_lookup']={'median_us':median_us(lambda:first(LOOKUP[v]!=y))}
    return report

def check_frontier(root,c,model):
    with (root/'hard.tsv').open() as f:
        trials=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f,delimiter='\t')]
    assert all(t['N']==OLD and t['p']>=H for t in trials)
    y=np.stack([c[OLD-t['p']:OLD-t['p']+H] for t in trials])
    x=np.tile(c[OLD-32:OLD],(len(y),1))
    pred=predict(model,inputs(x,y))[:len(y)]
    d=first(pred>0.5)
    actual=c[OLD:OLD+H]
    assert np.array_equal(first(y!=actual),np.minimum(H+1,
        [t['first_black_after_snapshot']-OLD+1 for t in trials]))
    best=max(range(len(trials)),key=lambda i:trials[i]['bonus'])
    return {'trials':len(y),'distinct_dates':1,'best':trials[best],
            'actual':actual.tolist(),'intended':y[best].tolist(),
            'predicted_first_offset':int(d[best]) if d[best]<=H else None,
            'scores':pred[best].tolist(),'location_hits':int((d==first(y!=actual)).sum())}

def fingerprint(root):
    h=hashlib.sha256()
    for path in (Path(__file__),Path(__file__).with_name('models.py'),
                 root/'rows.bin',root/'extend.cols',root/'hard.tsv',
                 *sorted((root/'models').rglob('weight.bin')),
                 *sorted((root/'models').rglob('model.mlmodel'))):
        h.update(path.read_bytes())
    h.update(str((ct.__version__,np.__version__)).encode())
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path)
    p.add_argument('--max-new-shards',type=int,help='stop after at most this many new chunks')
    args=p.parse_args()
    root=args.root
    c,data=read_inputs(root)
    models={name:load_model(root,name) for name in ('trace','cone')}
    key=fingerprint(root)
    folder=root/'checkpoints'/key
    folder.mkdir(parents=True,exist_ok=True)
    print('Checkpoint key',key,flush=True)
    results={}
    done=0
    for a,b in SLABS:
        selected=models if b<=N else {'trace':models['trace']}
        totals={name:{} for name in selected}
        anchors=anchor_table(c,a)
        for start in range(a+32768,b-H,SHARD):
            stop=min(start+SHARD,b-H)
            path=folder/f'{start}-{stop}.json'
            if not path.exists():
                if args.max_new_shards is not None and done>=args.max_new_shards:
                    print('Stopped at chunk boundary. Run again to resume.')
                    return
                save(path,run_shard(c,data,selected,anchors,start,stop))
                done+=1
            for name,record in json.loads(path.read_text()).items():
                add(totals[name],record)
        results[f'{a}-{b}']=totals
        print(a,b,totals,flush=True)
    results['frontier']=check_frontier(root,c,models['trace'])
    results['bench']=control(root,models,c)
    results['checkpoint_key']=key
    print('Old frontier',results['frontier'],'\nBench',results['bench'])
    save(root/'results.json',results)

if __name__=='__main__':
    main()
