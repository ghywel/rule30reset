"""Train two tiny binary forecasters and export batched western-demand scores to Core ML."""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

N = 1 << 20
FIT = 1 << 17
BATCH = 8192
H = 4

def rows(path):
    v = np.fromfile(path, '<u2')
    if len(v) != N or v.max() > 511 or v[0] != 16:
        raise ValueError('expected 2^20 rows of nine bits, with the centre seed')
    return v

def bits(v, n):
    return ((v[:, None] >> np.arange(n, dtype=np.uint32)) & 1).astype(np.uint8)

def cone(v):
    # All four future colours from the nine available cells.
    result = []
    for j in range(H):
        v = v ^ ((v >> 1) | (v >> 2))
        result.append((v >> (3-j)) & 1)
    return np.stack(result, axis=1).astype(np.uint8)

def windows(c,n):
    return np.lib.stride_tricks.sliding_window_view(c,n)

def signs(x):
    return x.astype(np.float32)*2 - 1

def product(x, y):
    # Accelerate can leave FP flags set even with finite inputs and outputs.
    # Validate every computed element explicitly, including gradients.
    with np.errstate(invalid="ignore", divide="ignore", over="ignore"):
        out = x @ y
    if not np.isfinite(out).all():
        raise FloatingPointError("non-finite training product")
    return out

def forward(x, params):
    outputs = [x]
    for i in range(0,len(params),2):
        x = product(x, params[i]) + params[i+1]
        if i+2 < len(params):
            np.maximum(x, 0, out=x)
        outputs.append(x)
    return outputs

def train(kind, records):
    rng = np.random.default_rng(306 if kind=='trace' else 307)
    if kind=='trace':
        c = ((records>>4)&1).astype('u1')
        tr = windows(c[:FIT], 32+H)
        va = windows(c[FIT:FIT*2], 32+H)
        X,Y,V,J = map(signs,(tr[:,:32],tr[:,32:],va[:,:32],va[:,32:]))
        widths, epochs, bs, rate = [32,64,64,H], 8, 512, 0.001
    else:
        words = np.arange(512,dtype=np.uint16)
        X,V = [signs(bits(words,9))]*2
        Y,J = [signs(cone(words))]*2
        widths, epochs, bs, rate = [9,128,128,128,H], 500, 128, 0.003
    params = []
    for r,s in zip(widths,widths[1:]):
        params += [rng.normal(0,(2/r)**0.5,(r,s)).astype('f'),np.zeros(s,'f')]
    params[-2]*=0.25
    m = [np.zeros_like(p) for p in params]
    v = [np.zeros_like(p) for p in params]
    step, best, saved = 0, np.inf, None
    for epoch in range(epochs):
        order = rng.permutation(len(X))
        for begin in range(0,len(X),bs):
            i = order[begin:begin+bs]
            step+=1
            a = forward(X[i],params)
            y = Y[i]
            err = -y / ((1+np.exp(np.clip(y*a[-1],-60,60)))*len(i)*H)
            for layer in range(len(params)-2,-1,-2):
                z = a[layer//2]
                gradients = (product(z.T, err), err.sum(axis=0))
                if layer:
                    err = (product(err, params[layer].T))*(z>0)
                for k,g in enumerate(gradients,layer):
                    m[k] *= 0.9
                    m[k] += 0.1*g
                    v[k] *= 0.999
                    v[k] += 0.001*g*g
                    params[k] -= (rate*(1-0.999**step)**0.5/(1-0.9**step))*m[k]/(np.sqrt(v[k])+1e-8)
        score = np.concatenate([forward(V[i:i+BATCH],params)[-1] for i in range(0,len(V),BATCH)])
        loss = float(np.logaddexp(0,-J*score).mean())
        if loss<best:
            best, saved, chosen = loss, [p.copy() for p in params], epoch+1
        if kind=='cone' and (J*score).min()>3:
            break
    print(kind, 'chosen epoch',chosen,'loss',round(best,6),flush=True)
    return saved, dict(epoch=chosen,loss=best,widths=widths,train_examples=len(X))

def export(params, path, name):
    import coremltools as ct
    from coremltools.converters.mil import Builder as mb
    from coremltools.converters.mil.mil import types
    # 1x1 convolution applies the same network to each independent candidate.
    @mb.program(input_specs=[
        mb.TensorSpec(shape=(1,params[0].shape[0],1,BATCH),dtype=types.fp16),
        mb.TensorSpec(shape=(1,H,1,BATCH),dtype=types.fp16)],opset_version=ct.target.iOS17)
    def net(history, intended):
        x = history
        for i in range(0,len(params),2):
            x=mb.conv(x=x,weight=params[i].T[:,:,None,None].astype('f2'),
                      bias=params[i+1].astype('f2'))
            if i+2<len(params):
                x=mb.relu(x=x)
        # intended = +1 for desired white, -1 for desired black.
        # A high score forecasts disagreement with the trial continuation.
        return mb.sigmoid(x=mb.mul(x=x,y=intended), name='mismatch')
    model = ct.convert(net,convert_to='mlprogram',minimum_deployment_target=ct.target.macOS14,
                       skip_model_load=True)
    model.short_description='Rule 30 '+name+' four-step mismatch scores. Verify the first mismatch exactly.'
    model.input_description['history']='Signed inputs: white -1, black +1. '+(
            '32 centre ticks, oldest first.' if name=='trace' else 'Current sites -4 through +4, west first.')
    model.input_description['intended']='Next four proposed colours, white +1 and black -1.'
    model.output_description['mismatch']='Earliest mismatch marks the first required western black. Later scores are not edit bits.'
    model.save(str(path))

def main():
    a = argparse.ArgumentParser()
    a.add_argument('rows',type=Path)
    a.add_argument('out',type=Path)
    args=a.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    data=rows(args.rows)
    assert np.array_equal(cone(data[:-4]),windows(((data>>4)&1)[1:],4))
    meta={}
    for name in ('trace','cone'):
        params,meta[name]=train(name,data)
        np.savez(args.out/(name+'.npz'),*params)
        meta[name]['weights_sha256']=hashlib.sha256(b''.join(p.tobytes() for p in params)).hexdigest()
        export(params,args.out/(name+'.mlpackage'),name)
    (args.out/'fitting.json').write_text(json.dumps(meta,indent=2)+'\n')
if __name__=='__main__': main()
