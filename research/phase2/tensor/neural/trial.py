"""Inspect one proposed lag using a centre prefix. Always separate prediction from evidence."""
import argparse
from pathlib import Path

import numpy as np
from hunt import H, N, OLD, LOOKUP, first, bits, inputs, predict, load_model, read_inputs

def required(d,observed,expected):
    print(f'Tick {d:,} is {observed}, cycle needs {expected}. First required initial black at −{d:,}.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    parser.add_argument('period',type=int)
    parser.add_argument('--prefix',type=int,default=OLD,help='number of centre bits available')
    parser.add_argument('--onset',type=int,help='start of proposed repetition (default earliest compatible)')
    args=parser.parse_args()
    c,data=read_inputs(args.root)
    cc,w,e=map(int,(args.root/'extend.cols').read_bytes()[-4:-1].decode())
    # Derive the final extra test colour from the known neighbours.
    c=np.append(c,np.uint8(w^(cc|e)))
    p,n,t=args.period,args.prefix,args.onset
    if not (1<=p<=n<=len(c)) or (t is not None and not 0<=t<=n-p):
        parser.error('need 1 <= p <= prefix <= trace length and 0 <= onset <= prefix-p')
    if t is not None:
        bad = c[t:n-p]!=c[t+p:n]
        if bad.any():
            d=t+p+int(bad.argmax())
            required(d,c[d],c[d-p])
            return
    # All observations after n are reserved for the final exact comparison.
    diff=c[:n-p]!=c[p:n]
    start=n-p-int(diff[::-1].argmax()) if diff.any() else 0
    print(f'{n:,} observed centre bits, p = {p:,}. Earliest compatible T = {start:,}.')
    y=c[n-p+np.arange(H)%p]
    print('Proposed next four', ''.join(map(str,y)))
    def score(name,x):
        scores=predict(load_model(args.root,name),inputs(x,y[None,:]))[0]
        k=int(first(scores[None,:]>0.5)[0])
        guess=f'−{n+k-1:,}' if k<=H else 'none in four'
        print(f'{name} model guess {guess}, scores',scores.round(5))
    if n>=32:
        score('trace',c[None,n-32:n])
    if n<=N:
        # The model has extra information in this case. The exact check gets it too.
        score('cone',bits(data[n-1:n],9))
        print('Exact four from the current row', ''.join(map(str,LOOKUP[data[n-1]])))
    d=n
    while d<len(c) and c[d]==c[d-p]:
        d+=1
    if d==len(c):
        print(f'Unresolved through tick {d-1:,}. No exclusion by this comparison.')
    else:
        required(d,c[d],c[d-p])

if __name__=='__main__':
    main()
