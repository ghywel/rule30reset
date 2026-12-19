"""Enumerate clocks that pass the necessary prefix relay bounds at ONE marked white.
Vocabulary is cyclic, so retain one least rotation, powers included.
Do not rely on computed strip bounds here.
"""
from sparse import relay, SPANS
from pathlib import Path

def clocks(prefix='',k=1):
    length = len(prefix)
    for b in range(min(relay(length), SPANS[k]-length)):
        w = '0' + '1'*b + prefix
        yield k, min(w[i:]+w[:i] for i,c in enumerate(w) if c=='0')
        if k < 4:
            yield from clocks(w,k+1)

if __name__=='__main__':
    words = sorted(set(clocks()), key=lambda m:(m[0],-len(m[1]),m[1]))
    for k,w in words:
        print(w)
