"""Deeper strip search. Only consider a width if the smaller ones still allow variation."""
import gzip
from widen import batch

def focus():
    with gzip.open('data/primitive.txt.gz','rt') as f:
        for line in f:
            w,*r = line.split()
            if r[-1]!='0:0' and (len(w)<=10 or len(r)>=15):
                yield w

def sparse_top():
    for file in ('tops.txt', 'high.txt.gz'):
        read = gzip.open if file.endswith('.gz') else open
        with read('data/'+file,'rt') as f:
            for line in f:
                w,*r = line.split()
                if r[-1]!='0:0' and len(w)==[0,9,23,47,80][w.count('0')]:
                    yield w

if __name__=='__main__':
    batch('data/sparse-top.txt.gz', sparse_top(),6000000,128)
    batch('data/focus.txt.gz',focus(),500000,96)
