"""Resource-aware follow-up for every primitive period up to 18 and sparse survivors."""
import gzip
import os
from pathlib import Path
from subprocess import Popen,PIPE
from clocks import necklaces

def batch(path,words,cap,width):
    with gzip.GzipFile(filename='',fileobj=open(path,'wb'),mode='wb',mtime=0) as f:
        with Popen([os.environ['LIFT'],str(width),str(cap)],stdin=PIPE,stdout=PIPE) as p:
            for w in words:
                p.stdin.write((w+'\n').encode())
                p.stdin.flush()
                rec=p.stdout.readline()
                assert rec.startswith((w+' ').encode())
                f.write(rec)
            p.stdin.close()
            if p.wait(): raise RuntimeError(p.returncode)

def remaining(words):
    with gzip.open('data/sparselift.txt.gz','rt') as f:
        for line in f:
            w,*r=line.split()
            if (r[-1] != '0:0' and w not in words and w.count('0')==4 and len(w)>=71):
                yield w

if __name__=='__main__':
    known={line.split()[0] for line in open('data/tops.txt')}
    batch('data/high.txt.gz',remaining(known),500000,80)
    batch('data/primitive.txt.gz',(w for n in range(2,19) for w in necklaces(n)),16000,32)
